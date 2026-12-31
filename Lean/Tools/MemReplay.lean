-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris

/-!
# `memreplay`: the trace corpus through the memory layer's model

Step 2b of the memory layer (`Lean/docs/memory-layer.md`, §10; decision 3). Reads transition
records (`examples/traces/**/*.record`, `examples/traces/GRAMMAR.md` §2), which the HPHA oracle
wrote, and replays each one's operations through the model: `orisnik.rs`'s routing
(`Oris/Mem/Route.lean`) over `tree.rs`'s functions (`Oris/Mem/Tree.lean`), on the hash-map memory
(`Oris/Mem/HashMem.lean`). For every entry it compares:

- the record's **tree lines** (`map t`, `unmap` of a tree arena, `split`, `shift`, `merge`,
  `tree+`, `tree-`, `list+`, `list-`, `mr`) with the model's events, in order;
- the entry's **result** with the model's.

The record alone is read: each entry's first line holds its operation in canonical form
(GRAMMAR §2.3), and the trace gate (`docs/traces.md`) already checks that a record belongs to its
trace. The `a=` totals are not compared: they count bucket pages.

## The model's inputs, from the record

- **The OS.** Mapping `mK` is at `(K+1)·2^32`: page-aligned, disjoint, above the sentinels and
  below `2^63`, so locations print as the record's (`mK+0x…`). When the model maps an arena, the
  OS answers with the base of the id on the entry's `map t` line, or, when there is none, with
  the base of an id no record uses (`m1000000` and up), so a map the record lacks shows as a
  mismatch.
- **The bucket path** (`Oris.Mem.Buckets`): a pointer is in a bucket page when it lies in a
  mapping that a `map b` line opened. Its pointer answer is the entry's result when that is a
  bucket location, else null, so an operation routed to the buckets that should have reached the
  tree shows as a mismatch. Its number answer is the entry's numeric result (`resize`, `size`),
  or 0. For an operation that only the bucket path serves, the result compared is therefore the
  record's own: the comparison that counts is that of the operations reaching the tree.

The run fails (exit 1) on a mismatch; on a record it cannot read, an event line it does not know
(neither a tree line nor a bucket line, so a new or renamed event cannot pass unseen), entries
out of sequence, or a missing or wrong summary line (a truncated record); and when the model runs
out of fuel. It prints the first mismatches in full. Run from `Lean/`:

```
lake exe memreplay ../examples/traces/handwritten/*.record ../examples/traces/generated/*.record
```
-/

namespace MemReplay

open Oris.Mem
open Oris.RB (InsertKind EraseKind)
open Oris.RB.Heap (Addr)
open Oris.Arith (Usize)

/-- The fuel every operation gets: far more than any loop of the corpus runs. -/
def FUEL : Nat := 1000000000

/-- The span of address space each mapping gets. -/
def SPAN : Nat := 2 ^ 32

/-- The base of mapping `mK`. -/
def mapBase (k : Nat) : Addr := (k + 1) * SPAN

/-- The first id no record uses, for a map the record lacks. -/
def FRESH : Nat := 1000000

/-- Lowercase hexadecimal, no leading zeros. -/
def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- `s` without its first `n` characters. -/
def dropChars (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)

/-- `s` without a trailing carriage return. -/
def chompCR (s : String) : String :=
  if s.endsWith "\r" then String.ofList s.toList.dropLast else s

/-- An address as a record location, `mK+0x…`. An address below every mapping (a sentinel)
prints as `@n`, which no record contains. -/
def loc (a : Addr) : String :=
  if a < SPAN then s!"@{a}" else s!"m{a / SPAN - 1}+0x{hex (a % SPAN)}"

def insertKind : InsertKind → String
  | .chain => "chain"
  | .node => "node"

def eraseKind : EraseKind → String
  | .link => "link"
  | .promote => "promote"
  | .node => "node"

/-- An event as a record line (GRAMMAR §2.1), without the indent. -/
def eventLine : Event → String
  | .map b n => s!"map t m{b / SPAN - 1} {n.toNat}"
  | .unmap b n => s!"unmap m{b / SPAN - 1} {n.toNat}"
  | .split b s => s!"split {loc b} {s.toNat}"
  | .shift b o => s!"shift {loc b} {o.toNat}"
  | .merge b => s!"merge {loc b}"
  | .treeInsert b s k r => s!"tree+ {loc b} {s.toNat} {insertKind k} rot={r}"
  | .treeErase b s k r => s!"tree- {loc b} {s.toNat} {eraseKind k} rot={r}"
  | .listPush b s => s!"list+ {loc b} {s.toNat}"
  | .listErase b s => s!"list- {loc b} {s.toNat}"
  | .mr none => "mr -"
  | .mr (some b) => s!"mr {loc b}"

/-- A hexadecimal digit's value. -/
def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- Lowercase hexadecimal digits. -/
def parseHex (s : String) : Option Nat :=
  if s.isEmpty then none else
  s.foldl (fun acc c => do let a ← acc; let d ← hexDigit c; pure (a * 16 + d)) (some 0)

/-- A mapping, `mK`. -/
def parseMapping (s : String) : Option Nat :=
  if s.startsWith "m" then (dropChars s 1).toNat? else none

/-- A location, `mK+0x…`, as the address the model gives it. -/
def parseLoc (s : String) : Option Addr :=
  match s.splitOn "+0x" with
  | [m, h] => do
    let k ← parseMapping m
    let off ← parseHex h
    pure (mapBase k + off)
  | _ => none

/-- An entry of a record: its index, its operation's tokens, its result, its event lines. -/
structure Entry where
  index : Nat
  op : List String
  result : String
  events : Array String
  deriving Inhabited

/-- Splits a record into its entries (GRAMMAR §2.1). -/
def parseRecord (text : String) : Except String (Array Entry) := do
  let lines := (text.splitOn "\n").map chompCR
  match lines with
  | "oris-record 1" :: rest =>
    let mut entries : Array Entry := #[]
    let mut ended := false
    for line in rest do
      if line.isEmpty then continue
      if ended then throw s!"a line after the summary: {line}"
      if line.startsWith "end " then
        match (line.splitOn " ").drop 1 |>.head? with
        | some opsField =>
          if opsField != s!"ops={entries.size}" then
            throw s!"the summary's {opsField} does not count the {entries.size} entries"
        | none => throw s!"a summary without ops=: {line}"
        ended := true
        continue
      if line.startsWith "  " then
        if entries.isEmpty then throw s!"an event before any entry: {line}"
        let e := entries.back!
        entries := entries.pop.push { e with events := e.events.push (dropChars line 2) }
      else if line.startsWith "#" then
        match line.splitOn " -> " with
        | [lhs, rhs] =>
          let lhsWords := lhs.splitOn " "
          let rhsWords := rhs.splitOn " "
          let some index := (dropChars lhsWords.head! 1).toNat?
            | throw s!"an entry without an index: {line}"
          let some result := rhsWords.head? | throw s!"an entry without a result: {line}"
          if index != entries.size then
            throw s!"entry #{index} where #{entries.size} was due: {line}"
          entries := entries.push ⟨index, lhsWords.tail!, result, #[]⟩
        | _ => throw s!"an entry line without ` -> `: {line}"
      else throw s!"a line the record grammar has no place for: {line}"
    if !ended then throw "no summary line (`end ops=…`): a truncated record"
    return entries
  | _ => throw "not a version-1 record (`oris-record 1` missing)"

/-- The replay's state across a record: the model's state, the mappings' kinds (`true` for a
bucket page), the handles' bindings, and the next fresh id. -/
structure Replay where
  st : State HashMem
  kinds : Std.HashMap Nat Bool
  handles : Std.HashMap Nat (Option Addr)
  fresh : Nat

/-- The events `tree.rs` writes (`examples/traces/EVENTS.md`), besides `map t` and the `unmap`
of a tree arena. -/
def TREE_EVENTS : List String :=
  ["split", "shift", "merge", "tree+", "tree-", "list+", "list-", "mr"]

/-- The bucket path's events, besides `map b` and the `unmap` of a bucket page. -/
def BUCKET_EVENTS : List String := ["page+", "page-", "page-full", "page-refill"]

/-- Whether a record line is a tree line (compared) or a bucket line (not compared). Any other
line is an error, so that an event this replay does not know cannot pass unseen. -/
def isTreeLine (kinds : Std.HashMap Nat Bool) (line : String) : Except String Bool :=
  match line.splitOn " " with
  | "map" :: "t" :: _ => pure true
  | "map" :: "b" :: _ => pure false
  | "unmap" :: m :: _ =>
    match parseMapping m >>= kinds.get? with
    | some bucket => pure !bucket
    | none => throw s!"an unmap of a mapping no map line opened: {line}"
  | kw :: _ =>
    if TREE_EVENTS.contains kw then pure true
    else if BUCKET_EVENTS.contains kw then pure false
    else throw s!"an event this replay does not know: {line}"
  | [] => throw "an empty event line"

/-- A number of an operation line, as a word. -/
def word (s : String) : Except String Usize :=
  match s.toNat? with
  | some n => if n < 2 ^ 64 then pure (BitVec.ofNat 64 n) else throw s!"a number past 2^64: {s}"
  | none => throw s!"not a number: {s}"

/-- A handle, `hN`. -/
def handle (s : String) : Except String Nat :=
  if s.startsWith "h" then
    match (dropChars s 1).toNat? with
    | some n => pure n
    | none => throw s!"not a handle: {s}"
  else throw s!"not a handle: {s}"

/-- A pointer result as the record writes it. -/
def ptrResult : Option Addr → String
  | some a => loc a
  | none => "null"

/-- One entry: the model's events and its result, or why it could not run. -/
def step (r : Replay) (e : Entry) : Except String (Replay × Array String × String) := do
  -- The mappings this entry opens, by kind.
  let mut kinds := r.kinds
  let mut mapT : Option Nat := none
  for ev in e.events do
    match ev.splitOn " " with
    | ["map", kind, m, _] =>
      let some k := parseMapping m | throw s!"#{e.index}: a bad mapping: {ev}"
      if kind != "b" && kind != "t" then throw s!"#{e.index}: a map of no kind: {ev}"
      kinds := kinds.insert k (kind == "b")
      if kind == "t" then mapT := some k
    | _ => pure ()
  let (os, fresh) := match mapT with
    | some k => (some (mapBase k), r.fresh)
    | none => (some (mapBase r.fresh), r.fresh + 1)
  let inBucket : Addr → Bool := fun p =>
    p ≥ SPAN && kinds.get? (p / SPAN - 1) == some true
  -- The bucket path answers with a bucket pointer, or null: a tree location in the record is not
  -- handed to the model, so a call that should reach the tree cannot borrow the record's result.
  let answer : Option Addr := match parseLoc e.result with
    | some a => if inBucket a then some a else none
    | none => none
  let number : Usize := BitVec.ofNat 64 (e.result.toNat?.getD 0)
  let bk : Buckets := ⟨inBucket, answer, number⟩
  let ptrOf (h : Nat) : Option Addr := (r.handles.get? h).getD none
  -- The operation, through `orisnik.rs`'s routing; what it does to the handle.
  let (run, bind) ← (match e.op with
    | ["alloc", h, s] => do
      let h ← handle h; let s ← word s
      pure ((ptrResult <$> Orisnik.alloc FUEL os bk s : M HashMem String), some (h, true))
    | ["alloc_aligned", h, s, a] => do
      let h ← handle h; let s ← word s; let a ← word a
      pure (ptrResult <$> Orisnik.allocAligned FUEL os bk s a, some (h, true))
    | ["calloc", h, n, s] => do
      let h ← handle h; let n ← word n; let s ← word s
      pure (ptrResult <$> Orisnik.calloc FUEL os bk n s, some (h, true))
    | ["realloc", h, s] => do
      let h ← handle h; let s ← word s
      pure (ptrResult <$> Orisnik.realloc FUEL os bk (ptrOf h) s, some (h, true))
    | ["realloc_aligned", h, s, a] => do
      let h ← handle h; let s ← word s; let a ← word a
      pure (ptrResult <$> Orisnik.reallocAligned FUEL os bk (ptrOf h) s a, some (h, true))
    | ["resize", h, s] => do
      let h ← handle h; let s ← word s
      pure ((fun n => toString n.toNat) <$> Orisnik.resize FUEL bk (ptrOf h) s, none)
    | ["size", h] => do
      let h ← handle h
      pure ((fun n => toString n.toNat) <$> Orisnik.size bk (ptrOf h), none)
    | ["free", h] => do
      let h ← handle h
      pure ((fun _ => "-") <$> Orisnik.free FUEL bk (ptrOf h), some (h, false))
    | ["free_sized", h, s] => do
      let h ← handle h; let s ← word s
      pure ((fun _ => "-") <$> Orisnik.freeWithSize FUEL bk (ptrOf h) s, some (h, false))
    | ["free_sized_aligned", h, s, a] => do
      let h ← handle h; let s ← word s; let a ← word a
      pure ((fun _ => "-") <$> Orisnik.freeWithSizeAligned FUEL bk (ptrOf h) s a,
        some (h, false))
    | ["purge"] => pure ((fun _ => "-") <$> Orisnik.purge FUEL, none)
    | _ => throw s!"#{e.index}: an operation the trace grammar does not have: {e.op}")
  let some (res, st) := run.run { r.st with log := [] }
    | throw s!"#{e.index}: the model ran out of fuel"
  let handles := match bind with
    | some (h, true) => r.handles.insert h (parseLoc res)
    | some (h, false) => r.handles.erase h
    | none => r.handles
  let events := (st.log.map eventLine).toArray
  return ({ st, kinds, handles, fresh }, events, res)

/-- What a record's replay found. -/
structure Report where
  ops : Nat := 0
  withTreeLines : Nat := 0
  mismatches : Nat := 0
  shown : Array String := #[]

/-- How many mismatches are printed in full, per record. -/
def SHOWN : Nat := 5

/-- Replays one record. -/
def replay (entries : Array Entry) : Except String Report := do
  let mut r : Replay := ⟨State.empty, {}, {}, FRESH⟩
  let mut rep : Report := {}
  for e in entries do
    let (r', events, res) ← step r e
    let mut expected : Array String := #[]
    for ev in e.events do
      if ← (isTreeLine r'.kinds ev).mapError (s!"#{e.index}: " ++ ·) then
        expected := expected.push ev
    r := r'
    rep := { rep with ops := rep.ops + 1 }
    if !expected.isEmpty then rep := { rep with withTreeLines := rep.withTreeLines + 1 }
    if events != expected || res != e.result then
      rep := { rep with mismatches := rep.mismatches + 1 }
      if rep.shown.size < SHOWN then
        let opText := " ".intercalate e.op
        let detail := s!"#{e.index} {opText}\n  record: -> {e.result}\n" ++
          String.join (expected.toList.map (s!"    {·}\n")) ++
          s!"  model:  -> {res}\n" ++ String.join (events.toList.map (s!"    {·}\n"))
        rep := { rep with shown := rep.shown.push detail }
  return rep

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: memreplay <record>..."
    return 2
  let mut ops := 0
  let mut withTreeLines := 0
  let mut mismatches := 0
  let mut failed := false
  for path in args do
    let text ← IO.FS.readFile path
    match parseRecord text >>= replay with
    | .error msg =>
      IO.println s!"{path}: cannot replay: {msg}"
      failed := true
    | .ok rep =>
      IO.println s!"{path}: {rep.ops} operations, {rep.withTreeLines} with tree lines, \
        {rep.mismatches} mismatches"
      for d in rep.shown do IO.print d
      ops := ops + rep.ops
      withTreeLines := withTreeLines + rep.withTreeLines
      mismatches := mismatches + rep.mismatches
  IO.println s!"{args.length} records, {ops} operations, {withTreeLines} with tree lines, \
    {mismatches} mismatches"
  return if failed || mismatches > 0 then 1 else 0

end MemReplay

def main (args : List String) : IO UInt32 := MemReplay.main args
