-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.View

/-!
# The memory layer's model: `tree.rs`

Step 2a of the memory layer (`Lean/docs/memory-layer.md`, §1, §2 and §9). Every function below
transcribes one function of `Rust/src/tree.rs`, **one memory write per Rust write, in the Rust's
order, and one event per `chronicle!`**, built on `Mem/Block.lean` (`block.rs`, `list.rs`) and
`Mem/View.lean` (the tree on memory).

## The model

- The state (`State`) is the memory, `Tree`'s `mr_free_block` and `allocated_bytes`, a ghost
  list of the indexed tree nodes (`indexed`: the Rust does not keep it, `CONVENTIONS.md`
  § *Proof devices*; the tree's write-back covers it, `Mem/View.lean`), and the log of events.
- A function runs in `M := StateT State Option`: it reads and writes the state, and fails
  (`none`) only when the fuel runs out. A Rust `Option` result is an `Option` value inside.
- The events are `letopis`'s (`Event`), in the order the Rust emits them
  (`examples/traces/EVENTS.md`).
- The OS is an input: each public operation takes the OS's answer to its one possible
  `os::map` call, a base or `none` (§2). `systemAlloc` zeroes the mapped words, which is the
  OS's effect (`os::map`'s memory is zero-filled, and `add_block`'s read-modify-writes keep
  flag bits from it).
- Sizes and offsets are `usize` words, computed with the Rust's operators (`Arith.lean`'s
  `normalizeSize`, `roundUp`, `alignmentOffs`, `neighbourSize`, `minPurgeable`). `BitVec`'s `+`
  wraps where a debug build of the Rust panics; the two agree wherever no sum overflows, which
  `Arith.lean`'s theorems give from their hypotheses.

## Departures

- **The fuel** of the loops (`extract_aligned`'s and `purge`'s walks, and the tree's, through
  `Mem/View.lean`): `none` when it runs out. Each function takes one `fuel` and gives it to every
  loop it runs.
- **Addresses are `Nat`** (`Mem/Block.lean`'s module doc).
- **The copies** (`copy_from`, `copy_from_nonoverlapping`) copy whole words, in ascending order
  (`copyWords`). This relies on a payload's size being a multiple of 16, so that the bytes
  copied are whole words, and on a memmove's destination being at or below its source, where an
  ascending copy is exact (§2; `Arith.lean`'s `prevMove_below`; `copyWords_rd`). `realloc_spec` and
  `reallocAligned_spec` prove that the model's copies bring the data.
- **The OS's zeroing** is an effect of the model (`systemAlloc`); `os::unmap`'s effect is not
  modelled (`systemFree` leaves the words). What is proven does not depend on them: it
  holds whatever they become, inside `purge` (`purgeWith_spec`) and between two operations
  (`run_good`, with `Op.outside`).
- The tree's write-back (`Mem/View.lean`).

## Not modelled

- `Home::latch` (`system_alloc`'s first call records the `Tree`'s address), `Tap`, and the
  `debug_assert!`s and the reads they make.
- `Drop` and `release_idle_on_drop`, out of the layer (§7, decision 4).
-/

namespace Oris.Mem

open Oris.Arith (Usize BLOCK_HEADER PAGE_SIZE MAX_ALLOCATION SPLIT_REMAINDER_MIN roundUp
  normalizeSize alignmentOffs neighbourSize minPurgeable)
open Oris.RB (InsertKind EraseKind)
open Oris.RB.Heap (Addr null)

variable {σ : Type} [WordMem σ]

/-- `bucket.rs` `MAX_SMALL_ALLOCATION`: blocks up to this size go to the list, larger ones to
the tree. A copy of the Rust's constant: a change to it updates this definition
(`CONVENTIONS.md` § *Keeping the model in step with the Rust*). -/
def MAX_SMALL_ALLOCATION : Usize := 256

/-- `letopis::Event`, the variants `tree.rs` emits (`examples/traces/GRAMMAR.md` §2.1). -/
inductive Event where
  /-- `Event::Map { kind: MapKind::Tree, base, bytes }`: `map t`. -/
  | map (base : Addr) (bytes : Usize)
  /-- `Event::Unmap { base, bytes }`. -/
  | unmap (base : Addr) (bytes : Usize)
  /-- `Event::Split { block, size }`. -/
  | split (block : Addr) (size : Usize)
  /-- `Event::Shift { block, offset }`. -/
  | shift (block : Addr) (offset : Usize)
  /-- `Event::Merge { block }`. -/
  | merge (block : Addr)
  /-- `Event::TreeInsert { block, size, kind, rotations }`: `tree+`. -/
  | treeInsert (block : Addr) (size : Usize) (kind : InsertKind) (rotations : Nat)
  /-- `Event::TreeErase { block, size, kind, rotations }`: `tree-`. -/
  | treeErase (block : Addr) (size : Usize) (kind : EraseKind) (rotations : Nat)
  /-- `Event::ListPush { block, size }`: `list+`. -/
  | listPush (block : Addr) (size : Usize)
  /-- `Event::ListErase { block, size }`: `list-`. -/
  | listErase (block : Addr) (size : Usize)
  /-- `Event::Mr { block }`: `mr`. -/
  | mr (block : Option Addr)
  deriving DecidableEq, Repr

/-- The model's state: the memory, `Tree`'s fields that the model needs, the ghost list of
indexed tree nodes, and the event log. -/
structure State (σ : Type) where
  /-- The memory. -/
  m : σ
  /-- `Tree::mr_free_block`. -/
  mr : Option Addr
  /-- `Tree::allocated_bytes`. -/
  allocated : Usize
  /-- Ghost: the tree's indexed nodes (`FreeNode` addresses). -/
  indexed : List Addr
  /-- The events emitted so far, oldest first. -/
  log : List Event

/-- `Tree::new()`: an empty cache, no bytes mapped, both sentinels unlinked (all-zero words). -/
def State.empty : State σ := ⟨WordMem.empty, none, 0, [], []⟩

/-- A computation on the state, failing only when the fuel runs out. -/
abbrev M (σ : Type) := StateT (State σ) Option

/-- A fallible result (fuel) as a computation. -/
def liftOpt {α : Type} (o : Option α) : M σ α := fun s => o.map fun a => (a, s)

/-- The current memory. -/
def getMem : M σ σ := do return (← get).m

/-- Replaces the memory. -/
def setMem (m : σ) : M σ Unit := modify fun s => { s with m := m }

/-- Applies one memory update. -/
def withMem (f : σ → σ) : M σ Unit := modify fun s => { s with m := f s.m }

/-- `chronicle!`: appends an event to the log. -/
def emit (e : Event) : M σ Unit := modify fun s => { s with log := s.log ++ [e] }

/-! ## The free functions and the event wrappers -/

/-- `tree.rs` `split_block`: `split_point = bl.byte_add(size + size_of::<BlockHeader>())`,
`link_after(new_bl, bl)`, `set_unused(new_bl)`. -/
def splitBlock (bl : Addr) (sz : Usize) : M σ Unit := do
  let newBl := bl + (sz + BLOCK_HEADER).toNat
  withMem fun m => linkAfter m newBl bl
  withMem fun m => setUnused m newBl

/-- `tree.rs` `shift_block`: `prev = prev(bl)`, `unlink(bl)`, `bl = bl.byte_add(offs)`,
`link_after(bl, prev)`, `set_unused(bl)`; returns the moved header. -/
def shiftBlock (bl : Addr) (offs : Usize) : M σ Addr := do
  let pv := prev (← getMem) bl
  withMem fun m => unlink m bl
  let bl := bl + offs.toNat
  withMem fun m => linkAfter m bl pv
  withMem fun m => setUnused m bl
  return bl

/-- `Tree::split`: the `split` event, then `split_block`. -/
def split (bl : Addr) (sz : Usize) : M σ Unit := do
  emit (.split bl sz)
  splitBlock bl sz

/-- `Tree::shift`: the `shift` event (the header before the move), then `shift_block`. -/
def shift (bl : Addr) (offs : Usize) : M σ Addr := do
  emit (.shift bl offs)
  shiftBlock bl offs

/-- `Tree::merge`: the `merge` event, then `BlockHeader::unlink(bl)`. -/
def merge (bl : Addr) : M σ Unit := do
  emit (.merge bl)
  withMem fun m => unlink m bl

/-! ## The stores -/

/-- `Tree::attach`: if a block is cached, it goes to the tree (size above
`MAX_SMALL_ALLOCATION`, `tree+`) or the list (`list+`); then `bl` is cached and `mr` emitted,
`mr -` for `none`. -/
def attach (fuel : Nat) (bl : Option Addr) : M σ Unit := do
  if let some last := (← get).mr then
    let sz := size (← getMem) last
    let node := mem last
    if sz > MAX_SMALL_ALLOCATION then
      let s ← get
      let (m, kind, rot) ← liftOpt (treeInsert fuel s.m s.indexed node)
      set { s with m := m, indexed := node :: s.indexed }
      emit (.treeInsert last sz kind rot)
    else
      withMem fun m => pushBack m node
      emit (.listPush last sz)
  modify fun s => { s with mr := bl }
  emit (.mr bl)

/-- `Tree::detach`: the cached block is uncached (`mr -`); any other block is erased from the
tree or the list, chosen by the size its header holds now (`tree-`, `list-`). -/
def detach (fuel : Nat) (bl : Addr) : M σ Unit := do
  if (← get).mr == some bl then
    modify fun s => { s with mr := none }
    emit (.mr none)
  else
    let sz := size (← getMem) bl
    let node := mem bl
    if sz > MAX_SMALL_ALLOCATION then
      let s ← get
      let (m, kind, rot) ← liftOpt (treeErase fuel s.m s.indexed node)
      set { s with m := m, indexed := s.indexed.erase node }
      emit (.treeErase bl sz kind rot)
    else
      withMem fun m => unlinkNode m node
      emit (.listErase bl sz)

/-- `Tree::coalesce_block`: absorbs a free next neighbour (`detach`, `merge(next)`), then merges
into a free previous one (`detach(prev)`, `merge(bl)`); returns the block covering the run. -/
def coalesceBlock (fuel : Nat) (bl : Addr) : M σ Addr := do
  let nx := next (← getMem) bl
  if !used (← getMem) nx then
    detach fuel nx
    merge nx
  let pv := prev (← getMem) bl
  if !used (← getMem) pv then
    detach fuel pv
    merge bl
    return pv
  else return bl

/-! ## Arenas -/

/-- `Tree::system_alloc`: `os::map(size)?` (the input `os`), `allocated_bytes += size`, then
`map t`. -/
def systemAlloc (os : Option Addr) (sz : Usize) : M σ (Option Addr) := do
  match os with
  | none => return none
  | some base =>
    withMem fun m => zero m base sz.toNat
    modify fun s => { s with allocated := s.allocated + sz }
    emit (.map base sz)
    return some base

/-- `Tree::system_free`: `unmap`, then `os::unmap` (not modelled), then
`allocated_bytes -= size`. -/
def systemFree (base : Addr) (sz : Usize) : M σ Unit := do
  emit (.unmap base sz)
  modify fun s => { s with allocated := s.allocated - sz }

/-- `Tree::add_block`: the front fence at `mem` (`prev` null, size 0, used), the real block
after it (`prev` the fence, size 0, used), the end fence at `mem + (size - 16)` (size 0, used),
then the real block unused and sized to the end fence, the end fence's `prev`, and
`coalesce_block(real_front)`. -/
def addBlock (fuel : Nat) (base : Addr) (sz : Usize) : M σ Addr := do
  let fence0 := base
  withMem fun m => setPrev m fence0 null
  withMem fun m => setSize m fence0 0
  withMem fun m => setUsed m fence0
  let realFront := mem fence0
  withMem fun m => setPrev m realFront fence0
  withMem fun m => setSize m realFront 0
  withMem fun m => setUsed m realFront
  let endFence := base + (sz - BLOCK_HEADER).toNat
  withMem fun m => setSize m endFence 0
  withMem fun m => setUsed m endFence
  withMem fun m => setUnused m realFront
  withMem fun m => setNext m realFront endFence
  withMem fun m => setPrev m endFence realFront
  coalesceBlock fuel realFront

/-- `Tree::grow`: `size + 3 * size_of::<BlockHeader>()`, rounded up to `PAGE_SIZE`, mapped
(`system_alloc`) and laid out (`add_block`). -/
def grow (fuel : Nat) (os : Option Addr) (sz : Usize) : M σ (Option Addr) := do
  let sz := sz + 3 * BLOCK_HEADER
  let sz := roundUp sz PAGE_SIZE
  match ← systemAlloc os sz with
  | none => return none
  | some base => return some (← addBlock fuel base sz)

/-! ## The searches -/

/-- `Tree::extract`: the cached block if its size covers `size`; otherwise the chain neighbour
(`rbtree::next`) of `lower_bound(size)`, detached, or `None`. -/
def extract (fuel : Nat) (sz : Usize) : M σ (Option Addr) := do
  if let some best := (← get).mr then
    if size (← getMem) best ≥ sz then
      detach fuel best
      return some best
  let (m, r) ← liftOpt (treeLowerBound fuel (← getMem) sz)
  setMem m
  match r with
  | none => return none
  | some node =>
    let bestNode := treeNext (← getMem) node
    let bestBlock := headerOf bestNode
    detach fuel bestBlock
    return some bestBlock

/-- `Tree::extract_aligned`'s walk, from its `while let Some(node) = cur`: stop at `last`, or at
the first node whose block covers `size` plus its own alignment offset
(`round_up(addr, alignment) - addr`, which is `alignmentOffs` on the node's address); otherwise
step to `succ(node)`. Returns `cur` at the exit. -/
def extractAlignedLoop (fuel : Nat) (sz align : Usize) (last : Option Addr) :
    Nat → Option Addr → M σ (Option Addr)
  | 0, _ => liftOpt none
  | _ + 1, none => return none
  | n + 1, some node => do
    if some node == last then return some node
    let offs := alignmentOffs (ofAddr node) align
    if size (← getMem) (headerOf node) ≥ sz + offs then return some node
    let (m, r) ← liftOpt (treeSucc fuel (← getMem) node)
    setMem m
    extractAlignedLoop fuel sz align last n r

/-- `Tree::extract_aligned`: the cached block if it covers `size` plus its alignment offset;
otherwise the walk from `lower_bound(size)` to `upper_bound(size + alignment)`, taking the chain
neighbour of the upper bound when the walk reaches it; detached, or `None`. -/
def extractAligned (fuel : Nat) (sz align : Usize) : M σ (Option Addr) := do
  if let some best := (← get).mr then
    let offs := alignmentOffs (ofAddr (mem best)) align
    if size (← getMem) best ≥ sz + offs then
      detach fuel best
      return some best
  let sizeUpper := sz + align
  let (m, cur) ← liftOpt (treeLowerBound fuel (← getMem) sz)
  setMem m
  let (m, lastNode) ← liftOpt (treeUpperBound fuel (← getMem) sizeUpper)
  setMem m
  let cur ← extractAlignedLoop fuel sz align lastNode fuel cur
  match cur with
  | none => return none
  | some node =>
    let m ← getMem
    let bestNode := if cur == lastNode then treeNext m node else node
    let bestBlock := headerOf bestNode
    detach fuel bestBlock
    return some bestBlock

/-! ## The public operations -/

/-- `Tree::alloc`: normalize; `extract`, else `grow`; split off a remainder of at least
`SPLIT_REMAINDER_MIN` (attached as it is, without coalescing: the Rust relies on its neighbours
being used, theorem 5 of §4); `set_used`; the payload. -/
def alloc (fuel : Nat) (os : Option Addr) (size0 : Usize) : M σ (Option Addr) := do
  let some sz := normalizeSize size0 | return none
  let found ← extract fuel sz
  let some newBl ← (match found with
      | some bl => pure (some bl)
      | none => grow fuel os sz) | return none
  if size (← getMem) newBl ≥ sz + SPLIT_REMAINDER_MIN then
    split newBl sz
    let rem := next (← getMem) newBl
    attach fuel (some rem)
  withMem fun m => setUsed m newBl
  return some (mem newBl)

/-- `Tree::alloc_aligned`: normalize and guard; `extract_aligned`, else `grow(size + alignment)`;
the alignment gap split off (at least `SPLIT_REMAINDER_MIN`) or shifted (16, 32 or 48:
`Arith.lean`'s `alignedShift_spec`); then as `alloc`. -/
def allocAligned (fuel : Nat) (os : Option Addr) (size0 align : Usize) : M σ (Option Addr) := do
  let some sz := normalizeSize size0 | return none
  if align > MAX_ALLOCATION ∨ sz > MAX_ALLOCATION - align then return none
  let found ← extractAligned fuel sz align
  let some newBl ← (match found with
      | some bl => pure (some bl)
      | none => grow fuel os (sz + align)) | return none
  let offs := alignmentOffs (ofAddr (mem newBl)) align
  let mut newBl := newBl
  if offs ≥ SPLIT_REMAINDER_MIN then
    split newBl (offs - BLOCK_HEADER)
    attach fuel (some newBl)
    newBl := next (← getMem) newBl
  else if offs > 0 then
    newBl ← shift newBl offs
  if size (← getMem) newBl ≥ sz + SPLIT_REMAINDER_MIN then
    split newBl sz
    let rem := next (← getMem) newBl
    attach fuel (some rem)
  withMem fun m => setUsed m newBl
  return some (mem newBl)

/-- `Tree::free`: `set_unused`, `coalesce_block`, `attach`. -/
def free (fuel : Nat) (ptr : Addr) : M σ Unit := do
  let bl := headerOf ptr
  withMem fun m => setUnused m bl
  let bl ← coalesceBlock fuel bl
  attach fuel (some bl)

/-- `ptr::copy` and `ptr::copy_nonoverlapping` of `n` words from `src` to `dst`, in ascending
order (a departure, module doc). -/
def copyWords (m : σ) (dst src n : Nat) : σ :=
  (List.range n).foldl (fun m i => wr m (dst + 8 * i) (rd m (src + 8 * i))) m

/-- `Tree::realloc`: shrink in place; else grow into a free next block; else into a free
previous block (with the next one if free), moving the data down (a memmove); else allocate,
copy and free. `None` with nothing changed when the size is too large or the OS refuses. -/
def realloc (fuel : Nat) (os : Option Addr) (ptr : Addr) (size0 : Usize) :
    M σ (Option Addr) := do
  let some sz := normalizeSize size0 | return none
  let bl := headerOf ptr
  let blSize := size (← getMem) bl
  if blSize ≥ sz then
    if blSize ≥ sz + SPLIT_REMAINDER_MIN then
      split bl sz
      let nx := next (← getMem) bl
      let nx ← coalesceBlock fuel nx
      attach fuel (some nx)
    return some ptr
  let nx := next (← getMem) bl
  let nextUsed := used (← getMem) nx
  let nextSize ← if nextUsed then pure 0 else do
    pure (neighbourSize false (size (← getMem) nx))
  if blSize + nextSize ≥ sz then
    detach fuel nx
    merge nx
    if size (← getMem) bl ≥ sz + SPLIT_REMAINDER_MIN then
      split bl sz
      let rem := next (← getMem) bl
      attach fuel (some rem)
    return some ptr
  let pv := prev (← getMem) bl
  let prevUsed := used (← getMem) pv
  let prevSize ← if prevUsed then pure 0 else do
    pure (neighbourSize false (size (← getMem) pv))
  if blSize + prevSize + nextSize ≥ sz then
    detach fuel pv
    merge bl
    if !nextUsed then
      detach fuel nx
      merge nx
    let bl := pv
    withMem fun m => setUsed m bl
    let newPtr := mem bl
    withMem fun m => copyWords m newPtr ptr (blSize.toNat / 8)
    if size (← getMem) bl ≥ sz + SPLIT_REMAINDER_MIN then
      split bl sz
      let rem := next (← getMem) bl
      attach fuel (some rem)
    return some newPtr
  let some newPtr ← alloc fuel os sz | return none
  withMem fun m => copyWords m newPtr ptr (blSize.toNat / 8)
  free fuel ptr
  return some newPtr

/-- `Tree::realloc_aligned`: as `realloc`, the previous block's test including its alignment
offset, the gap split off or shifted after the merges, and the size compared before the copy;
the fallback through `alloc_aligned`. -/
def reallocAligned (fuel : Nat) (os : Option Addr) (ptr : Addr) (size0 align : Usize) :
    M σ (Option Addr) := do
  let some sz := normalizeSize size0 | return none
  if align > MAX_ALLOCATION ∨ sz > MAX_ALLOCATION - align then return none
  let bl := headerOf ptr
  let blSize := size (← getMem) bl
  if blSize ≥ sz then
    if blSize ≥ sz + SPLIT_REMAINDER_MIN then
      split bl sz
      let nx := next (← getMem) bl
      let nx ← coalesceBlock fuel nx
      attach fuel (some nx)
    return some ptr
  let nx := next (← getMem) bl
  let nextUsed := used (← getMem) nx
  let nextSize ← if nextUsed then pure 0 else do
    pure (neighbourSize false (size (← getMem) nx))
  if blSize + nextSize ≥ sz then
    detach fuel nx
    merge nx
    if size (← getMem) bl ≥ sz + SPLIT_REMAINDER_MIN then
      split bl sz
      let rem := next (← getMem) bl
      attach fuel (some rem)
    return some ptr
  let pv := prev (← getMem) bl
  let prevUsed := used (← getMem) pv
  let prevSize ← if prevUsed then pure 0 else do
    pure (neighbourSize false (size (← getMem) pv))
  let offs : Usize := if prevUsed then 0 else alignmentOffs (ofAddr (mem pv)) align
  if blSize + prevSize + nextSize ≥ sz + offs then
    detach fuel pv
    merge bl
    if !nextUsed then
      detach fuel nx
      merge nx
    let mut pv := pv
    if offs ≥ SPLIT_REMAINDER_MIN then
      split pv (offs - BLOCK_HEADER)
      attach fuel (some pv)
      pv := next (← getMem) pv
    else if offs > 0 then
      pv ← shift pv offs
    let bl := pv
    withMem fun m => setUsed m bl
    let blSizeNow := size (← getMem) bl
    let newPtr := mem bl
    withMem fun m => copyWords m newPtr ptr (blSize.toNat / 8)
    if blSizeNow ≥ sz + SPLIT_REMAINDER_MIN then
      split bl sz
      let rem := next (← getMem) bl
      attach fuel (some rem)
    return some newPtr
  let some newPtr ← allocAligned fuel os sz align | return none
  withMem fun m => copyWords m newPtr ptr (blSize.toNat / 8)
  free fuel ptr
  return some newPtr

/-- `Tree::resize`: shrink in place, or grow into a free next block
(`bl_size + next_size + size_of::<BlockHeader>() >= size`); never moves; returns the block's
resulting size. -/
def resize (fuel : Nat) (ptr : Addr) (size0 : Usize) : M σ Usize := do
  let bl := headerOf ptr
  let some sz := normalizeSize size0 | return size (← getMem) bl
  let blSize := size (← getMem) bl
  if blSize ≥ sz then
    if blSize ≥ sz + SPLIT_REMAINDER_MIN then
      split bl sz
      let nx := next (← getMem) bl
      let nx ← coalesceBlock fuel nx
      attach fuel (some nx)
    return size (← getMem) bl
  let nx := next (← getMem) bl
  let nextUsed := used (← getMem) nx
  let nextSize := size (← getMem) nx
  if !nextUsed ∧ blSize + nextSize + BLOCK_HEADER ≥ sz then
    detach fuel nx
    merge nx
    if size (← getMem) bl ≥ sz + SPLIT_REMAINDER_MIN then
      split bl sz
      let rem := next (← getMem) bl
      attach fuel (some rem)
  return size (← getMem) bl

/-! ## `purge` -/

/-- `Tree::whole_arena`: when `bl`'s previous block is a front fence (`prev` null) and its next
block an end fence (size 0), the arena's base and size `mem_end - mem_start`; otherwise
`None`. Reads only. -/
def wholeArena (m : σ) (bl : Addr) : Option (Addr × Usize) :=
  let pv := prev m bl
  let nx := next m bl
  let prevPrev := prev m pv
  let nextSize := size m nx
  if !(prevPrev == null && nextSize == 0) then none
  else
    let memStart := pv
    let pastPayload := mem bl + (size m bl).toNat
    let memEnd := pastPayload + BLOCK_HEADER.toNat
    some (memStart, ofAddr memEnd - ofAddr memStart)

/-- `Tree::purge_block`: if `bl` is a whole arena, `detach` it and `system_free` the arena. -/
def purgeBlock (fuel : Nat) (bl : Addr) : M σ Unit := do
  let some (memStart, sz) := wholeArena (← getMem) bl | return ()
  detach fuel bl
  systemFree memStart sz

/-- `Tree::purge`'s walk, from its `while let Some(cur) = node`: the successor is read before
`purge_block` erases the current node. -/
def purgeLoop (fuel : Nat) : Nat → Option Addr → M σ Unit
  | 0, _ => liftOpt none
  | _ + 1, none => pure ()
  | n + 1, some cur => do
    let block := headerOf cur
    let (m, r) ← liftOpt (treeSucc fuel (← getMem) cur)
    setMem m
    purgeBlock fuel block
    purgeLoop fuel n r

/-- `Tree::purge`: flush the cached block (`attach(None)`), walk the tree from
`lower_bound(min_purgeable)` unmapping every whole-arena block, then `attach(None)` again. -/
def purge (fuel : Nat) : M σ Unit := do
  attach fuel none
  let (m, node) ← liftOpt (treeLowerBound fuel (← getMem) minPurgeable)
  setMem m
  purgeLoop fuel fuel node
  attach fuel none

/-! ## The program -/

/-- The program's write of a word into a payload (§2): not `tree.rs` code, the operation the
invariant's theorems quantify over. -/
def write (a : Addr) (w : Word) : M σ Unit := withMem fun m => wr m a w

end Oris.Mem
