-- SPDX-License-Identifier: MIT OR Apache-2.0
-- Search behind the design note's §6, "Each hypothesis is needed" (see README.md); as of commit
-- b4145b1, not maintained and not built by `lake build`. Run from `Lean/`:
-- `lake env lean docs/evidence/2026-12-06-cached-root/search.lean` (about 4 minutes).
import Oris.RB.Heap.CachedRoot
open Oris.RB Oris.RB.Heap
open RBTree (RBNode RBColor)
open RBTree.RBNode (Path)

-- Every tree of up to 6 nodes (every shape, every colouring, addresses 2.. in order, the sentinel
-- at 1), every position of `cur` with a black root, and at a hole every scratch value: counts
-- (`run`) and a smallest counterexample per hypothesis (`firstOf`). `dfc` is `DelFixClean` as a
-- `Bool`, by the same recursion; `sameOn` compares rotation counts and every record in use.

-- All shapes with n nodes.
partial def shapes : Nat → List (RBNode Unit)
  | 0 => [.nil]
  | n + 1 => (List.range (n + 1)).flatMap fun k =>
      (shapes k).flatMap fun l => (shapes (n - k)).map fun r => .node .black l () r

-- Label in order with addresses from `next`, colours from the bits of `mask`.
def label : RBNode Unit → Nat → Nat → (RBNode Addr × Nat)
  | .nil, next, _ => (.nil, next)
  | .node _ l _ r, next, mask =>
    let (l', n1) := label l next mask
    let c := if (mask >>> (n1 - 2)) % 2 == 1 then RBColor.red else RBColor.black
    let (r', n2) := label r (n1 + 1) mask
    (.node c l' n1 r', n2)

def addrOf (head : Addr) : RBNode Addr → Addr
  | .nil => head
  | .node _ _ v _ => v

def lay (head p : Addr) (s : Side) (h : Heap) : RBNode Addr → Heap
  | .nil => h
  | .node c l v r =>
    let h := lay head v .left h l
    let h := lay head v .right h r
    fun a => if a = v then NodeRec.mk (addrOf head l) (addrOf head r) v v p (colourBit c) s
      else h a

-- Every zipper position (subtree, path) of a tree.
def positions : RBNode Addr → Path Addr → List (RBNode Addr × Path Addr)
  | .nil, path => [(.nil, path)]
  | t@(.node c l v r), path =>
    (t, path) :: (positions l (.left c path v r) ++ positions r (.right c l v path))

def slot (head : Addr) : Path Addr → Addr × Side
  | .root => (head, .left)
  | .left _ _ y _ => (y, .left)
  | .right _ _ y _ => (y, .right)

-- `DelFixClean`, as a Bool, by the same recursion.
def dfc : Path Addr → RBNode Addr → Bool
  | .root, _ => true
  | .left _ _ _ (.node .red wl _ _), x => red? x || wl != .nil
  | .left pc pp y w, x => red? x || (w != .nil &&
      match stage2L pc pp y w x with | none => dfc pp (.node pc x y w.setRed) | some _ => true)
  | .right _ (.node .red _ _ wr) _ _, x => red? x || wr != .nil
  | .right pc w y pp, x => red? x || (w != .nil &&
      match stage2R pc pp y w x with | none => dfc pp (.node pc w.setRed y x) | some _ => true)

def sameOn (n : Nat) : Option (Heap × Nat) → Option (Heap × Nat) → Bool
  | none, none => true
  | some (h, k), some (h', k') => k == k' && (List.range (n + 2)).all fun a => h a == h' a
  | _, _ => false

def blackRoot (path : Path Addr) : Bool :=
  match rootColour path with
  | some .red => false
  | _ => true

def headRec (root sp : Addr) (ss : Side) (head : Addr) : NodeRec :=
  NodeRec.mk root head null null sp false ss

def showT : RBNode Addr → String
  | .nil => "."
  | .node c l v r => s!"({showT l} {v}{if colourBit c then "R" else "B"} {showT r})"

def diffs (n : Nat) (h₁ h₂ : Heap) : List String :=
  (List.range (n + 2)).filterMap fun a =>
    if h₁ a == h₂ a then none else some s!"addr {a}: red {(h₁ a).red} vs {(h₂ a).red}"

def firstOf (maxN : Nat) (want : String) : IO Unit := do
  let head : Addr := 1
  for n in List.range (maxN + 1) do
    for sh in shapes n do
      for mask in List.range (2 ^ n) do
        let (t, _) := label sh 2 mask
        for (x, path) in positions t .root do
          if !blackRoot path then continue
          let (P, S) := slot head path
          let cur := addrOf head x
          let base := lay head head .left (fun _ => {}) t
          let mk (sp : Addr) (ss : Side) : Heap := fun a =>
            if a = head then headRec (addrOf head t) sp ss head else base a
          let cands : List (Addr × Side) :=
            if want == "clean" then (if dfc path x then [] else [(P, S)])
            else if x == .nil && dfc path x then
              ((List.range (n + 2)).flatMap fun sp => [(sp, Side.left), (sp, .right)]).filter
                fun (sp, ss) => !(sp == P && ss == S)
            else []
          for (sp, ss) in cands do
            let h := mk sp ss
            match eraseFixup 60 h head cur, eraseFixupHpha 60 h head cur with
            | some (h₁, k₁), some (h₂, k₂) =>
              if k₁ != k₂ || !(diffs n h₁ h₂).isEmpty then
                IO.println s!"{want}: tree {showT t} (head 1), cur {cur}, slot ({P}, {repr S}), \
                  scratch ({sp}, {repr ss}); rotations {k₁} vs {k₂}; Rust vs HPHA: {diffs n h₁ h₂}"
                return
            | r₁, r₂ => if r₁.isSome != r₂.isSome then
                IO.println s!"{want}: one reading returns none"; return
  IO.println s!"{want}: none found"

def run (maxN : Nat) : IO Unit := do
  let head : Addr := 1
  let mut total := 0; let mut allHyps := 0; let mut diffAll := 0
  let mut diffNoClean := 0; let mut noClean := 0
  let mut badHole := 0; let mut diffBadHole := 0
  let mut example₁ : Option String := none
  for n in List.range (maxN + 1) do
    for sh in shapes n do
      for mask in List.range (2 ^ n) do
        let (t, _) := label sh 2 mask
        for (x, path) in positions t .root do
          if !blackRoot path then continue
          let (P, S) := slot head path
          let cur := addrOf head x
          let base := lay head head .left (fun _ => {}) t
          let mk (sp : Addr) (ss : Side) : Heap := fun a =>
            if a = head then headRec (addrOf head t) sp ss head else base a
          let clean := dfc path x
          -- The hole invariant as stated (scratch = slot when `cur` is the sentinel).
          let h := mk P S
          total := total + 1
          let same := sameOn n (eraseFixup 60 h head cur) (eraseFixupHpha 60 h head cur)
          if clean then
            allHyps := allHyps + 1
            if !same then diffAll := diffAll + 1
          else
            noClean := noClean + 1
            if !same then
              diffNoClean := diffNoClean + 1
              if example₁.isNone then example₁ := some s!"n={n} mask={mask} cur={cur} P={P}"
          -- A wrong scratch at a hole, every other hypothesis holding.
          if x == .nil && clean then
            for sp in List.range (n + 2) do
              for ss in [Side.left, .right] do
                if sp == P && ss == S then continue
                let h' := mk sp ss
                badHole := badHole + 1
                if !sameOn n (eraseFixup 60 h' head cur) (eraseFixupHpha 60 h' head cur) then
                  diffBadHole := diffBadHole + 1
  IO.println s!"inputs with a black root: {total}"
  IO.println s!"  every hypothesis holds: {allHyps}, readings differ: {diffAll}"
  IO.println s!"  DelFixClean fails: {noClean}, readings differ: {diffNoClean} {example₁}"
  IO.println s!"  hole invariant broken (else all hold): {badHole}, readings differ: {diffBadHole}"

#eval run 6
#eval firstOf 6 "clean"
#eval firstOf 6 "hole"
