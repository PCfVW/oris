-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Block

/-!
# The memory layer's model: the tree as a view of memory

Step 2a of the memory layer (`Lean/docs/memory-layer.md`, §2 and §9). The red-black tree's nodes
live in the payloads of free blocks (`FreeNode`, at `mem(bl)`), in the same memory as the
headers. The heap layer proves `rbtree.rs`'s pointer code on a `Heap`, one record per address.
Here a `Heap` is read out of memory (`nodes`), the heap layer's operation runs on it, and the
records it may have written are written back (`writeBack`).

## The model

- A node at `a` is five words, `NodeBase`'s fields in order: `children[Left]` at `a`,
  `children[Right]` at `a + 8`, `neighbours[Left]` at `a + 16`, `neighbours[Right]` at `a + 24`,
  and the tagged `parent` word at `a + 32`: the pointer, with the colour in bit 0 (`BIT_COLOUR`,
  set for red) and the side in bit 1 (`BIT_SIDE`, set for right), as `tag.rs`'s `TaggedPtr`
  stores them.
- A node's key is its block's size, read through the header 16 bytes before it, as
  `FreeNode::cmp` and `cmp_key` read it (`key`); keys are compared as `usize`s.
- The tree's sentinel (`IntrusiveMultiRbTree::head`) is at `treeHead`, outside every arena.
- A tree operation (`treeInsert`, `treeErase`) runs `head_ptr`'s first touch on memory, then the
  heap layer's `insertCounted` or `eraseCounted` on `nodes m`, then writes the five words of
  every record of `treeHead :: node :: L` (insert) or `treeHead :: L` (erase, whose node is in
  `L`) back, where `L` is a ghost list of the indexed nodes kept by the caller
  (`Mem/Tree.lean`). The searches run on `nodes m` and write nothing, apart
  from `head_ptr`'s first touch.

## Departures

- **The write-back writes every word of every record of its list, changed or not**, where the
  Rust writes only the words it changes, one at a time. The model relies on the heap layer's
  operation writing nothing outside that list and on the records not overlapping, so that the
  words it rewrites unchanged keep their values: §2's two obligations, stated here
  (`InsertWritesWithin`, `EraseWritesWithin`, `WriteBackReadsBack`). They are proven in
  `Mem/FreeTree.lean` (`insertWritesWithin`, `eraseWritesWithin`) and `Mem/WriteBack.lean`
  (`writeBack_readsBack`, `writeBack_keeps`).
- The heap layer's own departures (its loops' fuel) carry over.
-/

namespace Oris.Mem

open Oris.Arith (Usize)
open Oris.RB (Side InsertKind EraseKind)
open Oris.RB.Heap (Addr null NodeRec Heap insertCounted eraseCounted lowerBound upperBound succ)

variable {σ : Type} [WordMem σ]

/-- The address standing for `Tree::free_tree`'s sentinel (`IntrusiveMultiRbTree::head`), a
five-word `NodeBase`, outside every arena and after `listHead`'s two words. -/
def treeHead : Addr := 24

/-- The address of a node's word for its side-`s` child. -/
def childAddr (a : Addr) : Side → Addr
  | .left => a
  | .right => a + 8

/-- The address of a node's word for its side-`s` chain neighbour. -/
def neighbourAddr (a : Addr) : Side → Addr
  | .left => a + 16
  | .right => a + 24

/-- The address of a node's tagged `parent` word. -/
def parentAddr (a : Addr) : Addr := a + 32

/-- `TaggedPtr`'s pointer: the word with its two tag bits cleared. -/
def tagPtr (w : Word) : Addr := toAddr (w &&& ~~~3)

/-- `TaggedPtr`'s colour bit (`BIT_COLOUR = 0`), set for red. -/
def tagRed (w : Word) : Bool := (w &&& 1) != 0

/-- `TaggedPtr`'s side bit (`BIT_SIDE = 1`), set for right. -/
def tagSide (w : Word) : Side := if (w &&& 2) != 0 then .right else .left

/-- `TaggedPtr::new`: the pointer with the colour and side bits. -/
def tagWord (p : Addr) (red : Bool) (s : Side) : Word :=
  ofAddr p ||| (if red then 1 else 0) ||| (match s with | .left => 0 | .right => 2)

/-- The record a node's five words hold. -/
def readRec (m : σ) (a : Addr) : NodeRec where
  left := toAddr (rd m (childAddr a .left))
  right := toAddr (rd m (childAddr a .right))
  prev := toAddr (rd m (neighbourAddr a .left))
  next := toAddr (rd m (neighbourAddr a .right))
  parent := tagPtr (rd m (parentAddr a))
  red := tagRed (rd m (parentAddr a))
  side := tagSide (rd m (parentAddr a))

/-- The view: the heap of node records the memory holds, at every address. -/
def nodes (m : σ) : Heap := readRec m

/-- A record written as its five words, in `NodeBase`'s field order. -/
def writeRec (m : σ) (a : Addr) (r : NodeRec) : σ :=
  let m := wr m (childAddr a .left) (ofAddr r.left)
  let m := wr m (childAddr a .right) (ofAddr r.right)
  let m := wr m (neighbourAddr a .left) (ofAddr r.prev)
  let m := wr m (neighbourAddr a .right) (ofAddr r.next)
  wr m (parentAddr a) (tagWord r.parent r.red r.side)

/-- The write-back: the records of `h` at the addresses of `L`, in order, into `m`. -/
def writeBack (m : σ) (L : List Addr) (h : Heap) : σ :=
  L.foldl (fun m a => writeRec m a (h a)) m

/-- A tree node's key: `FreeNode::cmp`'s and `cmp_key`'s `BlockHeader::size(get_block(this))`,
the size in the header 16 bytes before the node. -/
def key (m : σ) (a : Addr) : Usize := size m (headerOf a)

/-- `usize`'s order (`Ord for usize`), on words: their values compared. -/
def cmpWord (x y : Usize) : Ordering := compare x.toNat y.toNat

/-- `IntrusiveMultiRbTree::head_ptr`: on the first touch (`raw_child(head, Right)` null), the
sentinel is self-linked in its four link words, then its `parent` word is
`TaggedPtr::new(head, 0)` (black, left), written whole by `raw_set_parent`. -/
def treeHeadPtr (m : σ) : σ :=
  if toAddr (rd m (childAddr treeHead .right)) == null then
    let m := wr m (childAddr treeHead .left) (ofAddr treeHead)
    let m := wr m (childAddr treeHead .right) (ofAddr treeHead)
    let m := wr m (neighbourAddr treeHead .left) (ofAddr treeHead)
    let m := wr m (neighbourAddr treeHead .right) (ofAddr treeHead)
    wr m (parentAddr treeHead) (tagWord treeHead false .left)
  else m

/-- `IntrusiveMultiRbTree::insert_counted` on memory: `head_ptr`, then the heap layer's
`insertCounted` on the view with `key` and `cmpWord`, its result written back over
`treeHead :: node :: L` (a departure, module doc). `none` when the fuel runs out. -/
def treeInsert (fuel : Nat) (m : σ) (L : List Addr) (node : Addr) :
    Option (σ × InsertKind × Nat) :=
  let m := treeHeadPtr m
  (insertCounted cmpWord (key m) fuel (nodes m) treeHead node).map fun (h, kind, rot) =>
    (writeBack m (treeHead :: node :: L) h, kind, rot)

/-- `IntrusiveMultiRbTree::erase_counted` on memory, as `treeInsert`, except that the
write-back covers `treeHead :: L`: the erased node is one of the indexed nodes `L`. -/
def treeErase (fuel : Nat) (m : σ) (L : List Addr) (node : Addr) :
    Option (σ × EraseKind × Nat) :=
  let m := treeHeadPtr m
  (eraseCounted fuel (nodes m) treeHead node).map fun (h, kind, rot) =>
    (writeBack m (treeHead :: L) h, kind, rot)

/-- The Rust's `Option` from a search's result: the sentinel stands for `None`. -/
def ofSearch (a : Addr) : Option Addr := if a == treeHead then none else some a

/-- `IntrusiveMultiRbTree::lower_bound(&key)` on memory: `head_ptr`, then the heap layer's
`lowerBound`. The outer `none` is fuel. -/
def treeLowerBound (fuel : Nat) (m : σ) (k : Usize) : Option (σ × Option Addr) :=
  let m := treeHeadPtr m
  (lowerBound cmpWord (key m) fuel (nodes m) treeHead k).map fun a => (m, ofSearch a)

/-- `IntrusiveMultiRbTree::upper_bound(&key)` on memory, as `treeLowerBound`. -/
def treeUpperBound (fuel : Nat) (m : σ) (k : Usize) : Option (σ × Option Addr) :=
  let m := treeHeadPtr m
  (upperBound cmpWord (key m) fuel (nodes m) treeHead k).map fun a => (m, ofSearch a)

/-- `IntrusiveMultiRbTree::succ(node)` on memory, as `treeLowerBound`. -/
def treeSucc (fuel : Nat) (m : σ) (node : Addr) : Option (σ × Option Addr) :=
  let m := treeHeadPtr m
  (succ fuel (nodes m) node).map fun a => (m, ofSearch a)

/-- `rbtree.rs` `next(node)` on memory: the node's right chain neighbour. -/
def treeNext (m : σ) (node : Addr) : Addr := Oris.RB.Heap.next (nodes m) node

/-! ## §2's two obligations, stated

These are propositions, not theorems. `writeBack_readsBack` (`Mem/WriteBack.lean`) proves the
second as it stands. `insertWritesWithin` and `eraseWritesWithin` (`Mem/FreeTree.lean`) prove
the first on a memory that holds the free tree of `L` (`FreeTree`), so that `L` lists exactly the
indexed nodes. -/

/-- Obligation 1, for `insert_counted`: every record the heap layer's operation changes is in
`treeHead :: node :: L`. -/
def InsertWritesWithin (fuel : Nat) (m : σ) (L : List Addr) (node : Addr) : Prop :=
  ∀ H kind rot, insertCounted cmpWord (key m) fuel (nodes m) treeHead node = some (H, kind, rot) →
    ∀ a, a ∉ treeHead :: node :: L → H a = nodes m a

/-- Obligation 1, for `erase_counted`, whose node is in `L`: every record it changes is in
`treeHead :: L`. -/
def EraseWritesWithin (fuel : Nat) (m : σ) (L : List Addr) (node : Addr) : Prop :=
  ∀ H kind rot, eraseCounted fuel (nodes m) treeHead node = some (H, kind, rot) →
    ∀ a, a ∉ treeHead :: L → H a = nodes m a

/-- Records at `a` and `b` (40 bytes each) share no word. -/
def RecordsApart (a b : Addr) : Prop := a + 40 ≤ b ∨ b + 40 ≤ a

/-- A record its five words can hold: every pointer below `2^64`, and the `parent` one a multiple
of 4, since its word keeps the colour and the side in the two low bits. -/
structure Encodable (r : NodeRec) : Prop where
  /-- The left child fits a word. -/
  left : r.left < 2 ^ 64
  /-- The right child fits a word. -/
  right : r.right < 2 ^ 64
  /-- The left chain neighbour fits a word. -/
  prev : r.prev < 2 ^ 64
  /-- The right chain neighbour fits a word. -/
  next : r.next < 2 ^ 64
  /-- The parent fits a word and leaves the two tag bits free. -/
  parent : r.parent < 2 ^ 64 ∧ r.parent % 4 = 0

/-- Obligation 2, for a memory that keeps the laws (`LawfulWordMem`): when the records of `L`
share no word and the written ones can be encoded (`Encodable`, so the tag bits and `ofAddr` lose
nothing), the view of the written memory is the written heap on `L`, and every word outside `L`'s
records is unchanged. -/
def WriteBackReadsBack (σ : Type) [WordMem σ] [LawfulWordMem σ] (L : List Addr) : Prop :=
  ∀ (m : σ) (h : Heap), L.Pairwise RecordsApart →
    (∀ a ∈ L, Encodable (h a)) →
    (∀ a ∈ L, nodes (writeBack m L h) a = h a) ∧
    (∀ x, (∀ a ∈ L, x + 8 ≤ a ∨ a + 40 ≤ x) → rd (writeBack m L h) x = rd m x)

end Oris.Mem
