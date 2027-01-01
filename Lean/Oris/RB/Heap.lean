-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.RB.Heap.Model
import Oris.RB.Heap.Rep
import Oris.RB.Heap.Apply
import Oris.RB.Heap.Structural
import Oris.RB.Heap.InsertFixup
import Oris.RB.Heap.EraseFixup
import Oris.RB.Heap.CachedRoot
import Oris.RB.Heap.Counted
import Oris.RB.Heap.Footprint
import Oris.RB.Heap.Chains
import Oris.RB.Heap.Spec
import Oris.RB.Heap.Multi

/-!
# `rbtree.rs`'s pointer code, on a model heap

Steps 1 to 4c of the heap layer, every step of the plan of `Lean/docs/heap-layer.md` (§5, whose
steps 3a–3d prove §4's theorems 2–5, steps 4a and 4b theorem 6, and step 4c theorem 7; theorem 1
is `rotateAt_refines`, in step 2).

- **Step 1, the definitions** (`Heap/Model.lean`). Every function there transcribes one function
  of `Rust/src/rbtree.rs`, **one heap update per Rust write, in the Rust's order**, with every
  read where the Rust reads it. The four searches `tree.rs` calls (`lowerBound`, `upperBound`,
  `succ`, `next`) were added there for the memory layer's step 2a, and `Heap/Search.lean` proves
  what they return.
- **Step 2, the abstraction relation and the first refinement theorem.** `Rep`, `RepPath`,
  `Located` and `Tree` say when a heap represents a zipper state of `Oris/RB/Fixup.lean`, and
  `rotateAt_refines_left` and `rotateAt_refines_right` prove that `rotateAt` (`NodeBase::rotate`)
  performs the zipper's rotation.
- **Step 3a, the structural operations.** `attachTo_refines`, `substituteWith_refines_left` and
  `_right`, and `switchWith_refines` prove that `attach_to`, `substitute_with` and `switch_with`
  perform the zipper steps `insert` and `eraseAt` take: fill an empty hole with a red leaf,
  splice out a node with at most one child, put another address at a node's position. Each
  operation, `rotateAt` included, also has a per-address description of its result (`_apply`)
  and the list of records it changes (`_frame`).
- **Step 3b, `insert_fixup`.** `insertFixupLoop_refines` and `insertFixup_refines` prove that
  `insert_fixup` performs `insFix`: the same tree and the same rotation count, from any located
  node in a tree with a black root, given enough fuel. `insertFixup_refines_depth` is the first
  fuel theorem: fuel at least the tree's depth is enough.
- **Step 3c, `erase_fixup`.** `eraseFixupLoop_refines` and `eraseFixupHpha_refines` prove that
  `erase_fixup`, in HPHA's reading (the root re-read), performs `delFix`: the same tree and the
  same rotation count, from any located subtree, the hole possibly empty, given the hole invariant
  (for the sentinel, its scratch `parent` and side name the slot), `DelFixClean` and enough fuel.
  `eraseFixupHpha_refines_depth` is the second fuel theorem.
- **Step 3d, the cached root.** `eraseFixup_cached_eq` proves that `erase_fixup` reading the root
  once, as the Rust does, and re-reading it, as HPHA does, return the same heap and the same
  rotation count, on every input of step 3c's theorem, in a tree with a black root (on a red root
  they can differ). Step 3c's theorems follow for the Rust's reading: `eraseFixup_refines` and
  `eraseFixup_refines_depth`. Each hypothesis is needed: `eraseFixup_cached_eq_needs_delFixClean`,
  `_needs_hole` and `_needs_blackRoot` give a heap on which the readings differ without it.
- **Step 4a, the descents and the `Node` branches.** `insertDescent_refines` and
  `successorDescent_refines` prove that the counted operations' descents perform `zoom` and
  `leftmost`, with the fuel that suffices. `insertCounted_refines` proves that `insert_counted`
  performs `Oris.RB.insert`, both branches, in a tree with a black root (in the `Chain` branch, the
  tree is unchanged). `eraseCounted_refines` proves that `erase_counted`'s `Node` branch performs
  `eraseAt` at a located node that is not chained (`!chained h node`), given a black root and
  `EraseAtClean`; it takes no hole-invariant hypothesis, its proof establishing `erase_fixup`'s
  from `substitute_with`'s and `switch_with`'s writes. Each hypothesis about the starting state is
  needed (`insertCounted_refines_needs_blackRoot`, `eraseCounted_refines_needs_blackRoot`,
  `_needs_notChained`, `_needs_eraseAtClean`).
- **Step 4b, the chains.** `Groups h head t g` says that each attached node of `t` heads a ring, on
  `next` and back on `prev`, through the other members of its group, `g a`, which are detached,
  real, listed once, outside the tree and in one group; `Stored t g x`, that the multi-tree stores
  `x`. One theorem per branch gives the new tree, groups and stored set: `eraseCounted_link`,
  `eraseCounted_promote` (given `head ≠ null`), `eraseCounted_node` (the groups give `!chained`:
  `Groups.not_chained`) and `insertCounted_groups`. `Keyed` (the members compare equal to their
  attached node) is kept by every branch. The `Node` branches keep the groups because the fix-ups
  write no chain link and no record outside the tree and the sentinel: `Footprint`, carried by the
  `_frame` cores of the fix-up and counted theorems (`insertFixup_refines_frame`,
  `eraseFixup_refines_frame`, `eraseCounted_refines_frame`, ...). Each hypothesis about the starting
  state is needed (`eraseCounted_promote_needs_headNotNull`, `eraseCounted_node_needs_alone`,
  `_needs_eraseAtClean`, `_needs_blackRoot`, `insertCounted_groups_needs_blackRoot`).
- **Step 4c, the transfer theorems.** `insertCounted_spec` and `eraseCounted_spec` restate
  `insert_spec` and `eraseAt_spec` (at a node's location, `eraseAt_spec_fill`) for the pointer
  code: on a heap representing an ordered, valid red-black tree with a black root,
  `insert_counted`, and `erase_counted`'s `Node` branch at a node that is not chained, return a
  heap representing an ordered, valid tree with a black root, holding the right elements, after
  at most two or three rotations. `eraseCounted_promote_spec` does the same for the `Promote`
  branch, given groups that keep the keys (no rotation, the same black height); the `Link`
  branch leaves the tree as it is (`eraseCounted_link`). `Fixup.lean`'s `red?_of_balanced` and
  `eraseAtClean_of_balanced` derive the black root and `EraseAtClean` from validity. Each
  hypothesis about the starting state is needed (`insertCounted_spec_needs_ordered`,
  `_needs_balanced`, `eraseCounted_spec_needs_ordered`, `_needs_balanced`, `_needs_notChained`,
  `eraseCounted_promote_spec_needs_keyed`, `_needs_headNotNull`, `_needs_ordered`,
  `_needs_balanced`). The model's `erase_counted` calls `erase_fixup` as the Rust does; the
  cross-check no longer runs HPHA's reading beside it (the note's §7, decision 8).

## The files

Every declaration lives in the namespace `Oris.RB.Heap`, whichever file defines it.

- `Heap/Model.lean`: the model (the note's §2) and the transcriptions, with the list of
  departures.
- `Heap/Rep.lean`: the abstraction relation and its lemmas.
- `Heap/Apply.lean`: each structural operation address by address (`_apply`, `_frame`), and the
  colour writes.
- `Heap/Structural.lean`: `rotate`, `attach_to`, `substitute_with` and `switch_with` perform their
  zipper steps.
- `Heap/InsertFixup.lean`: `insert_fixup` performs `insFix`; the first fuel theorem.
- `Heap/EraseFixup.lean`: `erase_fixup`, HPHA's reading, performs `delFix`; the second fuel
  theorem.
- `Heap/CachedRoot.lean`: the two readings of `erase_fixup`'s root agree; step 3c's theorems for
  the Rust's reading.
- `Heap/Counted.lean`: the descents, `insert_counted`, and `erase_counted`'s `Node` branch perform
  their zipper operations.
- `Heap/Footprint.lean`: what the tree's pointer code leaves alone (`Footprint`, `LinksClosed`)
  and what it stores (`Writes`).
- `Heap/Chains.lean`: the equal-key chains, every branch of the counted operations.
- `Heap/Spec.lean`: the transfer theorems.
- `Heap/Multi.lean`: the multi-tree as one relation (`MultiTree`), kept by every branch of the
  counted operations, and what those operations write (added for the memory layer, step 4a).
- `Heap/Search.lean`: what `lower_bound`, `upper_bound`, `succ` and `next` return on a multi-tree
  (added for the memory layer, step 5).

The type `Heap` lives at `Oris.RB.Heap.Heap`, so `Heap.modify` is `Oris.RB.Heap.Heap.modify`.
-/
