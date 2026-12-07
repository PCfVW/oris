-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.RB.Heap.Chains

/-!
# Step 4c: the transfer theorems

`Lean/docs/heap-layer.md`, §4, theorem 7. `Oris/RB/Fixup.lean`'s specifications, `insert_spec`
and `eraseAt_spec_fill`, restated for `rbtree.rs`'s pointer code: on a heap representing an
ordered, valid red-black tree with a black root, `insert_counted` and `erase_counted`'s `Node`
branch return a heap representing a tree that is ordered and valid, with a black root, holding
the right elements, after at most two or three rotations; so does the `Promote` branch, with no
rotation, given groups that keep the keys and the sentinel at a real address. The `Link` branch
leaves the tree as it is (`eraseCounted_link`), as does `insert_counted`'s `Chain` branch, so
every branch of the counted operations keeps the tree ordered and valid, under each theorem's
hypotheses. `Tree.located_of_mem` locates any attached node, as the erase theorems take it.

The hypotheses of step 4a's theorems about the tree, the black root and `EraseAtClean`, follow
from validity by `Fixup.lean`'s `red?_of_balanced` and `eraseAtClean_of_balanced`, so the
theorems take what a reader would ask of the tree, and nothing about how the fix-ups work. With
step 4b's theorems, the same two lemmas discharge the hypotheses of `eraseCounted_node` and
`insertCounted_groups`.

- `insertCounted_spec`: `insert_counted` on an ordered, valid tree: in the `Chain` branch, the
  tree is unchanged, with no rotation, and holds an element whose key compares equal to the
  node's; in the `Node` branch, the tree holds the same elements, in the same order, as the
  library's verified `RBNode.insert`, ordered and valid, after at most two rotations.
- `eraseCounted_spec`: `erase_counted`'s `Node` branch, at a node that is not chained, in an
  ordered, valid tree: the tree holds the old one's elements but the node, in order, ordered and
  valid, after at most three rotations.
- `eraseCounted_promote_spec`: `erase_counted`'s `Promote` branch, in an ordered, valid tree whose
  groups keep the keys (`Keyed`): the member `m` takes the node's place, and the tree holds the
  old one's elements with `m` for the node, in order, ordered and valid with the same black
  height.

Each hypothesis about the starting state is needed (`insertCounted_spec_needs_ordered`,
`_needs_balanced`; `eraseCounted_spec_needs_ordered`, `_needs_balanced`, `_needs_notChained`;
`eraseCounted_promote_spec_needs_keyed`, `_needs_headNotNull`, `_needs_ordered`,
`_needs_balanced`), by concrete heaps checked by the kernel; the others say what the input is (a
tree, a located node, a fresh node, the groups, the node's group with `m` first) or bound the
fuel. `Groups` is to the groups what `Tree` is to the tree: without it `g` means nothing, so no
counterexample can drop it alone (as at step 4b).
-/

namespace Oris.RB

namespace Heap

open RBTree (RBNode RBColor)
open RBTree.RBNode (Path)

/-- **`insert_counted` is correct**: on a heap representing an ordered, valid red-black tree with
a black root, inserting a real address not in the tree, with fuel at least the tree's depth plus
one, returns `Oris.RB.insert`'s kind and rotation count and a heap representing its tree, which
`insert_spec` describes: in the `Chain` branch, the tree is unchanged, with no rotation, and holds
an element whose key compares equal to the node's; in the `Node` branch, it holds the same
elements, in the same order, as the library's verified `RBNode.insert`, ordered and valid, after
at most two rotations. -/
theorem insertCounted_spec {α : Type _} {cmp : α → α → Ordering} {key : Addr → α}
    {fuel : Nat} {h : Heap} {head node : Addr} {T : RBNode Addr} {n : Nat} (hT : Tree h head T)
    (ho : T.Ordered (fun a b => cmp (key a) (key b))) (hb : T.Balanced .black n)
    (hn : node ≠ head) (hn0 : node ≠ null) (hfresh : node ∉ T.toList) (hf : T.depth + 1 ≤ fuel) :
    ∃ H, insertCounted cmp key fuel h head node =
        some (H, (insert (fun a b => cmp (key a) (key b)) T node).2) ∧
      Tree H head (insert (fun a b => cmp (key a) (key b)) T node).1 ∧
      ((insert (fun a b => cmp (key a) (key b)) T node).2.1 = .chain →
        (insert (fun a b => cmp (key a) (key b)) T node).1 = T ∧
        (insert (fun a b => cmp (key a) (key b)) T node).2.2 = 0 ∧
        ∃ x, x ∈ T ∧ cmp (key node) (key x) = .eq) ∧
      ((insert (fun a b => cmp (key a) (key b)) T node).2.1 = .node →
        (insert (fun a b => cmp (key a) (key b)) T node).1.toList =
          (T.insert (fun a b => cmp (key a) (key b)) node).toList ∧
        (insert (fun a b => cmp (key a) (key b)) T node).1.Ordered
          (fun a b => cmp (key a) (key b)) ∧
        (∃ m, (insert (fun a b => cmp (key a) (key b)) T node).1.Balanced .black m) ∧
        (insert (fun a b => cmp (key a) (key b)) T node).2.2 ≤ 2) := by
  obtain ⟨H, hH, hT'⟩ := insertCounted_refines hT hn hn0 hfresh (red?_of_balanced hb) hf
  refine ⟨H, hH, hT', ?_⟩
  have hs := insert_spec ho hb node
  revert hs
  rcases insert (fun a b => cmp (key a) (key b)) T node with ⟨t', _ | _, rot⟩
  · intro hs; exact ⟨fun _ => hs, fun e => InsertKind.noConfusion e⟩
  · intro hs; exact ⟨fun e => InsertKind.noConfusion e, fun _ => hs⟩

/-- **Every attached node can be located**: in a heap representing a tree, each of its nodes is
the root of a subtree located at its path, as the erase theorems take it. -/
theorem Tree.located_of_mem {h : Heap} {head node : Addr} {T : RBNode Addr} (hT : Tree h head T)
    (hn : node ∈ T.toList) : ∃ (P : Addr) (S : Side) (c : RBColor) (l r : RBNode Addr)
      (path : Path Addr), T = path.fill (.node c l node r) ∧
      Located h head node P S (.node c l node r) path := by
  obtain ⟨c, l, r, path, rfl⟩ := exists_fill_of_mem hn
  obtain ⟨a, P, S, hl⟩ := Located.down_graft (q := path) (p := .root) (tree_iff_located.1 hT)
  rw [graft_root] at hl
  obtain rfl := hl.1.node_inv.eq
  exact ⟨P, S, c, l, r, path, rfl, hl⟩

/-- **`erase_counted`'s `Node` branch is correct**: on a heap representing an ordered, valid
red-black tree with a black root, erasing a located node that is not chained (`!chained h node`;
`Groups.not_chained` gives it for a node alone in its group), with fuel at least the tree's depth,
returns `Node` and a heap representing `eraseAt`'s tree, which `eraseAt_spec_fill` describes: it
holds the old tree's elements but the node, in order, ordered and valid, after at most three
rotations. -/
theorem eraseCounted_spec {cmp : Addr → Addr → Ordering} {fuel : Nat} {h : Heap}
    {head node P : Addr} {S : Side} {c : RBColor} {l r : RBNode Addr} {path : Path Addr}
    {n : Nat} (hl : Located h head node P S (.node c l node r) path)
    (hch : chained h node = false) (ho : (path.fill (.node c l node r)).Ordered cmp)
    (hb : (path.fill (.node c l node r)).Balanced .black n)
    (hf : (path.fill (.node c l node r)).depth ≤ fuel) :
    ∃ H, eraseCounted fuel h head node = some (H, .node, (eraseAt path (.node c l node r)).2) ∧
      Tree H head (eraseAt path (.node c l node r)).1 ∧
      (eraseAt path (.node c l node r)).1.toList = path.withList (l.toList ++ r.toList) ∧
      (eraseAt path (.node c l node r)).1.Ordered cmp ∧
      (∃ m, (eraseAt path (.node c l node r)).1.Balanced .black m) ∧
      (eraseAt path (.node c l node r)).2 ≤ 3 :=
  let ⟨H, hH, hT⟩ := eraseCounted_refines hl hch (eraseAtClean_of_balanced hb)
    (red?_of_balanced hb) hf
  ⟨H, hH, hT, eraseAt_spec_fill ho hb⟩

/-- Putting in an element's place one that stands at least as it does to every other keeps a
list pairwise related: `eraseCounted_promote_spec`'s order. -/
private theorem pairwise_replace {β : Type _} {R : β → β → Prop} {L₁ L₂ : List β} {x m : β}
    (h : (L₁ ++ x :: L₂).Pairwise R) (hl : ∀ y, R y x → R y m) (hr : ∀ y, R x y → R m y) :
    (L₁ ++ m :: L₂).Pairwise R := by
  rw [List.pairwise_append, List.pairwise_cons] at h ⊢
  obtain ⟨h₁, ⟨hx, h₂⟩, h₁₂⟩ := h
  refine ⟨h₁, ⟨fun y hy => hr y (hx y hy), h₂⟩, fun a ha b hb => ?_⟩
  rcases List.mem_cons.1 hb with rfl | hb
  · exact hl a (h₁₂ a ha x (List.mem_cons_self ..))
  · exact h₁₂ a ha b (List.mem_cons_of_mem _ hb)

/-- **`erase_counted`'s `Promote` branch is correct**: on a heap representing an ordered, valid
red-black tree with a black root, whose groups (`Groups`) keep the keys (`Keyed`), erasing a
located node whose group holds `m` first, with the sentinel at a real address (`head ≠ null`, as
the Rust's is), returns `Promote`, with no rotation, and a heap representing the tree with `m` in
the node's place, which holds the old tree's elements with `m` for the node, in order, ordered
and valid with the same black height. -/
theorem eraseCounted_promote_spec {α : Type _} {cmp : α → α → Ordering} {key : Addr → α}
    {fuel : Nat} {h : Heap} {head node P : Addr} {S : Side} {c : RBColor} {l r : RBNode Addr}
    {path : Path Addr} {g : Addr → List Addr} {m : Addr} {ms : List Addr} {n : Nat}
    (hl : Located h head node P S (.node c l node r) path)
    (hg : Groups h head (path.fill (.node c l node r)) g)
    (hk : Keyed cmp key (path.fill (.node c l node r)) g) (he : g node = m :: ms)
    (hhead : head ≠ null)
    (ho : (path.fill (.node c l node r)).Ordered (fun a b => cmp (key a) (key b)))
    (hb : (path.fill (.node c l node r)).Balanced .black n) :
    ∃ H, eraseCounted fuel h head node = some (H, .promote, 0) ∧
      Tree H head (path.fill (.node c l m r)) ∧
      (path.fill (.node c l m r)).toList = path.withList (l.toList ++ m :: r.toList) ∧
      (path.fill (.node c l m r)).Ordered (fun a b => cmp (key a) (key b)) ∧
      (path.fill (.node c l m r)).Balanced .black n := by
  obtain ⟨hH, hT, -, -⟩ := eraseCounted_promote (fuel := fuel) hl hg he hhead
  refine ⟨_, hH, hT, by rw [Path.fill_toList]; simp, ?_, ?_⟩
  · -- Order: `m` compares equal to `node`, so stands as `node` does to every other element.
    have hlist : ∀ y, (path.fill (.node c l y r)).toList =
        (path.listL ++ l.toList) ++ y :: (r.toList ++ path.listR) := fun y => by
      rw [Path.fill_toList]; simp
    have hm : RBTree.RBNode.cmpEq (fun a b => cmp (key a) (key b)) m node :=
      ⟨fun {_} => hk node (by simp) m (by rw [he]; exact List.mem_cons_self ..)⟩
    have hs := RBTree.RBNode.ordered_iff.1 ho
    rw [hlist] at hs
    rw [RBTree.RBNode.ordered_iff, hlist]
    exact pairwise_replace hs (fun _ hy => hm.lt_congr_right.2 hy)
      (fun _ hy => hm.lt_congr_left.2 hy)
  · -- Validity: the shape and colours are unchanged.
    obtain ⟨_, _, hnode, hpath⟩ := balanced_of_fill hb
    refine hpath.fill ?_
    cases hnode with
    | red hl hr => exact .red hl hr
    | black hl hr => exact .black hl hr

/-! ## Each hypothesis is needed

`CONVENTIONS.md`, § *Statements say what the doc says*: for each hypothesis about the state the
transfer theorems start from (order, validity, `!chained`, the keys, `head ≠ null`), a heap that
meets every other hypothesis, and on which the conclusion fails, checked by the kernel
(`decide`). The order is `compare` on the keys, which are the addresses (`key = id`) unless a
heap says otherwise; the sentinel is at 1 unless a heap says otherwise. -/

/-- Comparing addresses by a key of type `Nat` is transitive: what `not_ordered_of_toList` needs
of the counterexamples' comparisons. -/
private theorem transCmp_key (key : Addr → Nat) :
    Std.TransCmp (fun a b : Addr => compare (key a) (key b)) where
  eq_swap := Std.OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering))
  isLE_trans := Std.TransCmp.isLE_trans (cmp := (compare : Nat → Nat → Ordering))

/-- The heap of `insertCounted_spec_needs_ordered`: the valid, unordered tree
`((· 3R ·) 2B ·)`. -/
private def cexHeapSpecInsUnordered : Heap := fun a =>
  if a = 1 then { left := 2, right := 1, parent := 1 }
  else if a = 2 then { left := 3, right := 1, prev := 2, next := 2, parent := 1 }
  else if a = 3 then { left := 1, right := 1, prev := 3, next := 3, parent := 2, red := true }
  else {}

/-- **`insertCounted_spec` needs the tree ordered**: inserting 4 to the right of the root 2 of
the unordered tree `((· 3R ·) 2B ·)` leaves 3 before 2, so `insert`'s tree is not ordered. -/
theorem insertCounted_spec_needs_ordered :
    ∃ (fuel : Nat) (h : Heap) (head node : Addr) (T : RBNode Addr) (n : Nat),
      Tree h head T ∧ ¬ T.Ordered (fun a b => compare (id a) (id b)) ∧ T.Balanced .black n ∧
      node ≠ head ∧ node ≠ null ∧ node ∉ T.toList ∧ T.depth + 1 ≤ fuel ∧
      ¬ ∃ H, insertCounted compare id fuel h head node =
          some (H, (insert (fun a b => compare (id a) (id b)) T node).2) ∧
        Tree H head (insert (fun a b => compare (id a) (id b)) T node).1 ∧
        ((insert (fun a b => compare (id a) (id b)) T node).2.1 = .chain →
          (insert (fun a b => compare (id a) (id b)) T node).1 = T ∧
          (insert (fun a b => compare (id a) (id b)) T node).2.2 = 0 ∧
          ∃ x, x ∈ T ∧ compare (id node) (id x) = .eq) ∧
        ((insert (fun a b => compare (id a) (id b)) T node).2.1 = .node →
          (insert (fun a b => compare (id a) (id b)) T node).1.toList =
            (T.insert (fun a b => compare (id a) (id b)) node).toList ∧
          (insert (fun a b => compare (id a) (id b)) T node).1.Ordered
            (fun a b => compare (id a) (id b)) ∧
          (∃ m, (insert (fun a b => compare (id a) (id b)) T node).1.Balanced .black m) ∧
          (insert (fun a b => compare (id a) (id b)) T node).2.2 ≤ 2) := by
  refine ⟨3, cexHeapSpecInsUnordered, 1, 4, .node .black (.node .red .nil 3 .nil) 2 .nil, 1,
    ?_, ?_, .black (.red .nil .nil) .nil, by decide, by decide, by decide, by decide, ?_⟩
  · exact ⟨.node (by decide) (by decide) (by decide) (by decide) (by decide)
      (.node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil) .nil,
      by decide, by decide⟩
  · exact not_ordered_of_toList (inst := transCmp_key id) (a := 3) (b := 2) (rest := [])
      (by decide) (by decide)
  · rintro ⟨H, -, -, -, hm⟩
    obtain ⟨-, hord, -, -⟩ := hm (by decide)
    exact not_ordered_of_toList (inst := transCmp_key id) (a := 3) (b := 2) (rest := [4])
      (by decide) (by decide) hord

/-- The heap of `insertCounted_spec_needs_balanced`: the tree `(· 2R ·)`, a red root (step 4a's
`insertCounted_refines_needs_blackRoot`). -/
private def cexHeapSpecInsRedRoot : Heap := fun a =>
  if a = 1 then { left := 2, right := 1, parent := 1 }
  else if a = 2 then { left := 1, right := 1, prev := 2, next := 2, parent := 1, red := true }
  else {}

/-- **`insertCounted_spec` needs the tree valid with a black root**: step 4a's counterexample.
Inserting 3 below the red root 2, the Rust's `insert_fixup` rotates at the sentinel, and the heap
represents only the empty tree, not `insert`'s tree, which holds 3. -/
theorem insertCounted_spec_needs_balanced :
    ∃ (fuel : Nat) (h : Heap) (head node : Addr) (T : RBNode Addr),
      Tree h head T ∧ T.Ordered (fun a b => compare (id a) (id b)) ∧
      (∀ n, ¬ T.Balanced .black n) ∧
      node ≠ head ∧ node ≠ null ∧ node ∉ T.toList ∧ T.depth + 1 ≤ fuel ∧
      ¬ ∃ H, insertCounted compare id fuel h head node =
          some (H, (insert (fun a b => compare (id a) (id b)) T node).2) ∧
        Tree H head (insert (fun a b => compare (id a) (id b)) T node).1 := by
  refine ⟨3, cexHeapSpecInsRedRoot, 1, 3, .node .red .nil 2 .nil, ?_, ?_, ?_, by decide,
    by decide, by decide, by decide, ?_⟩
  · exact ⟨.node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil,
      by decide, by decide⟩
  · simp [RBTree.RBNode.Ordered]
  · intro _ hb
    cases hb
  · rintro ⟨H, e, hT⟩
    have hl : (H 1).left = 1 :=
      eq_of_map_eq_some (f := fun r => (r.1 1).left) e (by decide)
    obtain ⟨hr, -, -⟩ := hT
    rw [hl] at hr
    have hm : 3 ∈ (insert (fun a b => compare (id a) (id b)) (.node .red .nil 2 .nil) 3).1.toList :=
      by decide
    rw [hr.eq_nil_of_head] at hm
    simp at hm

/-- The heap of `eraseCounted_spec_needs_ordered`: the valid, unordered tree
`((· 3R ·) 2B (· 4R ·))`. -/
private def cexHeapSpecEraseUnordered : Heap := fun a =>
  if a = 1 then { left := 2, right := 1, parent := 1 }
  else if a = 2 then { left := 3, right := 4, prev := 2, next := 2, parent := 1 }
  else if a = 3 then { left := 1, right := 1, prev := 3, next := 3, parent := 2, red := true }
  else if a = 4 then
    { left := 1, right := 1, prev := 4, next := 4, parent := 2, red := true, side := .right }
  else {}

/-- **`eraseCounted_spec` needs the tree ordered**: erasing the red leaf 4 of the unordered tree
`((· 3R ·) 2B (· 4R ·))` leaves 3 before 2, so `eraseAt`'s tree is not ordered. -/
theorem eraseCounted_spec_needs_ordered : ∃ (fuel : Nat) (h : Heap) (head node P : Addr)
    (S : Side) (c : RBColor) (l r : RBNode Addr) (path : Path Addr) (n : Nat),
    Located h head node P S (.node c l node r) path ∧ chained h node = false ∧
      ¬ (path.fill (.node c l node r)).Ordered (fun a b => compare (id a) (id b)) ∧
      (path.fill (.node c l node r)).Balanced .black n ∧
      (path.fill (.node c l node r)).depth ≤ fuel ∧
      ¬ ∃ H, eraseCounted fuel h head node = some (H, .node, (eraseAt path (.node c l node r)).2) ∧
        Tree H head (eraseAt path (.node c l node r)).1 ∧
        (eraseAt path (.node c l node r)).1.toList = path.withList (l.toList ++ r.toList) ∧
        (eraseAt path (.node c l node r)).1.Ordered (fun a b => compare (id a) (id b)) ∧
        (∃ m, (eraseAt path (.node c l node r)).1.Balanced .black m) ∧
        (eraseAt path (.node c l node r)).2 ≤ 3 := by
  refine ⟨2, cexHeapSpecEraseUnordered, 1, 4, 2, .right, .red, .nil, .nil,
    .right .black (.node .red .nil 3 .nil) 2 .root, 1, ⟨?_, ?_⟩, by decide, ?_,
    .black (.red .nil .nil) (.red .nil .nil), by decide, ?_⟩
  · exact .node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil
  · exact .right (by decide) (by decide) (by decide) (by decide)
      (.node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil)
      (.root (by decide) (by decide) (by decide))
  · exact not_ordered_of_toList (inst := transCmp_key id) (a := 3) (b := 2) (rest := [4])
      (by decide) (by decide)
  · rintro ⟨H, -, -, -, hord, -⟩
    exact not_ordered_of_toList (inst := transCmp_key id) (a := 3) (b := 2) (rest := [])
      (by decide) (by decide) hord

/-- The heap of `eraseCounted_spec_needs_balanced`: the ordered, unbalanced tree
`((· 2B ·) 3B ·)` (step 4a's `eraseCounted_refines_needs_eraseAtClean`, relabelled to be
ordered). -/
private def cexHeapSpecEraseUnbalanced : Heap := fun a =>
  if a = 1 then { left := 3, right := 1, parent := 1 }
  else if a = 3 then { left := 2, right := 1, prev := 3, next := 3, parent := 1 }
  else if a = 2 then { left := 1, right := 1, prev := 2, next := 2, parent := 3 }
  else {}

/-- **`eraseCounted_spec` needs the tree valid**: erasing the black leaf 2 of the ordered,
unbalanced tree `((· 2B ·) 3B ·)`, whose sibling is empty, `erase_fixup` paints the sentinel red,
so the heap is no tree at all. -/
theorem eraseCounted_spec_needs_balanced : ∃ (fuel : Nat) (h : Heap) (head node P : Addr)
    (S : Side) (c : RBColor) (l r : RBNode Addr) (path : Path Addr),
    Located h head node P S (.node c l node r) path ∧ chained h node = false ∧
      (path.fill (.node c l node r)).Ordered (fun a b => compare (id a) (id b)) ∧
      (∀ n, ¬ (path.fill (.node c l node r)).Balanced .black n) ∧
      (path.fill (.node c l node r)).depth ≤ fuel ∧
      ¬ ∃ H, eraseCounted fuel h head node = some (H, .node, (eraseAt path (.node c l node r)).2) ∧
        Tree H head (eraseAt path (.node c l node r)).1 := by
  refine ⟨3, cexHeapSpecEraseUnbalanced, 1, 2, 3, .left, .black, .nil, .nil,
    .left .black .root 3 .nil, ⟨?_, ?_⟩, by decide, ?_, ?_, by decide, ?_⟩
  · exact .node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil
  · exact .left (by decide) (by decide) (by decide) (by decide) .nil
      (.root (by decide) (by decide) (by decide))
  · rw [RBTree.RBNode.ordered_iff]
    exact List.pairwise_pair.2 ⟨fun {_} => by decide⟩
  · intro _ hb
    cases hb with
    | black hl hr => cases hr; cases hl
  · rintro ⟨H, e, hT⟩
    have hr : (H 1).red = true :=
      eq_of_map_eq_some (f := fun r => (r.1 1).red) e (by decide)
    obtain ⟨-, -, this⟩ := hT
    rw [hr] at this
    cases this

/-- The heap of `eraseCounted_spec_needs_notChained`: the tree `(· 2B ·)`, whose node 2 has an
equal-key duplicate 3 on its chain (step 4a's `eraseCounted_refines_needs_notChained`). -/
private def cexHeapSpecChained : Heap := fun a =>
  if a = 1 then { left := 2, right := 1, parent := 1 }
  else if a = 2 then { left := 1, right := 1, prev := 3, next := 3, parent := 1 }
  else if a = 3 then { prev := 2, next := 2 }
  else {}

/-- **`eraseCounted_spec` needs `!chained`**: a node with an equal-key duplicate hands its
position to it (`Promote`), so `erase_counted` does not return `Node`. -/
theorem eraseCounted_spec_needs_notChained : ∃ (fuel : Nat) (h : Heap) (head node P : Addr)
    (S : Side) (c : RBColor) (l r : RBNode Addr) (path : Path Addr) (n : Nat),
    Located h head node P S (.node c l node r) path ∧ ¬ chained h node = false ∧
      (path.fill (.node c l node r)).Ordered (fun a b => compare (id a) (id b)) ∧
      (path.fill (.node c l node r)).Balanced .black n ∧
      (path.fill (.node c l node r)).depth ≤ fuel ∧
      ¬ ∃ H, eraseCounted fuel h head node = some (H, .node, (eraseAt path (.node c l node r)).2) ∧
        Tree H head (eraseAt path (.node c l node r)).1 := by
  refine ⟨1, cexHeapSpecChained, 1, 2, 1, .left, .black, .nil, .nil, .root, 1, ⟨?_, ?_⟩,
    by decide, ?_, .black .nil .nil, by decide, ?_⟩
  · exact .node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil
  · exact .root (by decide) (by decide) (by decide)
  · simp [Path.fill, RBTree.RBNode.Ordered]
  · rintro ⟨H, e, -⟩
    have e₁ := eq_of_map_eq_some (f := fun r => r.2.1) (v := .promote) e (by decide)
    simp at e₁

/-! ### `eraseCounted_promote_spec`

Its hypotheses about the starting state are the keys (`Keyed`), `head ≠ null`, order and
validity; `Groups` says what the groups are. The member `m` must compare equal to the node it
replaces, so the keys of the last three heaps are the addresses halved (`key a = a / 2`: 2 and 3
alike, 4 and 5 alike); `_needs_keyed`'s are the addresses. -/

/-- The heap of `eraseCounted_promote_spec_needs_keyed`: the tree `((· 4R ·) 5B ·)`, node 5's
group holding 3. -/
private def cexHeapPromoteUnkeyed : Heap := fun a =>
  if a = 1 then { left := 5, right := 1, parent := 1 }
  else if a = 5 then { left := 4, right := 1, prev := 3, next := 3, parent := 1 }
  else if a = 4 then { left := 1, right := 1, prev := 4, next := 4, parent := 5, red := true }
  else if a = 3 then { prev := 5, next := 5 }
  else {}

/-- **`eraseCounted_promote_spec` needs the keys kept**: with the addresses for keys, 3 in node
5's group does not compare equal to 5; promoting it into the root of `((· 4R ·) 5B ·)` leaves 4
before 3, so the tree is not ordered. -/
theorem eraseCounted_promote_spec_needs_keyed :
    ∃ (key : Addr → Nat) (fuel : Nat) (h : Heap) (head node P : Addr) (S : Side) (c : RBColor)
      (l r : RBNode Addr) (path : Path Addr) (g : Addr → List Addr) (m : Addr) (ms : List Addr)
      (n : Nat),
      Located h head node P S (.node c l node r) path ∧
      Groups h head (path.fill (.node c l node r)) g ∧
      ¬ Keyed compare key (path.fill (.node c l node r)) g ∧ g node = m :: ms ∧
      head ≠ null ∧
      (path.fill (.node c l node r)).Ordered (fun a b => compare (key a) (key b)) ∧
      (path.fill (.node c l node r)).Balanced .black n ∧
      ¬ ∃ H, eraseCounted fuel h head node = some (H, .promote, 0) ∧
        Tree H head (path.fill (.node c l m r)) ∧
        (path.fill (.node c l m r)).toList = path.withList (l.toList ++ m :: r.toList) ∧
        (path.fill (.node c l m r)).Ordered (fun a b => compare (key a) (key b)) ∧
        (path.fill (.node c l m r)).Balanced .black n := by
  refine ⟨id, 1, cexHeapPromoteUnkeyed, 1, 5, 1, .left, .black, .node .red .nil 4 .nil, .nil,
    .root, fun a => if a = 5 then [3] else [], 3, [], 1, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    by unfold Keyed; decide, by decide, by decide, ?_, .black (.red .nil .nil) .nil, ?_⟩
  · exact .node (by decide) (by decide) (by decide) (by decide) (by decide)
      (.node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil) .nil
  · exact .root (by decide) (by decide) (by decide)
  · intro a ha
    simp at ha
    rcases ha with rfl | rfl <;>
      first
      | exact linked_pair.2 ⟨by decide, by decide⟩
      | exact linked_cons_cons.2 ⟨by decide, by decide, linked_pair.2 ⟨by decide, by decide⟩⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · rw [RBTree.RBNode.ordered_iff]
    exact List.pairwise_pair.2 ⟨fun {_} => by decide⟩
  · rintro ⟨H, -, -, -, hord, -⟩
    exact not_ordered_of_toList (inst := transCmp_key id) (a := 4) (b := 3) (rest := [])
      (by decide) (by decide) hord

/-- The heap of `eraseCounted_promote_spec_needs_headNotNull`: the tree `(· 2B ·)` with the
sentinel at the null address 0, node 2's group holding 3 (step 4b's
`eraseCounted_promote_needs_headNotNull`). -/
private def cexHeapPromoteNullHead : Heap := fun a =>
  if a = 0 then { left := 2, right := 0, parent := 0 }
  else if a = 2 then { left := 0, right := 0, prev := 3, next := 3, parent := 0 }
  else if a = 3 then { prev := 2, next := 2 }
  else {}

/-- **`eraseCounted_promote_spec` needs `head ≠ null`**: step 4b's counterexample, its keys kept
and its tree ordered and valid. `erase_counted` reads the attached root 2 as a member and unlinks
it (`Link`) instead of promoting 3. -/
theorem eraseCounted_promote_spec_needs_headNotNull :
    ∃ (key : Addr → Nat) (fuel : Nat) (h : Heap) (head node P : Addr) (S : Side) (c : RBColor)
      (l r : RBNode Addr) (path : Path Addr) (g : Addr → List Addr) (m : Addr) (ms : List Addr)
      (n : Nat),
      Located h head node P S (.node c l node r) path ∧
      Groups h head (path.fill (.node c l node r)) g ∧
      Keyed compare key (path.fill (.node c l node r)) g ∧ g node = m :: ms ∧
      ¬ head ≠ null ∧
      (path.fill (.node c l node r)).Ordered (fun a b => compare (key a) (key b)) ∧
      (path.fill (.node c l node r)).Balanced .black n ∧
      ¬ ∃ H, eraseCounted fuel h head node = some (H, .promote, 0) ∧
        Tree H head (path.fill (.node c l m r)) ∧
        (path.fill (.node c l m r)).toList = path.withList (l.toList ++ m :: r.toList) ∧
        (path.fill (.node c l m r)).Ordered (fun a b => compare (key a) (key b)) ∧
        (path.fill (.node c l m r)).Balanced .black n := by
  refine ⟨(· / 2), 1, cexHeapPromoteNullHead, 0, 2, 0, .left, .black, .nil, .nil, .root,
    fun a => if a = 2 then [3] else [], 3, [], 1, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    by unfold Keyed; decide, by decide, by decide, ?_, .black .nil .nil, ?_⟩
  · exact .node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil
  · exact .root (by decide) (by decide) (by decide)
  · intro a ha
    have ha : a = 2 := by simpa using ha
    subst ha
    exact linked_cons_cons.2 ⟨by decide, by decide, linked_pair.2 ⟨by decide, by decide⟩⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · simp [Path.fill, RBTree.RBNode.Ordered]
  · rintro ⟨H, e, -⟩
    have e₁ := eq_of_map_eq_some (f := fun r => r.2.1) (v := .link) e (by decide)
    simp at e₁

/-- The heap of `eraseCounted_promote_spec_needs_ordered`: the valid, unordered tree
`((· 5R ·) 2B ·)`, node 2's group holding 3. -/
private def cexHeapPromoteUnordered : Heap := fun a =>
  if a = 1 then { left := 2, right := 1, parent := 1 }
  else if a = 2 then { left := 5, right := 1, prev := 3, next := 3, parent := 1 }
  else if a = 5 then { left := 1, right := 1, prev := 5, next := 5, parent := 2, red := true }
  else if a = 3 then { prev := 2, next := 2 }
  else {}

/-- **`eraseCounted_promote_spec` needs the tree ordered**: with the halved addresses for keys,
`((· 5R ·) 2B ·)` holds the key 2 before the key 1, and promoting 3 (the key 1, as 2) into the
root leaves it so. -/
theorem eraseCounted_promote_spec_needs_ordered :
    ∃ (key : Addr → Nat) (fuel : Nat) (h : Heap) (head node P : Addr) (S : Side) (c : RBColor)
      (l r : RBNode Addr) (path : Path Addr) (g : Addr → List Addr) (m : Addr) (ms : List Addr)
      (n : Nat),
      Located h head node P S (.node c l node r) path ∧
      Groups h head (path.fill (.node c l node r)) g ∧
      Keyed compare key (path.fill (.node c l node r)) g ∧ g node = m :: ms ∧
      head ≠ null ∧
      ¬ (path.fill (.node c l node r)).Ordered (fun a b => compare (key a) (key b)) ∧
      (path.fill (.node c l node r)).Balanced .black n ∧
      ¬ ∃ H, eraseCounted fuel h head node = some (H, .promote, 0) ∧
        Tree H head (path.fill (.node c l m r)) ∧
        (path.fill (.node c l m r)).toList = path.withList (l.toList ++ m :: r.toList) ∧
        (path.fill (.node c l m r)).Ordered (fun a b => compare (key a) (key b)) ∧
        (path.fill (.node c l m r)).Balanced .black n := by
  refine ⟨(· / 2), 1, cexHeapPromoteUnordered, 1, 2, 1, .left, .black, .node .red .nil 5 .nil,
    .nil, .root, fun a => if a = 2 then [3] else [], 3, [], 1, ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by unfold Keyed; decide, by decide, by decide, ?_,
    .black (.red .nil .nil) .nil, ?_⟩
  · exact .node (by decide) (by decide) (by decide) (by decide) (by decide)
      (.node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil) .nil
  · exact .root (by decide) (by decide) (by decide)
  · intro a ha
    simp at ha
    rcases ha with rfl | rfl <;>
      first
      | exact linked_pair.2 ⟨by decide, by decide⟩
      | exact linked_cons_cons.2 ⟨by decide, by decide, linked_pair.2 ⟨by decide, by decide⟩⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact not_ordered_of_toList (inst := transCmp_key (· / 2)) (a := 5) (b := 2) (rest := [])
      (by decide) (by decide)
  · rintro ⟨H, -, -, -, hord, -⟩
    exact not_ordered_of_toList (inst := transCmp_key (· / 2)) (a := 5) (b := 3) (rest := [])
      (by decide) (by decide) hord

/-- The heap of `eraseCounted_promote_spec_needs_balanced`: the ordered, unbalanced tree
`((· 2B ·) 4B ·)`, node 4's group holding 5. -/
private def cexHeapPromoteUnbalanced : Heap := fun a =>
  if a = 1 then { left := 4, right := 1, parent := 1 }
  else if a = 4 then { left := 2, right := 1, prev := 5, next := 5, parent := 1 }
  else if a = 2 then { left := 1, right := 1, prev := 2, next := 2, parent := 4 }
  else if a = 5 then { prev := 4, next := 4 }
  else {}

/-- **`eraseCounted_promote_spec` needs the tree valid**: promoting 5 (the key 2, as 4) into the
root of the unbalanced tree `((· 2B ·) 4B ·)` changes no colour and no shape, so the tree is
still unbalanced. -/
theorem eraseCounted_promote_spec_needs_balanced :
    ∃ (key : Addr → Nat) (fuel : Nat) (h : Heap) (head node P : Addr) (S : Side) (c : RBColor)
      (l r : RBNode Addr) (path : Path Addr) (g : Addr → List Addr) (m : Addr) (ms : List Addr)
      (n : Nat),
      Located h head node P S (.node c l node r) path ∧
      Groups h head (path.fill (.node c l node r)) g ∧
      Keyed compare key (path.fill (.node c l node r)) g ∧ g node = m :: ms ∧
      head ≠ null ∧
      (path.fill (.node c l node r)).Ordered (fun a b => compare (key a) (key b)) ∧
      (∀ n', ¬ (path.fill (.node c l node r)).Balanced .black n') ∧
      ¬ ∃ H, eraseCounted fuel h head node = some (H, .promote, 0) ∧
        Tree H head (path.fill (.node c l m r)) ∧
        (path.fill (.node c l m r)).toList = path.withList (l.toList ++ m :: r.toList) ∧
        (path.fill (.node c l m r)).Ordered (fun a b => compare (key a) (key b)) ∧
        (path.fill (.node c l m r)).Balanced .black n := by
  refine ⟨(· / 2), 1, cexHeapPromoteUnbalanced, 1, 4, 1, .left, .black, .node .black .nil 2 .nil,
    .nil, .root, fun a => if a = 4 then [5] else [], 5, [], 1, ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by unfold Keyed; decide, by decide, by decide, ?_, ?_, ?_⟩
  · exact .node (by decide) (by decide) (by decide) (by decide) (by decide)
      (.node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil) .nil
  · exact .root (by decide) (by decide) (by decide)
  · intro a ha
    simp at ha
    rcases ha with rfl | rfl <;>
      first
      | exact linked_pair.2 ⟨by decide, by decide⟩
      | exact linked_cons_cons.2 ⟨by decide, by decide, linked_pair.2 ⟨by decide, by decide⟩⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · rw [RBTree.RBNode.ordered_iff]
    exact List.pairwise_pair.2 ⟨fun {_} => by decide⟩
  · intro _ hb
    cases hb with
    | black hl hr => cases hr; cases hl
  · rintro ⟨H, -, -, -, -, hb⟩
    cases hb with
    | black hl hr => cases hr; cases hl

end Heap

end Oris.RB
