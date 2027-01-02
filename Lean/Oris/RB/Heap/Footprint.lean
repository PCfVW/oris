-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.RB.Heap.Structural

/-!
# Footprints: what the tree's pointer code leaves alone, and what it stores

Step 4b of the heap layer (`Lean/docs/heap-layer.md`, §4, theorem 6) needs to know what the
fix-ups, and `erase_counted`'s `Node` branch, do *not* write: the chain links of every record, and
the records outside the tree, where the members of the equal-key chains live (`attach_to`, which
`insert_counted`'s `Node` branch runs before `insert_fixup`, writes the new node's own links, and
`Chains.lean` follows it apart). The memory layer also needs what they do write
(`docs/memory-layer.md`, §14). Three relations say it, about the model alone:

- `Footprint head L h H`: from `h` to `H`, no record's `prev` or `next` changes, and no record
  changes at all outside the sentinel and the addresses of `L`, and every link that changes holds
  one of these.
- `Writes V h H`: from `h` to `H`, every link that changes holds an address of `V`.
- `LinksClosed head L h`: every child link of the sentinel and of `L`'s addresses, and every
  `parent` pointer of `L`'s addresses, holds the sentinel or an address of `L`. A whole tree has
  it (`Tree.linksClosed`), with `L` its addresses.

`Footprint` composes (`Footprint.trans`), colour writes to the sentinel or `L` have it
(`Footprint.setColour`), and so does a rotation at an address of `L`, given `LinksClosed`
(`Footprint.rotateAt`), which the rotation preserves (`LinksClosed.rotateAt`): every value it
writes is one it read through a closed link. The fix-ups' refinement theorems carry a footprint
(`insertFixupLoop_refines_frame`, `eraseFixupLoop_refines_frame`), built from these.
-/

namespace Oris.RB

namespace Heap

open RBTree (RBNode RBColor)

/-! ## The chain links: no tree write touches them -/

@[simp] theorem setChild_prev (h : Heap) (a : Addr) (s : Side) (v x : Addr) :
    (setChild h a s v x).prev = (h x).prev := by
  by_cases e : x = a <;> cases s <;> simp [setChild, Heap.modify, e]
@[simp] theorem setChild_next (h : Heap) (a : Addr) (s : Side) (v x : Addr) :
    (setChild h a s v x).next = (h x).next := by
  by_cases e : x = a <;> cases s <;> simp [setChild, Heap.modify, e]
@[simp] theorem setParentPtr_prev (h : Heap) (a v x : Addr) :
    (setParentPtr h a v x).prev = (h x).prev := by
  by_cases e : x = a <;> simp [setParentPtr, Heap.modify, e]
@[simp] theorem setParentPtr_next (h : Heap) (a v x : Addr) :
    (setParentPtr h a v x).next = (h x).next := by
  by_cases e : x = a <;> simp [setParentPtr, Heap.modify, e]
@[simp] theorem initParent_prev (h : Heap) (a v x : Addr) :
    (initParent h a v x).prev = (h x).prev := by
  by_cases e : x = a <;> simp [initParent, Heap.modify, e]
@[simp] theorem initParent_next (h : Heap) (a v x : Addr) :
    (initParent h a v x).next = (h x).next := by
  by_cases e : x = a <;> simp [initParent, Heap.modify, e]
@[simp] theorem setParentSide_prev (h : Heap) (a : Addr) (s : Side) (x : Addr) :
    (setParentSide h a s x).prev = (h x).prev := by
  by_cases e : x = a <;> simp [setParentSide, Heap.modify, e]
@[simp] theorem setParentSide_next (h : Heap) (a : Addr) (s : Side) (x : Addr) :
    (setParentSide h a s x).next = (h x).next := by
  by_cases e : x = a <;> simp [setParentSide, Heap.modify, e]
@[simp] theorem setColour_prev (h : Heap) (a : Addr) (b : Bool) (x : Addr) :
    (setColour h a b x).prev = (h x).prev := by
  by_cases e : x = a <;> simp [setColour, Heap.modify, e]
@[simp] theorem setColour_next (h : Heap) (a : Addr) (b : Bool) (x : Addr) :
    (setColour h a b x).next = (h x).next := by
  by_cases e : x = a <;> simp [setColour, Heap.modify, e]

/-- `rotateAt` writes no chain link. -/
theorem rotateAt_prev (h : Heap) (this : Addr) (s : Side) (x : Addr) :
    (rotateAt h this s x).prev = (h x).prev := by
  simp only [rotateAt, setChild_prev, setParentPtr_prev, setParentSide_prev]

/-- `rotateAt` writes no chain link. -/
theorem rotateAt_next (h : Heap) (this : Addr) (s : Side) (x : Addr) :
    (rotateAt h this s x).next = (h x).next := by
  simp only [rotateAt, setChild_next, setParentPtr_next, setParentSide_next]

/-- A colour write changes no child link. -/
theorem childAt_setColour (h : Heap) (a : Addr) (b : Bool) (x : Addr) (s : Side) :
    childAt (setColour h a b) x s = childAt h x s := by
  by_cases e : x = a <;> cases s <;> simp [childAt, setColour, Heap.modify, e]

/-! ## Closed links -/

/-- **Closed links**: every child link of the sentinel and of `L`'s addresses, and every `parent`
pointer of `L`'s addresses, holds the sentinel or an address of `L`. The sentinel's own `parent`
word is scratch (`docs/heap-layer.md`, §1), so nothing is asked of it. -/
structure LinksClosed (head : Addr) (L : List Addr) (h : Heap) : Prop where
  /-- A child link of the sentinel or of `L` stays in `L` or at the sentinel. -/
  child : ∀ a, (a = head ∨ a ∈ L) → ∀ s, childAt h a s = head ∨ childAt h a s ∈ L
  /-- A `parent` pointer of `L` stays in `L` or at the sentinel. -/
  parent : ∀ a ∈ L, parent h a = head ∨ parent h a ∈ L

namespace LinksClosed

variable {head : Addr} {L : List Addr} {h : Heap}

/-- A child write of a value in `L` or the sentinel keeps the links closed. -/
theorem setChild (hc : LinksClosed head L h) {a : Addr} {s : Side} {v : Addr}
    (hv : v = head ∨ v ∈ L) : LinksClosed head L (Heap.setChild h a s v) := by
  refine ⟨fun x hx σ => ?_, fun x hx => ?_⟩
  · by_cases e : x = a
    · subst e
      cases s <;> cases σ <;> simp only [Heap.setChild, Heap.modify, childAt, ite_true] <;>
        first | exact hv | exact hc.child x hx .left | exact hc.child x hx .right
    · have : childAt (Heap.setChild h a s v) x σ = childAt h x σ := by
        cases s <;> cases σ <;> simp [Heap.setChild, Heap.modify, childAt, e]
      rw [this]; exact hc.child x hx σ
  · rw [Heap.parent_setChild]; exact hc.parent x hx

/-- A `parent` write of a value in `L` or the sentinel keeps the links closed. -/
theorem setParentPtr (hc : LinksClosed head L h) {a v : Addr} (hv : v = head ∨ v ∈ L) :
    LinksClosed head L (Heap.setParentPtr h a v) := by
  refine ⟨fun x hx σ => ?_, fun x hx => ?_⟩
  · have : childAt (Heap.setParentPtr h a v) x σ = childAt h x σ := by
      by_cases e : x = a <;> cases σ <;> simp [Heap.setParentPtr, Heap.modify, childAt, e]
    rw [this]; exact hc.child x hx σ
  · by_cases e : x = a
    · subst e; simp only [Heap.parent, Heap.setParentPtr, Heap.modify, ite_true]; exact hv
    · have : Heap.parent (Heap.setParentPtr h a v) x = Heap.parent h x := by
        simp [Heap.parent, Heap.setParentPtr, Heap.modify, e]
      rw [this]; exact hc.parent x hx

/-- A side-bit write keeps the links closed. -/
theorem setParentSide (hc : LinksClosed head L h) {a : Addr} {s : Side} :
    LinksClosed head L (Heap.setParentSide h a s) := by
  refine ⟨fun x hx σ => ?_, fun x hx => ?_⟩
  · have : childAt (Heap.setParentSide h a s) x σ = childAt h x σ := by
      by_cases e : x = a <;> cases σ <;> simp [Heap.setParentSide, Heap.modify, childAt, e]
    rw [this]; exact hc.child x hx σ
  · have : Heap.parent (Heap.setParentSide h a s) x = Heap.parent h x := by
      by_cases e : x = a <;> simp [Heap.parent, Heap.setParentSide, Heap.modify, e]
    rw [this]; exact hc.parent x hx

/-- A colour write keeps the links closed. -/
theorem setColour (hc : LinksClosed head L h) {a : Addr} {b : Bool} :
    LinksClosed head L (Heap.setColour h a b) := by
  refine ⟨fun x hx σ => ?_, fun x hx => ?_⟩
  · rw [childAt_setColour]; exact hc.child x hx σ
  · have : Heap.parent (Heap.setColour h a b) x = Heap.parent h x := setColour_parent h a b x
    rw [this]; exact hc.parent x hx

/-- `make_red` keeps the links closed. -/
theorem makeRed (hc : LinksClosed head L h) {a : Addr} : LinksClosed head L (Heap.makeRed h a) :=
  hc.setColour

/-- `make_black` keeps the links closed. -/
theorem makeBlack (hc : LinksClosed head L h) {a : Addr} :
    LinksClosed head L (Heap.makeBlack h a) :=
  hc.setColour

/-- **A rotation at an address of `L` keeps the links closed**: each of its nine writes stores
an address it read, before any write, through a closed link (`this`'s parent, its side-`o` child
`top`, and `top`'s side-`s` child), or `this` itself. -/
theorem rotateAt (hc : LinksClosed head L h) {a : Addr} (ha : a ∈ L) (s : Side) :
    LinksClosed head L (Heap.rotateAt h a s) := by
  have ht := hc.child a (.inr ha) s.other
  have hm := hc.child _ ht s
  have hp := hc.parent a ha
  exact ((((((((hc.setChild hm).setParentPtr (.inr ha)).setParentSide).setParentPtr hp
    ).setParentSide).setChild ht).setChild (.inr ha)).setParentPtr ht).setParentSide

/-- `substitute_with` at an address of `L`, the child the sentinel or in `L`, keeps the links
closed: it writes the child's `parent` as `this`'s parent, and that parent's link as the child. -/
theorem substituteWith (hc : LinksClosed head L h) {a b : Addr} (ha : a ∈ L)
    (hb : b = head ∨ b ∈ L) : LinksClosed head L (Heap.substituteWith h a b) :=
  ((hc.setParentPtr (hc.parent a ha)).setParentSide).setChild hb

end LinksClosed

/-- Below a subtree's first node, every child link and every `parent` pointer of its addresses
holds the sentinel or one of its addresses, except the first node's `parent`, which holds the
slot's node. -/
theorem Rep.links_mem {h : Heap} {head a p : Addr} {s : Side} {t : RBNode Addr}
    (hr : Rep h head a p s t) {x : Addr} (hx : x ∈ t.toList) :
    (∀ σ, childAt h x σ = head ∨ childAt h x σ ∈ t.toList) ∧
      (parent h x = p ∨ parent h x ∈ t.toList) := by
  induction hr with
  | nil => simp at hx
  | @node a p s c l r _ _ hp _ _ hl hr ihl ihr =>
    have hroot : ∀ {q : Addr} {σ : Side} {u : RBNode Addr}, Rep h head q a σ u →
        q = head ∨ q ∈ u.toList := fun {q} _ _ hu => by
      by_cases e : q = head
      · exact .inl e
      · exact .inr (hu.root_mem e)
    simp only [RBNode.toList_node, List.mem_append, List.mem_cons]
    simp only [RBNode.toList_node, List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · obtain ⟨hc, hpx⟩ := ihl hx
      refine ⟨fun σ => ?_, ?_⟩
      · rcases hc σ with e | e
        · exact .inl e
        · exact .inr (.inl e)
      · rcases hpx with e | e
        · exact .inr (.inr (.inl e))
        · exact .inr (.inl e)
    · refine ⟨fun σ => ?_, .inl hp⟩
      cases σ with
      | left =>
        rcases hroot hl with e | e
        · exact .inl e
        · exact .inr (.inl e)
      | right =>
        rcases hroot hr with e | e
        · exact .inl e
        · exact .inr (.inr (.inr e))
    · obtain ⟨hc, hpx⟩ := ihr hx
      refine ⟨fun σ => ?_, ?_⟩
      · rcases hc σ with e | e
        · exact .inl e
        · exact .inr (.inr (.inr e))
      · rcases hpx with e | e
        · exact .inr (.inr (.inl e))
        · exact .inr (.inr (.inr e))

/-- **A whole tree's links are closed**, over its addresses. -/
theorem Tree.linksClosed {h : Heap} {head : Addr} {t : RBNode Addr} (ht : Tree h head t) :
    LinksClosed head t.toList h := by
  obtain ⟨hr, hright, -⟩ := ht
  refine ⟨fun a ha σ => ?_, fun a ha => ?_⟩
  · rcases ha with rfl | ha
    · cases σ with
      | left =>
        by_cases e : (h a).left = a
        · exact .inl e
        · exact .inr (hr.root_mem e)
      | right => exact .inl hright
    · exact (hr.links_mem ha).1 σ
  · exact (hr.links_mem ha).2

/-- Filling a path with a subtree of fewer addresses gives a tree of fewer addresses. -/
theorem fill_toList_subset {path : RBTree.RBNode.Path Addr} {t t' : RBNode Addr}
    (ht : ∀ x ∈ t.toList, x ∈ t'.toList) {x : Addr} (hx : x ∈ (path.fill t).toList) :
    x ∈ (path.fill t').toList := by
  simp only [RBTree.RBNode.Path.fill_toList, List.mem_append] at hx ⊢
  rcases hx with (hx | hx) | hx
  · exact .inl (.inl hx)
  · exact .inl (.inr (ht x hx))
  · exact .inr hx

/-- A located subtree's first address is the sentinel or an address of the whole tree. -/
theorem Located.mem_fill {h : Heap} {head a p : Addr} {s : Side} {t : RBNode Addr}
    {path : RBTree.RBNode.Path Addr} (hl : Located h head a p s t path) :
    a = head ∨ a ∈ (path.fill t).toList := by
  by_cases e : a = head
  · exact .inl e
  · exact .inr (by simp [hl.1.root_mem e])

/-! ## What the writes store -/

/-- **What the writes store**: from `h` to `H`, every link of every record (the children, the
chain neighbours and the `parent` pointer) is unchanged or holds an address of `V`. The memory
layer needs it (`Oris/Mem/FreeTree.lean`): a record is written back to memory without loss only
if its links are addresses a word can hold. -/
structure Writes (V : Addr → Prop) (h H : Heap) : Prop where
  /-- The left child. -/
  left : ∀ x, (H x).left = (h x).left ∨ V (H x).left
  /-- The right child. -/
  right : ∀ x, (H x).right = (h x).right ∨ V (H x).right
  /-- The left chain neighbour. -/
  prev : ∀ x, (H x).prev = (h x).prev ∨ V (H x).prev
  /-- The right chain neighbour. -/
  next : ∀ x, (H x).next = (h x).next ∨ V (H x).next
  /-- The `parent` pointer. -/
  parent : ∀ x, (H x).parent = (h x).parent ∨ V (H x).parent

namespace Writes

variable {V : Addr → Prop} {h h₁ H : Heap}

/-- Writes compose. -/
theorem trans (w₁ : Writes V h h₁) (w₂ : Writes V h₁ H) : Writes V h H := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rcases w₂.left x with e | e
    · rw [e]; exact w₁.left x
    · exact .inr e
  · rcases w₂.right x with e | e
    · rw [e]; exact w₁.right x
    · exact .inr e
  · rcases w₂.prev x with e | e
    · rw [e]; exact w₁.prev x
    · exact .inr e
  · rcases w₂.next x with e | e
    · rw [e]; exact w₁.next x
    · exact .inr e
  · rcases w₂.parent x with e | e
    · rw [e]; exact w₁.parent x
    · exact .inr e

/-- What is written stays within a larger set of addresses. -/
theorem mono (w : Writes V h H) {V' : Addr → Prop} (hV : ∀ v, V v → V' v) : Writes V' h H :=
  ⟨fun x => (w.left x).imp id (hV _), fun x => (w.right x).imp id (hV _),
    fun x => (w.prev x).imp id (hV _), fun x => (w.next x).imp id (hV _),
    fun x => (w.parent x).imp id (hV _)⟩

/-- `set_child` with an address of `V`. -/
theorem setChild {a v : Addr} (s : Side) (hv : V v) : Writes V h (Heap.setChild h a s v) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩ <;>
    by_cases e : x = a <;> cases s <;> simp [Heap.setChild, Heap.modify, e, hv]

/-- `set_neighbour` with an address of `V`. -/
theorem setNeighbour {a v : Addr} (s : Side) (hv : V v) :
    Writes V h (Heap.setNeighbour h a s v) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩ <;>
    by_cases e : x = a <;> cases s <;> simp [Heap.setNeighbour, Heap.modify, e, hv]

/-- `set_parent_ptr` with an address of `V`. -/
theorem setParentPtr {a v : Addr} (hv : V v) : Writes V h (Heap.setParentPtr h a v) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩ <;>
    by_cases e : x = a <;> simp [Heap.setParentPtr, Heap.modify, e, hv]

/-- `init_parent` with an address of `V`. -/
theorem initParent {a v : Addr} (hv : V v) : Writes V h (Heap.initParent h a v) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩ <;>
    by_cases e : x = a <;> simp [Heap.initParent, Heap.modify, e, hv]

/-- `set_parent_side` writes no link. -/
theorem setParentSide {a : Addr} {s : Side} : Writes V h (Heap.setParentSide h a s) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩ <;>
    by_cases e : x = a <;> simp [Heap.setParentSide, Heap.modify, e]

/-- `set_colour` writes no link. -/
theorem setColour {a : Addr} {b : Bool} : Writes V h (Heap.setColour h a b) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩ <;>
    by_cases e : x = a <;> simp [Heap.setColour, Heap.modify, e]

/-- `rotate` at an address of `L`, its links closed: each pointer it writes is one it read
through a closed link, or `this`. -/
theorem rotateAt {head : Addr} {L : List Addr} (hc : LinksClosed head L h) {a : Addr}
    (ha : a ∈ L) (s : Side) : Writes (fun v => v = head ∨ v ∈ L) h (Heap.rotateAt h a s) := by
  have ht := hc.child a (.inr ha) s.other
  have hm := hc.child _ ht s
  have hp := hc.parent a ha
  exact (setChild _ hm).trans <| (setParentPtr (.inr ha)).trans <| setParentSide.trans <|
    (setParentPtr hp).trans <| setParentSide.trans <| (setChild _ ht).trans <|
    (setChild _ (.inr ha)).trans <| (setParentPtr ht).trans setParentSide

/-- `substitute_with` at an address of `L`, the child the sentinel or in `L`. -/
theorem substituteWith {head : Addr} {L : List Addr} (hc : LinksClosed head L h) {a b : Addr}
    (ha : a ∈ L) (hb : b = head ∨ b ∈ L) :
    Writes (fun v => v = head ∨ v ∈ L) h (Heap.substituteWith h a b) :=
  (setParentPtr (hc.parent a ha)).trans <| setParentSide.trans <| setChild _ hb

/-- `switch_with` between two addresses of `L`. -/
theorem switchWith {head : Addr} {L : List Addr} (hc : LinksClosed head L h) {a n : Addr}
    (ha : a ∈ L) (hn : n ∈ L) :
    Writes (fun v => v = head ∨ v ∈ L) h (Heap.switchWith h a n) := by
  have hl := hc.child n (.inr hn) .left
  have hr := hc.child n (.inr hn) .right
  have hp := ((hc.setChild (a := a) (s := .left) hl).setChild (a := a) (s := .right)
    hr).parent n hn
  exact (setChild _ hl).trans <| (setChild _ hr).trans <| (setParentPtr hp).trans <|
    setParentSide.trans <| (setParentPtr (.inr ha)).trans <| setParentSide.trans <|
    (setParentPtr (.inr ha)).trans <| setParentSide.trans <| (setChild _ (.inr ha)).trans setColour

end Writes

/-! ## Footprints -/

/-- **A footprint**: from `h` to `H`, no record's chain links (`prev`, `next`) change, no
record changes at all outside the sentinel and the addresses of `L`, and every link that changes
holds one of these. -/
structure Footprint (head : Addr) (L : List Addr) (h H : Heap) : Prop where
  /-- No `prev` link changes. -/
  prev : ∀ x, (H x).prev = (h x).prev
  /-- No `next` link changes. -/
  next : ∀ x, (H x).next = (h x).next
  /-- No record changes outside the sentinel and `L`. -/
  off : ∀ x, x ≠ head → x ∉ L → H x = h x
  /-- Every link that changes holds the sentinel or an address of `L`. -/
  writes : Writes (fun v => v = head ∨ v ∈ L) h H

/-- An address off the sentinel and `L` is none of the sentinel and `L`'s addresses. -/
theorem ne_of_off {head x y : Addr} {L : List Addr} (hx : x ≠ head) (hxL : x ∉ L)
    (hy : y = head ∨ y ∈ L) : x ≠ y := by
  rintro rfl
  rcases hy with e | e
  · exact hx e
  · exact hxL e

namespace Footprint

variable {head : Addr} {L : List Addr} {h h₁ H : Heap}

/-- Footprints compose. -/
theorem trans (f₁ : Footprint head L h h₁) (f₂ : Footprint head L h₁ H) :
    Footprint head L h H :=
  ⟨fun x => (f₂.prev x).trans (f₁.prev x), fun x => (f₂.next x).trans (f₁.next x),
    fun x hx hxL => (f₂.off x hx hxL).trans (f₁.off x hx hxL),
    f₁.writes.trans f₂.writes⟩

/-- A footprint inside `L` is inside any list holding `L`'s members. -/
theorem mono (f : Footprint head L h H) {L' : List Addr} (hL : ∀ x ∈ L, x ∈ L') :
    Footprint head L' h H :=
  ⟨f.prev, f.next, fun x hx hxL => f.off x hx fun e => hxL (hL x e),
    f.writes.mono fun v hv => hv.imp id (hL v)⟩

/-- A colour write at the sentinel or at an address of `L`. -/
theorem setColour {a : Addr} (ha : a = head ∨ a ∈ L) (b : Bool) :
    Footprint head L h (Heap.setColour h a b) := by
  refine ⟨setColour_prev h a b, setColour_next h a b, fun x hx hxL => ?_, .setColour⟩
  simp [Heap.setColour, Heap.modify, ne_of_off hx hxL ha]

/-- `make_red` at the sentinel or at an address of `L`. -/
theorem makeRed {a : Addr} (ha : a = head ∨ a ∈ L) : Footprint head L h (Heap.makeRed h a) :=
  setColour ha true

/-- `make_black` at the sentinel or at an address of `L`. -/
theorem makeBlack {a : Addr} (ha : a = head ∨ a ∈ L) :
    Footprint head L h (Heap.makeBlack h a) :=
  setColour ha false

/-- **Three colour writes, then a footprint inside `L`**: `insert_fixup`'s red-uncle iteration
(two `make_black`s and a `make_red`), with the footprint of the loop going on from the
grandparent, whose subtree's addresses `L'` are among `L`'s. -/
theorem setColours_trans {a b c : Addr} {x y z : Bool} {L' : List Addr}
    (hF : Footprint head L' (Heap.setColour (Heap.setColour (Heap.setColour h a x) b y) c z) H)
    (hL : ∀ v ∈ L', v ∈ L) (ha : a = head ∨ a ∈ L) (hb : b = head ∨ b ∈ L)
    (hc : c = head ∨ c ∈ L) : Footprint head L h H :=
  (((setColour ha x).trans (setColour hb y)).trans (setColour hc z)).trans (hF.mono hL)

/-- **A rotation at an address of `L`**, its links closed: the four records it writes (`this`,
`top`, `top`'s side-`s` child and `this`'s parent; `rotateAt_frame`) are the sentinel or in `L`. -/
theorem rotateAt (hc : LinksClosed head L h) {a : Addr} (ha : a ∈ L) (s : Side) :
    Footprint head L h (Heap.rotateAt h a s) := by
  refine ⟨rotateAt_prev h a s, rotateAt_next h a s, fun x hx hxL => ?_, .rotateAt hc ha s⟩
  have ne : ∀ {y : Addr}, (y = head ∨ y ∈ L) → x ≠ y := ne_of_off hx hxL
  have ht := hc.child a (.inr ha) s.other
  exact rotateAt_frame h a s (ne (.inr ha)) (ne ht) (ne (hc.child _ ht s))
    (ne (hc.parent a ha))

/-- **`substitute_with` at an address of `L`**, the child the sentinel or in `L`, its links
closed: it writes only the child's record and `this`'s parent's (`substituteWith_frame`). -/
theorem substituteWith (hc : LinksClosed head L h) {a b : Addr} (ha : a ∈ L)
    (hb : b = head ∨ b ∈ L) : Footprint head L h (Heap.substituteWith h a b) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x hx hxL => ?_, .substituteWith hc ha hb⟩
  · simp only [Heap.substituteWith, setChild_prev, setParentSide_prev, setParentPtr_prev]
  · simp only [Heap.substituteWith, setChild_next, setParentSide_next, setParentPtr_next]
  · have ne : ∀ {y : Addr}, (y = head ∨ y ∈ L) → x ≠ y := ne_of_off hx hxL
    exact substituteWith_frame h a b (ne hb) (ne (hc.parent a ha))

/-- **`switch_with` between two addresses of `L`**, its links closed: it writes only `this`'s
record, `node`'s children's and `node`'s parent's (`switchWith_frame`). -/
theorem switchWith (hc : LinksClosed head L h) {a n : Addr} (ha : a ∈ L) (hn : n ∈ L) :
    Footprint head L h (Heap.switchWith h a n) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x hx hxL => ?_, .switchWith hc ha hn⟩
  · simp only [Heap.switchWith, setChild_prev, setParentSide_prev, setParentPtr_prev,
      setColour_prev]
  · simp only [Heap.switchWith, setChild_next, setParentSide_next, setParentPtr_next,
      setColour_next]
  · have ne : ∀ {y : Addr}, (y = head ∨ y ∈ L) → x ≠ y := ne_of_off hx hxL
    exact switchWith_frame h a n (ne (.inr ha)) (ne (hc.child n (.inr hn) .left))
      (ne (hc.child n (.inr hn) .right)) (ne (hc.parent n hn))

end Footprint

end Heap

end Oris.RB
