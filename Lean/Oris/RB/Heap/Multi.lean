-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.RB.Heap.Spec

/-!
# The multi-tree: one relation, and what the counted operations write

Step 4a of the memory layer (`Lean/docs/memory-layer.md`, §14), at the heap layer. `MultiTree`
gathers what steps 4a to 4c of the heap layer say of a multi-tree: the tree, its order, its
balance, the equal-key groups and their keys. `insert_counted` and `erase_counted` keep it,
whichever branch they take (`MultiTree.insert`, `MultiTree.erase`), on `Heap/Chains.lean`'s and
`Heap/Spec.lean`'s theorems, one per branch.

The order of a walk is `inOrder t g`: each attached node, then the other members of its group. It
lists the stored nodes (`mem_inOrder`), each once (`Groups.inOrder_nodup`), and an erase takes its
node out of it and moves no other.

The same two theorems say what the operations write, which the memory layer's write-back needs:

- *where*: no record changes but the sentinel's, the inserted node's and the stored nodes'
  (attached or members of a group);
- *what*: each pointer changed becomes null, the sentinel, the inserted node or a stored node
  (`Writes`, `StoredOr`).

`insertCounted_writes` and `eraseCounted_writes` prove both, from the `Footprint` of the `Node`
branches and from the exact result heaps of `Chain`, `Link` and `Promote`, whose writes go to the
neighbours in the groups' rings (`Groups.neighbours_mem`).

`MultiTree.congr` moves the relation to a heap and keys that agree on the sentinel and the stored
nodes.
-/

namespace Oris.RB
namespace Heap
open RBTree (RBNode RBColor)
open RBTree.RBNode (Path)

/-- Along chain links, an address but the last has its `next` among the later ones. -/
theorem Linked.next_mem {h : Heap} : ∀ {l : List Addr}, Linked h l → ∀ {x}, x ∈ l.dropLast →
    (h x).next ∈ l.tail
  | [], _, _, hx => by simp at hx
  | [_], _, _, hx => by simp at hx
  | a :: b :: l, hl, x, hx => by
    obtain ⟨e, -, hl⟩ := linked_cons_cons.1 hl
    rw [List.dropLast_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (Linked.next_mem hl hx)

/-- Along chain links, an address but the first has its `prev` among the earlier ones. -/
theorem Linked.prev_mem {h : Heap} : ∀ {l : List Addr}, Linked h l → ∀ {x}, x ∈ l.tail →
    (h x).prev ∈ l.dropLast
  | [], _, _, hx => by simp at hx
  | [_], _, _, hx => by simp at hx
  | a :: b :: l, hl, x, hx => by
    obtain ⟨-, e, hl⟩ := linked_cons_cons.1 hl
    rw [List.dropLast_cons_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (Linked.prev_mem hl hx)

/-- **The chain neighbours of a stored node are in its group**: the attached node's or a
member's. -/
theorem Groups.neighbours_mem {h : Heap} {head : Addr} {t : RBNode Addr} {g : Addr → List Addr}
    (hg : Groups h head t g) {a x : Addr} (ha : a ∈ t.toList) (hx : x ∈ a :: g a) :
    (h x).next ∈ a :: g a ∧ (h x).prev ∈ a :: g a := by
  have hr := hg.ring a ha
  have hd : (a :: g a ++ [a]).dropLast = a :: g a := List.dropLast_concat
  constructor
  · have := hr.next_mem (x := x) (by rw [hd]; exact hx)
    simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at this ⊢
    exact this.symm
  · have := hr.prev_mem (x := x) (by
      simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hx ⊢
      exact hx.symm)
    rwa [hd] at this

/-- An attached node and the members of its group are stored. -/
theorem stored_of_mem {t : RBNode Addr} {g : Addr → List Addr} {a x : Addr} (ha : a ∈ t.toList)
    (hx : x ∈ a :: g a) : Stored t g x := by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact .inl ha
  · exact .inr ⟨a, ha, hx⟩

/-- `unlink_from_chain` writes the two chain neighbours' records only. -/
theorem unlinkFromChain_frame (h : Heap) (this : Addr) {x : Addr} (h₁ : x ≠ (h this).next)
    (h₂ : x ≠ (h this).prev) : unlinkFromChain h this x = h x := by
  simp [unlinkFromChain, setNeighbour, Heap.modify, h₁, h₂]

/-- `link_into_chain` writes three records only: the group's attached node, the new member and the
last member before it. -/
theorem linkIntoChain_frame (h : Heap) (this node : Addr) {x : Addr} (h₁ : x ≠ this)
    (h₂ : x ≠ node) (h₃ : x ≠ (h node).prev) : linkIntoChain h this node x = h x := by
  simp [linkIntoChain, setNeighbour, setChild, setParentPtr, setParentSide, makeRed, setColour,
    Heap.modify, h₁, h₂, h₃]

/-- `unlink_from_chain` writes the two chain neighbours' addresses. -/
theorem Writes.unlinkFromChain {V : Addr → Prop} {h : Heap} {this : Addr}
    (hn : V (h this).next) (hp : V (h this).prev) : Writes V h (Heap.unlinkFromChain h this) :=
  (Writes.setNeighbour (a := (h this).next) .left hp).trans (Writes.setNeighbour .right hn)

/-- `link_into_chain` writes null and the addresses of the three records it links. -/
theorem Writes.linkIntoChain {V : Addr → Prop} {h : Heap} {this node : Addr} (h0 : V null)
    (ht : V this) (hn : V node) (hp : V (h node).prev) :
    Writes V h (Heap.linkIntoChain h this node) :=
  (Writes.setNeighbour _ hp).trans <| (Writes.setNeighbour _ hn).trans <|
    (Writes.setNeighbour _ ht).trans <| (Writes.setNeighbour _ ht).trans <|
    (Writes.setChild _ h0).trans <| (Writes.setChild _ h0).trans <|
    (Writes.setParentPtr h0).trans <| Writes.setParentSide.trans Writes.setColour

/-- `attach_to` writes the node's own address, its parent's and that of the child it replaces. -/
theorem Writes.attachTo {V : Addr → Prop} {h : Heap} {this parent : Addr} {s : Side}
    (ht : V this) (hp : V parent) (hc : V (childAt h parent s)) :
    Writes V h (Heap.attachTo h this parent s) := by
  have e : childAt (Heap.setNeighbour (Heap.setNeighbour h this .left this) this .right this)
      parent s = childAt h parent s := by
    by_cases e : parent = this <;> cases s <;>
      simp [childAt, Heap.setNeighbour, Heap.modify, e]
  rw [← e] at hc
  exact (Writes.setNeighbour _ ht).trans <| (Writes.setNeighbour _ ht).trans <|
    (Writes.setChild _ hc).trans <| (Writes.setChild _ hc).trans <|
    (Writes.setParentPtr hp).trans <| Writes.setParentSide.trans <|
    (Writes.setChild _ ht).trans Writes.setColour

/-- The addresses the operations may write: null, the sentinel and the stored nodes. -/
def StoredOr (head : Addr) (t : RBNode Addr) (g : Addr → List Addr) (v : Addr) : Prop :=
  v = null ∨ v = head ∨ Stored t g v

/-- **What `insert_counted` writes**: on a multi-tree with a black root, whichever branch it takes,
it changes no record but the sentinel's, the node's and the stored nodes', and every pointer it
changes becomes null or one of their addresses. -/
theorem insertCounted_writes {α : Type _} {cmp : α → α → Ordering} {key : Addr → α}
    {fuel : Nat} {h : Heap} {head node : Addr} {T : RBNode Addr} {g : Addr → List Addr}
    (hT : Tree h head T) (hg : Groups h head T g) (hn : node ≠ head) (hn0 : node ≠ null)
    (hfresh : ¬ Stored T g node) (hroot : red? T = false) (hf : T.depth + 1 ≤ fuel)
    {H : Heap} {kind : InsertKind} {rot : Nat}
    (hH : insertCounted cmp key fuel h head node = some (H, kind, rot)) :
    (∀ x, x ≠ head → x ≠ node → ¬ Stored T g x → H x = h x) ∧
    Writes (fun v => v = node ∨ StoredOr head T g v) h H := by
  obtain ⟨H', hH', -, hbr⟩ := insertCounted_refines_frame (cmp := cmp) (key := key)
    (fuel := fuel) hT hn hn0 (fun e => hfresh (.inl e)) hroot hf
  obtain rfl : H = H' := congrArg Prod.fst (Option.some.inj (hH.symm.trans hH'))
  rcases hbr with ⟨-, -, a, haT, -, rfl⟩ | ⟨-, hmem, last, s, hlast, hF⟩
  · have hp := stored_of_mem haT (hg.neighbours_mem haT List.mem_cons_self).2
    refine ⟨fun x _ hxn hxS => linkIntoChain_frame h node a hxn (fun e => hxS (e ▸ .inl haT))
      (fun e => hxS (e ▸ hp)), ?_⟩
    exact .linkIntoChain (.inr (.inl rfl)) (.inl rfl) (.inr (.inr (.inr (.inl haT))))
      (.inr (.inr (.inr hp)))
  · have hV : ∀ v, (v = head ∨ v ∈ T.toList) → v = node ∨ StoredOr head T g v := fun v hv =>
      hv.elim (fun e => .inr (.inr (.inl e))) fun e => .inr (.inr (.inr (.inl e)))
    refine ⟨fun x hxh hxn hxS => ?_, ?_⟩
    · have hxT : x ∉ T.toList := fun e => hxS (.inl e)
      rw [hF.off x hxh fun e => ((hmem x).1 e).elim hxn hxT]
      exact attachTo_frame h node last s hxn (ne_of_off hxh hxT hlast)
    · refine (Writes.attachTo (.inl rfl) (hV _ hlast)
        (hV _ (hT.linksClosed.child last hlast s))).trans (hF.writes.mono fun v hv => ?_)
      rcases hv with e | e
      · exact hV v (.inl e)
      · exact ((hmem v).1 e).imp id fun e => .inr (.inr (.inl e))

/-- `switch_with` writes the promoted member's address, the node's two children and its parent. -/
theorem switchWith_writes {V : Addr → Prop} {h : Heap} {a n : Addr} (ha : V a)
    (hl : V (childAt h n .left)) (hr : V (childAt h n .right)) (hp : V (parent h n)) :
    Writes V h (Heap.switchWith h a n) := by
  rw [← parent_setChild h a .left (childAt h n .left) n,
    ← parent_setChild _ a .right (childAt h n .right) n] at hp
  exact (Writes.setChild _ hl).trans <| (Writes.setChild _ hr).trans <|
    (Writes.setParentPtr hp).trans <| Writes.setParentSide.trans <|
    (Writes.setParentPtr ha).trans <| Writes.setParentSide.trans <|
    (Writes.setParentPtr ha).trans <| Writes.setParentSide.trans <|
    (Writes.setChild _ ha).trans Writes.setColour

/-- **What `erase_counted` writes**: on a valid multi-tree, erasing a stored node, whichever branch
it takes, changes no record but the sentinel's and the stored nodes', and every pointer it
changes becomes null or one of their addresses. -/
theorem eraseCounted_writes {fuel : Nat} {h : Heap} {head node : Addr} {T : RBNode Addr}
    {g : Addr → List Addr} {n : Nat} (hT : Tree h head T) (hg : Groups h head T g)
    (hhead : head ≠ null) (hb : T.Balanced .black n) (hS : Stored T g node)
    (hf : T.depth ≤ fuel) {H : Heap} {kind : EraseKind} {rot : Nat}
    (hH : eraseCounted fuel h head node = some (H, kind, rot)) :
    (∀ x, x ≠ head → ¬ Stored T g x → H x = h x) ∧ Writes (StoredOr head T g) h H := by
  have hV : ∀ v, (v = head ∨ v ∈ T.toList) → StoredOr head T g v := fun v hv =>
    hv.elim (fun e => .inr (.inl e)) fun e => .inr (.inr (.inl e))
  rcases hS with hnT | ⟨a, ha, hm⟩
  · rcases e : g node with _ | ⟨m, ms⟩
    · obtain ⟨P, S, c, l, r, path, rfl, hl⟩ := hT.located_of_mem hnT
      obtain ⟨H', hH', -, hF⟩ := eraseCounted_refines_frame (fuel := fuel) hl
        (hg.not_chained hnT e) (eraseAtClean_of_balanced hb) (red?_of_balanced hb) hf
      obtain rfl : H = H' := congrArg Prod.fst (Option.some.inj (hH.symm.trans hH'))
      exact ⟨fun x hx hxS => hF.off x hx fun e => hxS (.inl e), hF.writes.mono hV⟩
    · obtain ⟨P, S, c, l, r, path, rfl, hl⟩ := hT.located_of_mem hnT
      have hH' := (eraseCounted_promote (fuel := fuel) hl hg e hhead).1
      obtain rfl := congrArg Prod.fst (Option.some.inj (hH.symm.trans hH'))
      have hC := hT.linksClosed
      have hmS := stored_of_mem (g := g) hnT (x := m) (by rw [e]; simp)
      obtain ⟨hnx, hpv⟩ := hg.neighbours_mem hnT List.mem_cons_self
      have hnx := stored_of_mem hnT hnx
      have hpv := stored_of_mem hnT hpv
      refine ⟨fun x hx hxS => ?_, ?_⟩
      · have hxT := fun e => hxS (.inl e)
        have ne := fun {y} => ne_of_off (y := y) hx hxT
        show Heap.unlinkFromChain (Heap.switchWith h m node) node x = h x
        rw [unlinkFromChain_frame _ _ (by rw [switchWith_next]; exact fun e => hxS (e ▸ hnx))
          (by rw [switchWith_prev]; exact fun e => hxS (e ▸ hpv))]
        exact switchWith_frame h m node (fun e => hxS (e ▸ hmS))
          (ne (hC.child node (.inr hnT) .left)) (ne (hC.child node (.inr hnT) .right))
          (ne (hC.parent node hnT))
      · refine (switchWith_writes (.inr (.inr hmS)) (hV _ (hC.child node (.inr hnT) .left))
          (hV _ (hC.child node (.inr hnT) .right)) (hV _ (hC.parent node hnT))).trans ?_
        exact .unlinkFromChain (by rw [switchWith_next]; exact .inr (.inr hnx))
          (by rw [switchWith_prev]; exact .inr (.inr hpv))
  · have hH' := (eraseCounted_link (fuel := fuel) hT hg ha hm).1
    obtain rfl := congrArg Prod.fst (Option.some.inj (hH.symm.trans hH'))
    obtain ⟨hnx, hpv⟩ := hg.neighbours_mem ha (List.mem_cons_of_mem _ hm)
    have hnx := stored_of_mem ha hnx
    have hpv := stored_of_mem ha hpv
    exact ⟨fun x _ hxS => unlinkFromChain_frame h node (fun e => hxS (e ▸ hnx))
      (fun e => hxS (e ▸ hpv)), .unlinkFromChain (.inr (.inr hnx)) (.inr (.inr hpv))⟩


/-- **A valid multi-tree**: the heap represents the tree `t` at the sentinel, ordered by the keys
and balanced with a black root, and the groups `g` of equal keys. -/
structure MultiTree {α : Type _} (cmp : α → α → Ordering) (key : Addr → α) (h : Heap)
    (head : Addr) (t : RBNode Addr) (g : Addr → List Addr) : Prop where
  /-- The heap represents the tree. -/
  tree : Tree h head t
  /-- The tree is ordered by its nodes' keys. -/
  ordered : t.Ordered (fun a b => cmp (key a) (key b))
  /-- The tree is a valid red-black tree with a black root. -/
  balanced : ∃ n, t.Balanced .black n
  /-- Each attached node heads the ring of its group. -/
  groups : Groups h head t g
  /-- The members of a group have their attached node's key, up to `cmp`. -/
  keyed : Keyed cmp key t g

/-- Comparing by a key is transitive when comparing the keys is. -/
theorem transCmp_comap {α β : Type _} {cmp : α → α → Ordering} [Std.TransCmp cmp] (key : β → α) :
    Std.TransCmp (fun a b : β => cmp (key a) (key b)) where
  eq_swap := Std.OrientedCmp.eq_swap (cmp := cmp)
  isLE_trans := Std.TransCmp.isLE_trans (cmp := cmp)

/-! ## The order of a walk -/

/-- **The order a walk follows**: each attached node, in the tree's order, then the other members
of its group, in `next` order. -/
def inOrder (t : RBNode Addr) (g : Addr → List Addr) : List Addr :=
  t.toList.flatMap fun a => a :: g a

/-- A walk visits exactly the stored addresses. -/
theorem mem_inOrder {t : RBNode Addr} {g : Addr → List Addr} {x : Addr} :
    x ∈ inOrder t g ↔ Stored t g x := by
  simp only [inOrder, List.mem_flatMap, List.mem_cons, Stored]
  constructor
  · rintro ⟨a, ha, rfl | hx⟩
    · exact .inl ha
    · exact .inr ⟨a, ha, hx⟩
  · rintro (hx | ⟨a, ha, hx⟩)
    · exact ⟨x, hx, .inl rfl⟩
    · exact ⟨a, ha, .inr hx⟩

/-- **A walk visits no address twice.** -/
theorem Groups.inOrder_nodup {h : Heap} {head : Addr} {t : RBNode Addr} {g : Addr → List Addr}
    (hg : Groups h head t g) (hnd : t.toList.Nodup) : (inOrder t g).Nodup := by
  refine List.pairwise_flatMap.2 ⟨fun a ha => hg.nodup_cons ha, ?_⟩
  exact hnd.imp_of_mem fun {a b} ha hb hab x hx y hy e => hg.not_mem_ring ha hb hab hx (e ▸ hy)

/-- Erasing from the middle of a list leaves what is around it. -/
private theorem erase_middle {X Y Z Z' : List Addr} {x : Addr} (hnd : (X ++ Z ++ Y).Nodup)
    (hx : x ∈ Z) (hZ : Z.erase x = Z') : (X ++ Z ++ Y).erase x = X ++ Z' ++ Y := by
  have hX : x ∉ X := fun h => (List.nodup_append.1 (List.nodup_append.1 hnd).1).2.2 x h x hx rfl
  rw [List.append_assoc, List.erase_append_right _ hX, List.erase_append_left _ hx, hZ,
    List.append_assoc]

/-- A walk around an attached node: what comes before it, its group, what comes after. -/
private theorem inOrder_around {t : RBNode Addr} {g : Addr → List Addr} {A B : List Addr}
    {a : Addr} (e : t.toList = A ++ a :: B) : inOrder t g =
      (A.flatMap fun a => a :: g a) ++ (a :: g a) ++ B.flatMap fun a => a :: g a := by
  simp only [inOrder, e, List.flatMap_append, List.flatMap_cons, List.append_assoc]

/-- Changing the group of an address that is not in the list does not change its walk. -/
private theorem flatMap_withGroup {g : Addr → List Addr} {a : Addr} {ms : List Addr} :
    ∀ {l : List Addr}, a ∉ l →
      (l.flatMap fun b => b :: withGroup g a ms b) = l.flatMap fun b => b :: g b
  | [], _ => rfl
  | b :: l, h => by
    rw [List.mem_cons, not_or] at h
    rw [List.flatMap_cons, List.flatMap_cons, withGroup_of_ne (Ne.symm h.1), flatMap_withGroup h.2]

section MultiTree

variable {α : Type _} {cmp : α → α → Ordering} {key key' : Addr → α} {h H : Heap}
  {head node : Addr} {t : RBNode Addr} {g : Addr → List Addr}

/-- A stored node is a real address, and not the sentinel. -/
theorem MultiTree.stored_ne (hM : MultiTree cmp key h head t g) {x : Addr} (hx : Stored t g x) :
    x ≠ head ∧ x ≠ null := by
  rcases hx with hx | ⟨a, ha, hx⟩
  · exact hM.tree.1.mem_ne hx
  · exact hM.groups.real a ha x hx

/-- **The multi-tree depends on its own records and keys only**: a heap that agrees on the
sentinel's record and the stored nodes', with keys that agree on the stored nodes, has the same
multi-tree. -/
theorem MultiTree.congr [Std.TransCmp cmp] (hM : MultiTree cmp key h head t g)
    (hh : H head = h head) (hH : ∀ x, Stored t g x → H x = h x)
    (hk : ∀ x, Stored t g x → key' x = key x) : MultiTree cmp key' H head t g := by
  have hT : ∀ x ∈ t.toList, H x = h x := fun x hx => hH x (.inl hx)
  refine ⟨hM.tree.frame_links (fun x hx => by simp [hT x hx]) (by rw [hh]) (by rw [hh])
    (by rw [hh]), ?_, hM.balanced, ?_, ?_⟩
  · have := transCmp_comap (cmp := cmp) key
    have := transCmp_comap (cmp := cmp) key'
    have ho := RBTree.RBNode.ordered_iff.1 hM.ordered
    refine RBTree.RBNode.ordered_iff.2 (ho.imp_of_mem fun {a b} ha hb hab => ?_)
    rw [RBTree.RBNode.cmpLT_iff] at hab ⊢
    rw [hk a (.inl ha), hk b (.inl hb)]; exact hab
  · have hG := hM.groups
    refine ⟨fun a ha => (hG.ring a ha).of_ring (fun x hx => ?_) (fun x hx => ?_),
      fun a ha m hm => ?_, hG.real, hG.nodup, hG.outside, hG.apart⟩
    · rw [hH x (stored_of_mem ha hx)]
    · rw [hH x (stored_of_mem ha hx)]
    · rw [parent, hH m (.inr ⟨a, ha, hm⟩)]; exact hG.detached a ha m hm
  · intro a ha m hm
    rw [hk a (.inl ha), hk m (.inr ⟨a, ha, hm⟩)]; exact hM.keyed a ha m hm

/-- The empty tree is a multi-tree. -/
theorem MultiTree.nil (hT : Tree h head .nil) : MultiTree cmp key h head .nil g :=
  ⟨hT, trivial, ⟨_, .nil⟩, ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩,
    fun a ha => by simp at ha⟩

/-- **`insert_counted` keeps the multi-tree**: inserting a real address that is not stored, with
fuel at least the tree's depth plus one, succeeds and stores it, with at most two rotations, none
in the `Chain` branch; what it writes is as `insertCounted_writes` says. -/
theorem MultiTree.insert {fuel : Nat} (hM : MultiTree cmp key h head t g) (hn : node ≠ head)
    (hn0 : node ≠ null) (hfresh : ¬ Stored t g node) (hf : t.depth + 1 ≤ fuel) :
    ∃ H kind rot t' g', insertCounted cmp key fuel h head node = some (H, kind, rot) ∧
      MultiTree cmp key H head t' g' ∧ (∀ x, Stored t' g' x ↔ x = node ∨ Stored t g x) ∧
      rot ≤ 2 ∧ (kind = .chain → rot = 0) ∧
      (∀ x, x ≠ head → x ≠ node → ¬ Stored t g x → H x = h x) ∧
      Writes (fun v => v = node ∨ StoredOr head t g v) h H := by
  obtain ⟨n, hb⟩ := hM.balanced
  have hroot := red?_of_balanced hb
  obtain ⟨H, g', hH, hT', hG', hS', hbr⟩ := insertCounted_groups (cmp := cmp) (key := key)
    hM.tree hM.groups hn hn0 hfresh hroot hf
  obtain ⟨-, -, -, hc, hN⟩ := insertCounted_spec (cmp := cmp) (key := key) hM.tree hM.ordered hb
    hn hn0 (fun e => hfresh (.inl e)) hf
  obtain ⟨hoff, hW⟩ := insertCounted_writes hM.tree hM.groups hn hn0 hfresh hroot hf hH
  refine ⟨H, _, _, _, g', hH, ?_, hS', ?_, fun e => (hc e).2.1, hoff, hW⟩
  · rcases hbr with ⟨e, ht, a, ha, heq, rfl⟩ | ⟨e, hmem, rfl⟩
    · rw [ht] at hT' hG' ⊢
      exact ⟨hT', hM.ordered, ⟨n, hb⟩, hG',
        (hM.keyed.insert (node := node) (t' := t) (fun b hb => .inr hb)).1 a ha heq⟩
    · obtain ⟨-, ho, hb', -⟩ := hN e
      exact ⟨hT', ho, hb', hG', (hM.keyed.insert fun b hb => (hmem b).1 hb).2⟩
  · rcases hbr with ⟨e, -⟩ | ⟨e, -⟩
    · rw [(hc e).2.1]; exact Nat.zero_le _
    · exact (hN e).2.2.2

/-- **`erase_counted` keeps the multi-tree**: erasing a stored node, attached or member of a group,
with the sentinel at a real address and fuel at least the tree's depth, succeeds and removes that
node alone, leaving the others in the same order, with at most three rotations, none in the `Link`
and `Promote` branches; what it writes is as `eraseCounted_writes` says. -/
theorem MultiTree.erase [Std.TransCmp cmp] {fuel : Nat} (hM : MultiTree cmp key h head t g)
    (hhead : head ≠ null) (hS : Stored t g node) (hf : t.depth ≤ fuel) :
    ∃ H kind rot t' g', eraseCounted fuel h head node = some (H, kind, rot) ∧
      MultiTree cmp key H head t' g' ∧ (∀ x, Stored t' g' x ↔ x ≠ node ∧ Stored t g x) ∧
      inOrder t' g' = (inOrder t g).erase node ∧ rot ≤ 3 ∧ (kind ≠ .node → rot = 0) ∧
      (∀ x, x ≠ head → ¬ Stored t g x → H x = h x) ∧ Writes (StoredOr head t g) h H := by
  obtain ⟨n, hb⟩ := hM.balanced
  have hnd := hM.groups.inOrder_nodup hM.tree.1.nodup
  have hw := fun {H kind rot} => eraseCounted_writes (fuel := fuel) (H := H) (kind := kind)
    (rot := rot) hM.tree hM.groups hhead hb hS hf
  rcases hS with hnT | ⟨a, ha, hm⟩
  · obtain ⟨P, S, c, l, r, path, rfl, hl⟩ := hM.tree.located_of_mem hnT
    rcases e : g node with _ | ⟨m, ms⟩
    · have hl₀ : (path.fill (.node c l node r)).toList =
          (path.listL ++ l.toList) ++ node :: (r.toList ++ path.listR) := by
        rw [Path.fill_toList]; simp
      obtain ⟨H, hH, hT', hG', hS'⟩ := eraseCounted_node (fuel := fuel) hl hM.groups e
        (eraseAtClean_of_balanced hb) (red?_of_balanced hb) hf
      obtain ⟨-, -, -, hlist, ho, hb', hr⟩ := eraseCounted_spec (fuel := fuel) hl
        (hM.groups.not_chained hnT e) hM.ordered hb hf
      refine ⟨H, _, _, _, g, hH, ⟨hT', ho, hb', hG', hM.keyed.subtree fun b hb => ?_⟩, hS', ?_, hr,
        fun e => absurd rfl e, hw hH⟩
      · rw [hlist] at hb
        rw [Path.fill_toList]
        simp only [RBTree.RBNode.Path.withList, List.mem_append, RBTree.RBNode.toList_node,
          List.mem_cons] at hb ⊢
        rcases hb with (h | h | h) | h <;> simp [h]
      · rw [inOrder_around hl₀] at hnd ⊢
        rw [erase_middle hnd List.mem_cons_self (by rw [e, List.erase_cons_head])]
        simp [inOrder, hlist, RBTree.RBNode.Path.withList]
    · have hl₀ : ∀ x, (path.fill (.node c l x r)).toList =
          (path.listL ++ l.toList) ++ x :: (r.toList ++ path.listR) := fun x => by
        rw [Path.fill_toList]; simp
      obtain ⟨hH, hT', hG', hS'⟩ := eraseCounted_promote (fuel := fuel) hl hM.groups e hhead
      obtain ⟨-, -, -, hlist, ho, hb'⟩ := eraseCounted_promote_spec (fuel := fuel) hl hM.groups
        hM.keyed e hhead hM.ordered hb
      refine ⟨_, _, _, _, _, hH, ⟨hT', ho, ⟨n, hb'⟩, hG', (hM.keyed.promote hnT e ?_).2⟩, hS',
        ?_, Nat.zero_le _, fun _ => rfl, hw hH⟩
      · intro b hb
        rw [hlist] at hb
        rw [Path.fill_toList]
        simp only [RBTree.RBNode.Path.withList, List.mem_append, RBTree.RBNode.toList_node,
          List.mem_cons] at hb ⊢
        rcases hb with (h | h | h | h) | h <;> simp [h]
      · have hm := hM.groups.outside node hnT m (by rw [e]; exact List.mem_cons_self)
        rw [hl₀, List.mem_append, List.mem_cons, not_or, not_or] at hm
        rw [inOrder_around (hl₀ node)] at hnd ⊢
        rw [erase_middle hnd List.mem_cons_self (List.erase_cons_head ..),
          inOrder_around (hl₀ m), flatMap_withGroup hm.1, flatMap_withGroup hm.2.2,
          withGroup_self, e]
  · obtain ⟨hH, hT', hG', hS'⟩ := eraseCounted_link (fuel := fuel) hM.tree hM.groups ha hm
    refine ⟨_, _, _, _, _, hH, ⟨hT', hM.ordered, ⟨n, hb⟩, hG', hM.keyed.link a node⟩, hS',
      ?_, Nat.zero_le _, fun _ => rfl, hw hH⟩
    obtain ⟨A, B, hAB⟩ := List.append_of_mem ha
    have hT := hM.tree.1.nodup
    rw [hAB] at hT
    have hA : a ∉ A := fun h => (List.nodup_append.1 hT).2.2 a h a List.mem_cons_self rfl
    have hB : a ∉ B := (List.nodup_cons.1 (List.nodup_append.1 hT).2.1).1
    have hne : a ≠ node := fun e => hM.groups.outside a ha node hm (e ▸ ha)
    rw [inOrder_around hAB] at hnd
    rw [inOrder_around (g := g) hAB]
    rw [erase_middle hnd (List.mem_cons_of_mem _ hm) (List.erase_cons_tail (by simpa using hne)),
      inOrder_around hAB, flatMap_withGroup hA, flatMap_withGroup hB, withGroup_self]

end MultiTree

end Heap
end Oris.RB
