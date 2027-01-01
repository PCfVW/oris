-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.RB.Heap.Multi

/-!
# The searches' pointer proofs

Step 5 of the memory layer (`Lean/docs/memory-layer.md`, §16), at the heap layer: what
`rbtree.rs`'s `lower_bound`, `upper_bound`, `succ` and `next` return on a multi-tree, for any key
and comparison, with the fuel that suffices.

- **The order of a walk**, `inOrder t g`: each attached node, then the other members of its group.
  It lists the stored nodes (`mem_inOrder`), each once (`Groups.inOrder_nodup`), by increasing key
  (`inOrder_sorted`). `FirstIn p l r`: `r` is the first address of `l` that satisfies `p`.
- **The bounds** (`lowerBound_spec`, `upperBound_spec`): the first node of the walk whose key is not
  below `k`, or is above `k`. Fuel: the tree's depth plus one.
-/

namespace Oris.RB
namespace Heap
open RBTree (RBNode RBColor)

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

/-- A list without duplicates splits around an element in one way only. -/
private theorem split_unique {l : List Addr} {x : Addr} (hnd : l.Nodup) :
    ∀ {A B A' B' : List Addr}, l = A ++ x :: B → l = A' ++ x :: B' → A = A' ∧ B = B' := by
  induction l with
  | nil => intro A B A' B' e _; simp at e
  | cons y l ih =>
    intro A B A' B' e e'
    obtain ⟨hy, hnd⟩ := List.nodup_cons.1 hnd
    cases A with
    | nil =>
      obtain ⟨rfl, hl⟩ := List.cons.inj e
      cases A' with
      | nil => exact ⟨rfl, hl.symm.trans (List.cons.inj e').2⟩
      | cons z A' => exact absurd (by rw [(List.cons.inj e').2]; simp) hy
    | cons z A =>
      obtain ⟨hz, e⟩ := List.cons.inj e
      cases A' with
      | nil =>
        obtain ⟨rfl, -⟩ := List.cons.inj e'
        exact absurd (by rw [e]; simp) hy
      | cons w A' =>
        obtain ⟨hw, e'⟩ := List.cons.inj e'
        obtain ⟨h1, h2⟩ := ih hnd e e'
        exact ⟨by rw [← hz, ← hw, h1], h2⟩

/-- **The first address of `l` that satisfies `p`**, or `none` if none does: what a search
returns. The model's searches return the sentinel for `none`. -/
inductive FirstIn (p : Addr → Prop) (l : List Addr) : Option Addr → Prop
  | found {A B : List Addr} {a : Addr} : l = A ++ a :: B → p a → (∀ x ∈ A, ¬ p x) →
      FirstIn p l (some a)
  | none : (∀ x ∈ l, ¬ p x) → FirstIn p l none

/-- Tests that agree on `l` find the same first address. -/
theorem FirstIn.congr {p q : Addr → Prop} {l : List Addr} {r : Option Addr} (h : FirstIn p l r)
    (hpq : ∀ x ∈ l, p x ↔ q x) : FirstIn q l r := by
  cases h with
  | found e ha hA =>
    subst e
    exact .found rfl ((hpq _ (by simp)).1 ha) fun x hx hq => hA x hx ((hpq x (by simp [hx])).2 hq)
  | none hn => exact .none fun x hx hq => hn x hx ((hpq x hx).2 hq)

/-- A search's first address splits the list: nothing before it satisfies the test, and it starts
what is left (nothing, when none satisfies it). -/
theorem FirstIn.split {p : Addr → Prop} {l : List Addr} {r : Option Addr}
    (h : FirstIn p l r) : ∃ A rest, l = A ++ rest ∧ r = rest.head? ∧ ∀ x ∈ A, ¬ p x := by
  cases h with
  | @found A B a e _ hA => exact ⟨A, a :: B, e, rfl, hA⟩
  | none hn => exact ⟨l, [], by simp, rfl, hn⟩

/-! ## `lower_bound` and `upper_bound` -/

section Bounds

variable {α : Type _} {cmp : α → α → Ordering} {key : Addr → α} {h : Heap} {head : Addr}
  {t : RBNode Addr} {g : Addr → List Addr}

/-- Every node of a group, the attached one included, has the attached node's key. -/
theorem Keyed.ring [Std.ReflCmp cmp] (hk : Keyed cmp key t g) {a x : Addr} (ha : a ∈ t.toList)
    (hx : x ∈ a :: g a) : cmp (key x) (key a) = .eq := by
  rcases List.mem_cons.1 hx with rfl | hx
  · exact Std.ReflCmp.compare_self
  · exact hk a ha x hx

/-- What a `find?` on the attached nodes says of the whole walk, for a test that does not tell a
member from its attached node. -/
private theorem firstIn_of_find {p : Addr → Bool}
    (hm : ∀ a ∈ t.toList, ∀ x ∈ a :: g a, p x = p a) :
    FirstIn (fun x => p x = true) (inOrder t g) (t.toList.find? p) := by
  cases hf : t.toList.find? p with
  | none =>
    refine .none fun x hx => ?_
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
    rw [hm a ha x hx]; exact List.find?_eq_none.1 hf a ha
  | some a =>
    obtain ⟨ha, A, B, e, hA⟩ := List.find?_eq_some_iff_append.1 hf
    refine .found (A := A.flatMap fun a => a :: g a) (B := g a ++ B.flatMap fun a => a :: g a)
      (by simp only [inOrder, e, List.flatMap_append, List.flatMap_cons, List.cons_append])
      ha fun x hx => ?_
    obtain ⟨b, hb, hx⟩ := List.mem_flatMap.1 hx
    rw [hm b (by rw [e]; exact List.mem_append_left _ hb) x hx]
    have := hA b hb
    simpa using this

/-- `lower_bound`'s descent finds the first node not ordered before `k`. -/
private theorem lowerBoundLoop_eq [Std.TransCmp cmp] {k : α} :
    ∀ {t : RBNode Addr} {fuel : Nat} {best cur p : Addr} {s : Side}, Rep h head cur p s t →
      t.Ordered (fun a b => cmp (key a) (key b)) → t.depth + 1 ≤ fuel →
      lowerBoundLoop cmp key h head k fuel best cur =
        some ((t.toList.find? fun x => cmp (key x) k != .lt).getD best) := by
  have := transCmp_comap (cmp := cmp) key
  intro t
  induction t with
  | nil =>
    intro fuel best cur p s hr _ hf
    obtain rfl := hr.nil_inv
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp [lowerBoundLoop]
  | node c l v r ihl ihr =>
    intro fuel best cur p s hr ho hf
    have hv := hr.node_inv
    obtain rfl := hv.eq
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [RBNode.depth] at hf
    obtain ⟨hl, -, hol, hor⟩ := ho
    simp only [lowerBoundLoop, bne_iff_ne, ne_eq, hv.ne_head, not_false_eq_true, ite_true, childAt,
      RBNode.toList_node, List.find?_append, List.find?_cons]
    by_cases hc : cmp (key cur) k = .lt
    · have hln : l.toList.find? (fun x => cmp (key x) k != .lt) = none := by
        refine List.find?_eq_none.2 fun x hx => ?_
        have hx := RBNode.cmpLT_iff.1 (RBNode.All_def.1 hl x (RBNode.mem_toList.1 hx))
        simp [Std.TransCmp.lt_trans hx hc]
      rw [ihr hv.right hor (by omega), hln]
      simp [hc]
    · have hb : (cmp (key cur) k != .lt) = true := bne_iff_ne.2 hc
      rw [ihl hv.left hol (by omega)]
      cases l.toList.find? (fun x => cmp (key x) k != .lt) <;> simp [hb, hc]

/-- `upper_bound`'s descent finds the first node ordered after `k`. -/
private theorem upperBoundLoop_eq [Std.TransCmp cmp] {k : α} :
    ∀ {t : RBNode Addr} {fuel : Nat} {best cur p : Addr} {s : Side}, Rep h head cur p s t →
      t.Ordered (fun a b => cmp (key a) (key b)) → t.depth + 1 ≤ fuel →
      upperBoundLoop cmp key h head k fuel best cur =
        some ((t.toList.find? fun x => cmp (key x) k == .gt).getD best) := by
  have := transCmp_comap (cmp := cmp) key
  intro t
  induction t with
  | nil =>
    intro fuel best cur p s hr _ hf
    obtain rfl := hr.nil_inv
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp [upperBoundLoop]
  | node c l v r ihl ihr =>
    intro fuel best cur p s hr ho hf
    have hv := hr.node_inv
    obtain rfl := hv.eq
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [RBNode.depth] at hf
    obtain ⟨hl, -, hol, hor⟩ := ho
    simp only [upperBoundLoop, bne_iff_ne, ne_eq, hv.ne_head, not_false_eq_true, ite_true, childAt,
      RBNode.toList_node, List.find?_append, List.find?_cons]
    by_cases hc : cmp (key cur) k = .gt
    · rw [ihl hv.left hol (by omega)]
      cases l.toList.find? (fun x => cmp (key x) k == .gt) <;> simp [hc]
    · have hln : l.toList.find? (fun x => cmp (key x) k == .gt) = none := by
        refine List.find?_eq_none.2 fun x hx => ?_
        have hx := RBNode.cmpLT_iff.1 (RBNode.All_def.1 hl x (RBNode.mem_toList.1 hx))
        have := Std.TransCmp.lt_of_lt_of_isLE hx (Ordering.isLE_iff_ne_gt.2 hc)
        simp [this]
      have hb : (cmp (key cur) k == .gt) = false := beq_eq_false_iff_ne.2 hc
      rw [ihr hv.right hor (by omega), hln]
      simp [hb]

/-- **`lower_bound` finds the first node not ordered before `k`**, in the order of a walk, or
returns the sentinel (`none`) when every stored node is before `k`. The fuel is the tree's depth
plus one. -/
theorem lowerBound_spec [Std.TransCmp cmp] {fuel : Nat} (hT : Tree h head t)
    (ho : t.Ordered fun a b => cmp (key a) (key b)) (hk : Keyed cmp key t g) (k : α)
    (hf : t.depth + 1 ≤ fuel) :
    ∃ r, lowerBound cmp key fuel h head k = some (r.getD head) ∧
      FirstIn (fun x => cmp (key x) k ≠ .lt) (inOrder t g) r := by
  refine ⟨_, lowerBoundLoop_eq hT.1 ho hf, ?_⟩
  have := firstIn_of_find (p := fun x => cmp (key x) k != .lt) (t := t) (g := g)
    fun a ha x hx => by rw [Std.TransCmp.congr_left (hk.ring ha hx)]
  simpa only [bne_iff_ne] using this

/-- **`upper_bound` finds the first node ordered after `k`**, as `lowerBound_spec`. -/
theorem upperBound_spec [Std.TransCmp cmp] {fuel : Nat} (hT : Tree h head t)
    (ho : t.Ordered fun a b => cmp (key a) (key b)) (hk : Keyed cmp key t g) (k : α)
    (hf : t.depth + 1 ≤ fuel) :
    ∃ r, upperBound cmp key fuel h head k = some (r.getD head) ∧
      FirstIn (fun x => cmp (key x) k = .gt) (inOrder t g) r := by
  refine ⟨_, upperBoundLoop_eq hT.1 ho hf, ?_⟩
  have := firstIn_of_find (p := fun x => cmp (key x) k == .gt) (t := t) (g := g)
    fun a ha x hx => by rw [Std.TransCmp.congr_left (hk.ring ha hx)]
  simpa only [beq_iff_eq] using this

/-- **A walk goes up in keys**: no address comes before one with a smaller key. -/
theorem inOrder_sorted [Std.TransCmp cmp] (ho : t.Ordered fun a b => cmp (key a) (key b))
    (hk : Keyed cmp key t g) :
    (inOrder t g).Pairwise fun a b => cmp (key a) (key b) ≠ .gt := by
  have := transCmp_comap (cmp := cmp) key
  refine List.pairwise_flatMap.2 ⟨fun a ha => ?_, ?_⟩
  · refine List.pairwise_of_forall_mem_list fun x hx y hy => ?_
    rw [Std.TransCmp.congr_left (hk.ring ha hx), Std.OrientedCmp.eq_symm (hk.ring ha hy)]
    decide
  · refine (RBNode.ordered_iff.1 ho).imp_of_mem fun {a b} ha hb hab x hx y hy => ?_
    have hab := RBNode.cmpLT_iff.1 hab
    rw [Std.TransCmp.congr_left (hk.ring ha hx), Std.TransCmp.congr_right (hk.ring hb hy), hab]
    decide

end Bounds

end Heap
end Oris.RB
