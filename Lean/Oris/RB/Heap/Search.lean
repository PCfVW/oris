-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.RB.Heap.Multi

/-!
# The searches' pointer proofs

Step 5 of the memory layer (`Lean/docs/memory-layer.md`, §16), at the heap layer: what
`rbtree.rs`'s `lower_bound`, `upper_bound`, `succ` and `next` return on a multi-tree, for any key
and comparison, with the fuel that suffices.

- **The order of a walk**, `inOrder t g` (`Heap/Multi.lean`), is by increasing key
  (`inOrder_sorted`). `FirstIn p l r`: `r` is the first address of `l` that satisfies `p`.
- **The bounds** (`lowerBound_spec`, `upperBound_spec`): the first node of the walk whose key is not
  below `k`, or is above `k`. Fuel: the tree's depth plus one.
- **The walk** (`succ_spec`): `succ` returns the next node of the walk, duplicates included, or the
  sentinel after the last. Fuel: the tree's depth. `next_spec`: `next` stays in the group.
- **The smallest element** (`minOrMax_spec`): from the root, `min_or_max` to the left returns the
  first node of the walk, or the sentinel. Fuel: the tree's depth plus one. Before that node, there
  is nothing to return, and `pred_or_succ` to the left does not end (`pred_of_smallest_diverges`;
  `docs/errata/README.md` E14).
- **What they need**: the order and the keys of the groups for the bounds
  (`lowerBound_spec_needs_ordered`, `lowerBound_spec_needs_keyed`, and the same two for
  `upperBound_spec`), a sentinel that is not null for `succ` (`succ_spec_needs_headNotNull`).
  `Tree` and `Groups` say what `t` and `g` are, and the fuel's bound is not shown to be needed.
-/

namespace Oris.RB
namespace Heap
open RBTree (RBNode RBColor)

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
plus one. The order and the groups' keys are needed (`lowerBound_spec_needs_ordered`,
`lowerBound_spec_needs_keyed`). -/
theorem lowerBound_spec [Std.TransCmp cmp] {fuel : Nat} (hT : Tree h head t)
    (ho : t.Ordered fun a b => cmp (key a) (key b)) (hk : Keyed cmp key t g) (k : α)
    (hf : t.depth + 1 ≤ fuel) :
    ∃ r, lowerBound cmp key fuel h head k = some (r.getD head) ∧
      FirstIn (fun x => cmp (key x) k ≠ .lt) (inOrder t g) r := by
  refine ⟨_, lowerBoundLoop_eq hT.1 ho hf, ?_⟩
  have := firstIn_of_find (p := fun x => cmp (key x) k != .lt) (t := t) (g := g)
    fun a ha x hx => by rw [Std.TransCmp.congr_left (hk.ring ha hx)]
  simpa only [bne_iff_ne] using this

/-- **`upper_bound` finds the first node ordered after `k`**, as `lowerBound_spec`
(`upperBound_spec_needs_ordered`, `upperBound_spec_needs_keyed`). -/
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

/-! ## `succ` and `next` -/

section Walk

variable {h : Heap} {head : Addr} {t : RBNode Addr} {g : Addr → List Addr}

/-- A node of a tree is not nil. -/
private theorem Rep.isNil_false {a p : Addr} {s : Side} (hr : Rep h head a p s t)
    (ha : a ≠ head) : isNil h a = false := by
  cases hr with
  | nil => exact absurd rfl ha
  | node ha hn hp hs hc hl hr =>
    have hnd := nodup_node (Rep.node ha hn hp hs hc hl hr).nodup
    refine beq_eq_false_iff_ne.2 fun e => hnd.not_mem_right ?_
    have e : (h a).right = a := e
    have := hr.root_mem (by rw [e]; exact ha)
    rwa [e] at this

/-- `pred_or_succ`'s descent to the left ends at the subtree's first node. -/
private theorem toExtreme_eq (hnil : isNil h head = true) :
    ∀ {t : RBNode Addr} {fuel : Nat} {a p y : Addr} {s : Side} {B : List Addr},
      Rep h head a p s t → t.toList = y :: B → t.depth ≤ fuel →
      toExtreme h .left fuel a = some y := by
  intro t
  induction t with
  | nil => intro fuel a p y s B _ e _; simp at e
  | node c l v r ihl _ =>
    intro fuel a p y s B hr e hf
    have hv := hr.node_inv
    obtain rfl := hv.eq
    simp only [RBNode.depth] at hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [RBNode.toList_node] at e
    by_cases hl : (h a).left = head
    · have : l = .nil := by
        have := hv.left; rw [hl] at this; cases this with
        | nil => rfl
        | node hh => exact absurd rfl hh
      subst this
      simp only [RBNode.toList_nil, List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, -⟩ := e
      simp [toExtreme, childAt, hl, hnil]
    · simp only [toExtreme, childAt, hv.left.isNil_false hl]
      have hm := hv.left.root_mem hl
      cases hlt : l.toList with
      | nil => rw [hlt] at hm; cases hm
      | cons z C =>
        rw [hlt] at e
        obtain rfl := (List.cons.injEq .. ▸ e : z = y ∧ _).1
        exact ihl hv.left hlt (by omega)

/-- `pred_or_succ`'s climb stops at the parent of a left child. -/
private theorem climb_stop {f : Nat} {a p : Addr} (hs : (h a).side = .left) (hf : 1 ≤ f) :
    climb h .right f a p = some p := by
  obtain ⟨f, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by omega⟩
  simp [climb, parentSide, hs]

/-- `pred_or_succ`'s climb goes on from the parent of a right child. -/
private theorem climb_up {f : Nat} {a p : Addr} (hs : (h a).side = .right) :
    climb h .right (f + 1) a p = climb h .right f p (h p).parent := by
  simp [climb, parentSide, parent, hs]

/-- `pred_or_succ` after its chain: from the attached node `x`, the climb or the descent. -/
private def treeStep (h : Heap) (fuel : Nat) (x : Addr) : Option Addr :=
  if isNil h (childAt h x .right) then climb h .right fuel x (parent h x)
  else toExtreme h .left fuel (childAt h x .right)

/-- **Where the step from `x` lands**, seen from a subtree that holds `x`: at the node after `x` in
the subtree, or, when `x` is its last, where a climb from the subtree's root does. -/
private theorem treeStep_rep (hnil : isNil h head = true) {a p x : Addr} {s : Side} {fuel : Nat}
    (hr : Rep h head a p s t) (hx : x ∈ t.toList) (hf : t.depth ≤ fuel) :
    ∃ A B, t.toList = A ++ x :: B ∧
      ((∃ y C, B = y :: C ∧ treeStep h fuel x = some y) ∨
        (B = [] ∧ ∃ f, fuel + 1 ≤ f + t.depth ∧ treeStep h fuel x = climb h .right f a p)) := by
  induction hr with
  | nil => simp at hx
  | @node a p s c l r ha hn hp hs hc hl hr ihl ihr =>
    simp only [RBNode.depth] at hf ⊢
    simp only [RBNode.toList_node, List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with hx | rfl | hx
    · obtain ⟨A, B, e, ⟨y, C, rfl, hy⟩ | ⟨rfl, f, hf', hy⟩⟩ := ihl hx (by omega)
      · exact ⟨A, y :: C ++ a :: r.toList, by rw [e]; simp, .inl ⟨y, _, rfl, hy⟩⟩
      · refine ⟨A, a :: r.toList, by rw [e]; simp, .inl ⟨a, _, rfl, ?_⟩⟩
        rw [hy]; exact climb_stop (hl.root_fields hx).2 (by omega)
    · refine ⟨l.toList, r.toList, rfl, ?_⟩
      by_cases hrn : (h x).right = head
      · have : r = .nil := by
          rw [hrn] at hr; cases hr with
          | nil => rfl
          | node hh => exact absurd rfl hh
        subst this
        exact .inr ⟨rfl, fuel, by omega, by simp [treeStep, childAt, hrn, hnil, parent, hp]⟩
      · have hm := hr.root_mem hrn
        cases hrt : r.toList with
        | nil => rw [hrt] at hm; cases hm
        | cons y C =>
          refine .inl ⟨y, C, rfl, ?_⟩
          have := toExtreme_eq hnil hr hrt (fuel := fuel) (by omega)
          simpa [treeStep, childAt, hr.isNil_false hrn] using this
    · obtain ⟨A, B, e, ⟨y, C, rfl, hy⟩ | ⟨rfl, f, hf', hy⟩⟩ := ihr hx (by omega)
      · exact ⟨l.toList ++ a :: A, y :: C, by rw [e]; simp, .inl ⟨y, C, rfl, hy⟩⟩
      · refine ⟨l.toList ++ a :: A, [], by rw [e]; simp, .inr ⟨rfl, ?_⟩⟩
        obtain ⟨f, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by omega⟩
        refine ⟨f, by omega, ?_⟩
        rw [hy, climb_up (hr.root_fields hx).2, hp]

/-- From an attached node, the step lands on the tree's next node, or on the sentinel. -/
private theorem treeStep_eq (hT : Tree h head t) {x : Addr} {A B : List Addr} {fuel : Nat}
    (e : t.toList = A ++ x :: B) (hf : t.depth ≤ fuel) :
    treeStep h fuel x = some (B.headD head) := by
  have hnil : isNil h head = true := beq_iff_eq.2 hT.2.1
  have hx : x ∈ t.toList := by rw [e]; simp
  obtain ⟨A', B', e', hs⟩ := treeStep_rep hnil hT.1 hx hf
  have hnd := hT.1.nodup
  obtain ⟨rfl, rfl⟩ := split_unique hnd e e'
  rcases hs with ⟨y, C, rfl, hy⟩ | ⟨rfl, f, hf', hy⟩
  · exact hy
  · rw [hy]; exact climb_stop (hT.1.root_fields hx).2 (by omega)

/-- An attached node has a `parent`: the sentinel or another node. -/
private theorem parent_ne_null (hT : Tree h head t) (h0 : head ≠ null) {a : Addr}
    (ha : a ∈ t.toList) : parent h a ≠ null := by
  obtain ⟨P, S, c, l, r, path, rfl, hl⟩ := hT.located_of_mem ha
  rw [parent, hl.1.node_inv.parent]
  rcases hl.2.slot with rfl | hP
  · exact h0
  · refine (hT.1.mem_ne (x := P) ?_).2
    rw [RBNode.Path.fill_toList]
    simp only [RBNode.Path.withList, List.mem_append] at hP ⊢
    exact hP.elim (fun h => .inl (.inl h)) .inr

/-- **`succ` walks the multi-tree in order**: from a node of the walk, it returns the one after it,
the rest of the node's group first, then the tree's next attached node; after the last, the
sentinel. The fuel is the tree's depth. The sentinel must not be null
(`succ_spec_needs_headNotNull`). -/
theorem succ_spec (hT : Tree h head t) (hg : Groups h head t g) (h0 : head ≠ null) {x : Addr}
    {A B : List Addr} {fuel : Nat} (e : inOrder t g = A ++ x :: B) (hf : t.depth ≤ fuel) :
    succ fuel h x = some (B.headD head) := by
  have hnd := hg.inOrder_nodup hT.1.nodup
  have hx : x ∈ inOrder t g := by rw [e]; simp
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨T, U, hTU⟩ := List.append_of_mem ha
  obtain ⟨C, D, hCD⟩ := List.append_of_mem hx
  have e' : inOrder t g = (T.flatMap fun a => a :: g a) ++ C ++
      x :: (D ++ U.flatMap fun a => a :: g a) := by
    simp only [inOrder, hTU, List.flatMap_append, List.flatMap_cons, hCD, List.append_assoc,
      List.cons_append]
  obtain ⟨-, rfl⟩ := split_unique hnd e e'
  have hr := hg.ring a ha
  rw [hCD, List.append_assoc, List.cons_append, linked_append_iff] at hr
  cases D with
  | cons y D =>
    have hy : y ∈ g a := by
      cases C with
      | nil => rw [(List.cons.inj hCD).2]; simp
      | cons _ C => rw [(List.cons.inj hCD).2]; simp
    have hn : (h x).next = y := (linked_cons_cons.1 hr.2).1
    simp [succ, predOrSucc, neighbour, hn, hg.detached a ha y hy]
  | nil =>
    have hn : (h x).next = a := (linked_cons_cons.1 hr.2).1
    have hp : parent h a ≠ null := parent_ne_null hT h0 ha
    have := treeStep_eq hT hTU hf
    simp only [succ, predOrSucc, neighbour, hn, beq_iff_eq, hp, ite_false, Side.other]
    simp only [treeStep] at this
    rw [this]
    cases U <;> simp

/-- **`next` stays in the group**: from a stored node, it is a stored node with the same key. -/
theorem next_spec {α : Type _} {cmp : α → α → Ordering} [Std.TransCmp cmp] {key : Addr → α}
    (hg : Groups h head t g) (hk : Keyed cmp key t g) {x : Addr} (hx : Stored t g x) :
    Stored t g (next h x) ∧ cmp (key (next h x)) (key x) = .eq := by
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 (mem_inOrder.2 hx)
  have hn : next h x ∈ a :: g a := (hg.neighbours_mem ha hx).1
  exact ⟨stored_of_mem ha hn,
    Std.TransCmp.eq_trans (hk.ring ha hn) (Std.OrientedCmp.eq_symm (hk.ring ha hx))⟩

/-- `min_or_max`'s loop to the left ends at the subtree's first node, or keeps `best` if the subtree
is empty. -/
private theorem minOrMaxLoop_eq (hnil : isNil h head = true) :
    ∀ {t : RBNode Addr} {fuel : Nat} {best a p : Addr} {s : Side},
      Rep h head a p s t → t.depth < fuel →
      minOrMaxLoop h .left fuel best a = some (t.toList.headD best) := by
  intro t
  induction t with
  | nil =>
    intro fuel best a p s hr hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    cases hr
    simp [minOrMaxLoop, hnil]
  | node c l v r ihl _ =>
    intro fuel best a p s hr hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hv := hr.node_inv
    obtain rfl := hv.eq
    have ha : a ≠ head := by cases hr with | node ha => exact ha
    simp only [RBNode.depth] at hf
    have := ihl (best := a) hv.left (show l.depth < f by omega)
    simp only [minOrMaxLoop, hr.isNil_false ha, childAt, Bool.false_eq_true, ite_false, this]
    cases h : l.toList <;> simp [h]

/-- **`min_or_max` to the left finds the first node of the walk**: from the root, the attached node
of the smallest key, or the sentinel if the tree is empty. The fuel is the tree's depth plus one:
the loop tests the nil child too. -/
theorem minOrMax_spec (hT : Tree h head t) (g : Addr → List Addr) {fuel : Nat}
    (hf : t.depth < fuel) :
    minOrMax fuel h (childAt h head .left) .left = some ((inOrder t g).headD head) := by
  have hnil : isNil h head = true := by simp [isNil, childAt, hT.2.1]
  have h1 := minOrMaxLoop_eq (best := childAt h head .left) hnil hT.1 hf
  have h2 : t.toList.headD (childAt h head .left) = (inOrder t g).headD head := by
    cases hl : t.toList with
    | cons a l => simp [inOrder, hl]
    | nil =>
      have e : ∀ {a : Addr}, Rep h head a head .left .nil → a = head := by
        intro a hr; cases hr; rfl
      cases t with
      | nil => simpa [inOrder, childAt] using e hT.1
      | node => simp at hl
  rw [← h2]; exact h1

end Walk

/-! ## Each hypothesis is needed

Heaps with the sentinel at 1 unless it is null, keyed by the addresses (`key = id`), checked by the
kernel. -/

/-- The valid, unordered tree `((· 3R ·) 2B ·)`, for `lowerBound_spec_needs_ordered` and
`upperBound_spec_needs_ordered`. -/
private def cexUnordered : Heap := fun a =>
  if a = 1 then { left := 2, right := 1, parent := 1 }
  else if a = 2 then { left := 3, right := 1, prev := 2, next := 2, parent := 1 }
  else if a = 3 then { left := 1, right := 1, prev := 3, next := 3, parent := 2, red := true }
  else {}

/-- `cexUnordered` represents its tree. -/
private theorem cexUnordered_tree :
    Tree cexUnordered 1 (.node .black (.node .red .nil 3 .nil) 2 .nil) :=
  ⟨.node (by decide) (by decide) (by decide) (by decide) (by decide)
    (.node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil) .nil,
    by decide, by decide⟩

/-- The tree of `cexUnordered` is not ordered. -/
private theorem cexUnordered_not_ordered :
    ¬ (RBNode.node .black (.node .red .nil 3 .nil) 2 .nil).Ordered
      fun a b : Addr => compare (id a) (id b) := by
  have := transCmp_comap (cmp := (compare : Nat → Nat → Ordering)) (id : Addr → Nat)
  intro h
  exact absurd (RBNode.cmpLT_iff.1 (RBNode.All_def.1 h.1 3
    (RBNode.mem_toList.1 (by decide)))) (by decide)

/-- The tree `(· 2B ·)`, whose node's group also holds 3, for `lowerBound_spec_needs_keyed` and
`upperBound_spec_needs_keyed`. -/
private def cexUnkeyed : Heap := fun a =>
  if a = 1 then { left := 2, right := 1, parent := 1 }
  else if a = 2 then { left := 1, right := 1, prev := 3, next := 3, parent := 1 }
  else if a = 3 then { prev := 2, next := 2 }
  else {}

/-- `cexUnkeyed` represents its tree. -/
private theorem cexUnkeyed_tree : Tree cexUnkeyed 1 (.node .black .nil 2 .nil) :=
  ⟨.node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil, by decide,
    by decide⟩

/-- A search that returned the sentinel although `x`, in the list, satisfies the test. -/
private theorem not_firstIn {p : Addr → Prop} {l : List Addr} {head x : Addr} {o : Option Addr}
    (ho : o = some head) (hh : head ∉ l) (hx : x ∈ l) (hp : p x) :
    ¬ ∃ r : Option Addr, o = some (r.getD head) ∧ FirstIn p l r := by
  rintro ⟨r, e, hr⟩
  cases hr with
  | @found A B a el _ _ =>
    obtain rfl : head = a := Option.some.inj (ho.symm.trans e)
    exact hh (by rw [el]; simp)
  | none hn => exact hn x hx hp

/-- **`lowerBound_spec` needs the tree ordered**: from the root 2, below 3, the descent goes right
and misses 3, on the left. -/
theorem lowerBound_spec_needs_ordered : ∃ (fuel : Nat) (h : Heap) (head k : Addr)
    (t : RBNode Addr) (g : Addr → List Addr), Tree h head t ∧
      ¬ t.Ordered (fun a b => compare (id a) (id b)) ∧ Keyed compare id t g ∧
      t.depth + 1 ≤ fuel ∧
      ¬ ∃ r, lowerBound compare id fuel h head k = some (r.getD head) ∧
        FirstIn (fun x => compare (id x) k ≠ .lt) (inOrder t g) r :=
  ⟨3, cexUnordered, 1, 3, _, fun _ => [], cexUnordered_tree, cexUnordered_not_ordered,
    fun _ _ _ hm => absurd hm List.not_mem_nil, by decide,
    not_firstIn (x := 3) (by decide) (by decide) (by decide) (by decide)⟩

/-- **`upperBound_spec` needs the tree ordered**: as `lowerBound_spec_needs_ordered`, searching
above 2. -/
theorem upperBound_spec_needs_ordered : ∃ (fuel : Nat) (h : Heap) (head k : Addr)
    (t : RBNode Addr) (g : Addr → List Addr), Tree h head t ∧
      ¬ t.Ordered (fun a b => compare (id a) (id b)) ∧ Keyed compare id t g ∧
      t.depth + 1 ≤ fuel ∧
      ¬ ∃ r, upperBound compare id fuel h head k = some (r.getD head) ∧
        FirstIn (fun x => compare (id x) k = .gt) (inOrder t g) r :=
  ⟨3, cexUnordered, 1, 2, _, fun _ => [], cexUnordered_tree, cexUnordered_not_ordered,
    fun _ _ _ hm => absurd hm List.not_mem_nil, by decide,
    not_firstIn (x := 3) (by decide) (by decide) (by decide) (by decide)⟩

/-- **`lowerBound_spec` needs each group to share one key**: 3, in 2's group, is not below 3, and
the descent compares 2 only. -/
theorem lowerBound_spec_needs_keyed : ∃ (fuel : Nat) (h : Heap) (head k : Addr)
    (t : RBNode Addr) (g : Addr → List Addr), Tree h head t ∧
      t.Ordered (fun a b => compare (id a) (id b)) ∧ ¬ Keyed compare id t g ∧
      t.depth + 1 ≤ fuel ∧
      ¬ ∃ r, lowerBound compare id fuel h head k = some (r.getD head) ∧
        FirstIn (fun x => compare (id x) k ≠ .lt) (inOrder t g) r :=
  ⟨2, cexUnkeyed, 1, 3, _, fun _ => [3], cexUnkeyed_tree, ⟨trivial, trivial, trivial, trivial⟩,
    fun hk => absurd (hk 2 (by decide) 3 (by decide)) (by decide), by decide,
    not_firstIn (x := 3) (by decide) (by decide) (by decide) (by decide)⟩

/-- **`upperBound_spec` needs each group to share one key**: as `lowerBound_spec_needs_keyed`,
searching above 2. -/
theorem upperBound_spec_needs_keyed : ∃ (fuel : Nat) (h : Heap) (head k : Addr)
    (t : RBNode Addr) (g : Addr → List Addr), Tree h head t ∧
      t.Ordered (fun a b => compare (id a) (id b)) ∧ ¬ Keyed compare id t g ∧
      t.depth + 1 ≤ fuel ∧
      ¬ ∃ r, upperBound compare id fuel h head k = some (r.getD head) ∧
        FirstIn (fun x => compare (id x) k = .gt) (inOrder t g) r :=
  ⟨2, cexUnkeyed, 1, 2, _, fun _ => [3], cexUnkeyed_tree, ⟨trivial, trivial, trivial, trivial⟩,
    fun hk => absurd (hk 2 (by decide) 3 (by decide)) (by decide), by decide,
    not_firstIn (x := 3) (by decide) (by decide) (by decide) (by decide)⟩

/-- The tree `(· 2B ·)` with the sentinel at the null address 0, for
`succ_spec_needs_headNotNull`. -/
private def cexNullHead : Heap := fun a =>
  if a = 0 then { left := 2, right := 0, parent := 0 }
  else if a = 2 then { left := 0, right := 0, prev := 2, next := 2, parent := 0 }
  else {}

/-- **`succ_spec` needs `head ≠ null`**: with the sentinel at the null address, the root's `parent`
word holds null, so `succ` takes the root 2 for a member of its own chain and returns it again. -/
theorem succ_spec_needs_headNotNull : ∃ (fuel : Nat) (h : Heap) (head x : Addr)
    (t : RBNode Addr) (g : Addr → List Addr) (A B : List Addr), Tree h head t ∧
      Groups h head t g ∧ ¬ head ≠ null ∧ inOrder t g = A ++ x :: B ∧ t.depth ≤ fuel ∧
      ¬ succ fuel h x = some (B.headD head) := by
  refine ⟨1, cexNullHead, 0, 2, .node .black .nil 2 .nil, fun _ => [], [], [],
    ⟨.node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil, by decide,
      by decide⟩, .alone fun a ha => ?_, by decide, by decide, by decide, by decide⟩
  obtain rfl : a = 2 := by simpa using ha
  decide

/-! ## Before the smallest element (E14) -/

/-- What `insert_counted` leaves of an empty tree, the sentinel at 1, when it inserts the node 2. -/
private def oneNode : Heap :=
  ((insertCounted compare id 1 (initHead (fun _ => {}) 1) 1 2).map (·.1)).getD fun _ => {}

/-- **`pred_or_succ` to the left of the smallest element does not end**: on the tree that one
insertion makes, whatever the fuel. The climb reaches the sentinel, whose own side and parent still
hold what `head_ptr` wrote, left and itself. In the Rust, a `debug_assert!`, not modelled, stops the
climb there (`docs/errata/README.md`, E14). In other trees, the sentinel's two fields hold what the
last rotation or erasure left, and the climb may end on a node. -/
theorem pred_of_smallest_diverges : ∃ (h : Heap) (head x : Addr) (t : RBNode Addr)
    (g : Addr → List Addr), Tree h head t ∧ Groups h head t g ∧ head ≠ null ∧ inOrder t g = [x] ∧
      ∀ fuel, predOrSucc fuel h x .left = none := by
  refine ⟨oneNode, 1, 2, .node .black .nil 2 .nil, fun _ => [],
    ⟨.node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil, by decide,
      by decide⟩, .alone fun a ha => ?_, by decide, by decide, fun fuel => ?_⟩
  · obtain rfl : a = 2 := by simpa using ha
    decide
  · have loop : ∀ fuel, climb oneNode .left fuel 1 1 = none := by
      intro fuel
      induction fuel with
      | zero => rfl
      | succ fuel ih => exact ih
    cases fuel with
    | zero => rfl
    | succ fuel => exact loop fuel

end Heap
end Oris.RB
