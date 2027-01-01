-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Stores
import Oris.RB.Heap.Search

/-!
# The memory layer: the best-fit searches

Step 5 of the memory layer (`Lean/docs/memory-layer.md`, theorem 6 of §4, and §16), over any memory
with the two laws.

- **The tree's searches on the free tree** (`treeLowerBound_spec`, `treeUpperBound_spec`,
  `treeSucc_spec`, `treeNext_spec`): `RB/Heap/Search.lean`'s theorems, the keys being the blocks'
  sizes. A search changes memory only by the first touch of the sentinel.
-/

namespace Oris.Mem
open Oris.Arith (Usize)
open RBTree (RBNode)
open Oris.RB.Heap

variable {σ : Type} [WordMem σ]

/-! ## The tree's searches in memory -/

/-- The sentinel stands for `None`. -/
private theorem ofSearch_getD {r : Option Addr} (h : ∀ a, r = some a → a ≠ treeHead) :
    ofSearch (r.getD treeHead) = r := by
  cases r with
  | none => simp [ofSearch]
  | some a => simp [ofSearch, h a rfl]

/-- The walk of a free tree visits exactly the indexed nodes. -/
theorem FreeTree.mem_inOrder {m : σ} {t : RBNode Addr} {g : Addr → List Addr} {L : List Addr}
    (hF : FreeTree m t g L) {x : Addr} : x ∈ inOrder t g ↔ x ∈ L :=
  Oris.RB.Heap.mem_inOrder.trans (hF.stored x)

/-- An indexed node is not the sentinel. -/
theorem FreeTree.ne_treeHead {m : σ} {t : RBNode Addr} {g : Addr → List Addr} {L : List Addr}
    (hF : FreeTree m t g L) {x : Addr} (hx : x ∈ L) : x ≠ treeHead := by
  have := (hF.arena x hx).page
  unfold treeHead; dsimp only [Addr] at *; omega

/-- **`next` on the free tree** returns an indexed node whose block has the same size. -/
theorem treeNext_spec {m : σ} {t : RBNode Addr} {g : Addr → List Addr} {L : List Addr}
    (hF : FreeTree m t g L) {x : Addr} (hx : x ∈ L) :
    treeNext m x ∈ L ∧ size m (headerOf (treeNext m x)) = size m (headerOf x) := by
  have hx' := (hF.stored x).2 hx
  rcases hF.state with ⟨-, rfl⟩ | hM
  · simp [Stored] at hx'
  · obtain ⟨h1, h2⟩ := next_spec hM.groups hM.keyed hx'
    exact ⟨(hF.stored _).1 h1, BitVec.eq_of_toNat_eq (Nat.compare_eq_eq.1 h2)⟩

variable [LawfulWordMem σ]

/-- The first touch keeps every indexed block's size. -/
theorem FreeTree.touch_size {m : σ} {t : RBNode Addr} {g : Addr → List Addr} {L : List Addr}
    (hF : FreeTree m t g L) {x : Addr} (hx : x ∈ L) :
    size (treeHeadPtr m) (headerOf x) = size m (headerOf x) := by
  have := (hF.arena x hx).page
  exact key_congr (by dsimp only [Addr] at *; omega)
    (hF.touch.2 _ (.inr (by unfold treeHead; dsimp only [Addr] at *; omega)))

/-- The walk of a free tree visits each indexed node once. -/
theorem FreeTree.inOrder_nodup {m : σ} {t : RBNode Addr} {g : Addr → List Addr} {L : List Addr}
    (hF : FreeTree m t g L) : (inOrder t g).Nodup :=
  have hM := hF.touch.1
  hM.groups.inOrder_nodup hM.tree.1.nodup

/-- **The walk of a free tree goes up in sizes.** -/
theorem FreeTree.inOrder_sorted {m : σ} {t : RBNode Addr} {g : Addr → List Addr} {L : List Addr}
    (hF : FreeTree m t g L) :
    (inOrder t g).Pairwise fun a b => size m (headerOf a) ≤ size m (headerOf b) := by
  have hM := hF.touch.1
  refine (Oris.RB.Heap.inOrder_sorted hM.ordered hM.keyed).imp_of_mem fun {a b} ha hb h => ?_
  rw [← hF.touch_size (hF.mem_inOrder.1 ha), ← hF.touch_size (hF.mem_inOrder.1 hb)]
  exact Nat.compare_ne_gt.1 h

/-- **The first node that fits is a smallest one**: if no node before `a` in the walk satisfies `p`,
every node that does is at least as large as `a`. -/
private theorem FreeTree.first_le {m : σ} {t : RBNode Addr} {g : Addr → List Addr}
    {L : List Addr} (hF : FreeTree m t g L) {p : Addr → Prop} {A B : List Addr} {a c : Addr}
    (e : inOrder t g = A ++ a :: B) (hA : ∀ x ∈ A, ¬ p x) (hc : c ∈ L) (hp : p c) :
    size m (headerOf a) ≤ size m (headerOf c) := by
  have hs := hF.inOrder_sorted
  have hc := hF.mem_inOrder.2 hc
  rw [e] at hs hc
  rcases List.mem_append.1 hc with hc | hc
  · exact absurd hp (hA c hc)
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact BitVec.le_refl _
    · exact (List.pairwise_cons.1 (List.pairwise_append.1 hs).2.1).1 c hc

/-- **`lower_bound` on the free tree** finds the first node, in the order of a walk, whose block has
at least `k` bytes, and only touches the sentinel. The fuel is one more than the number of indexed
nodes. -/
theorem treeLowerBound_spec {m : σ} {t : RBNode Addr} {g : Addr → List Addr} {L : List Addr}
    {fuel : Nat} (hF : FreeTree m t g L) (k : Usize) (hf : L.length + 1 ≤ fuel) :
    ∃ r, treeLowerBound fuel m k = some (treeHeadPtr m, r) ∧
      FirstIn (fun x => k ≤ size m (headerOf x)) (inOrder t g) r := by
  have hM := hF.touch.1
  have hd := hF.depth_le
  obtain ⟨r, e, hr⟩ := lowerBound_spec hM.tree hM.ordered hM.keyed k (fuel := fuel) (by omega)
  have hr := hr.congr (q := fun x => k ≤ size m (headerOf x)) fun x hx => by
    rw [← hF.touch_size (hF.mem_inOrder.1 hx)]
    exact Nat.compare_ne_lt
  refine ⟨r, ?_, hr⟩
  unfold treeLowerBound
  dsimp only
  rw [e, Option.map_some, ofSearch_getD fun a ha => hF.ne_treeHead (hF.mem_inOrder.1 ?_)]
  subst ha; cases hr with | found e => rw [e]; simp

/-- **`upper_bound` on the free tree** finds the first node whose block has more than `k` bytes, as
`treeLowerBound_spec`. -/
theorem treeUpperBound_spec {m : σ} {t : RBNode Addr} {g : Addr → List Addr} {L : List Addr}
    {fuel : Nat} (hF : FreeTree m t g L) (k : Usize) (hf : L.length + 1 ≤ fuel) :
    ∃ r, treeUpperBound fuel m k = some (treeHeadPtr m, r) ∧
      FirstIn (fun x => k < size m (headerOf x)) (inOrder t g) r := by
  have hM := hF.touch.1
  have hd := hF.depth_le
  obtain ⟨r, e, hr⟩ := upperBound_spec hM.tree hM.ordered hM.keyed k (fuel := fuel) (by omega)
  have hr := hr.congr (q := fun x => k < size m (headerOf x)) fun x hx => by
    rw [← hF.touch_size (hF.mem_inOrder.1 hx)]
    exact Nat.compare_eq_gt
  refine ⟨r, ?_, hr⟩
  unfold treeUpperBound
  dsimp only
  rw [e, Option.map_some, ofSearch_getD fun a ha => hF.ne_treeHead (hF.mem_inOrder.1 ?_)]
  subst ha; cases hr with | found e => rw [e]; simp

/-- **`succ` on the free tree** returns the next node of the walk, and only touches the sentinel.
The fuel is the number of indexed nodes. -/
theorem treeSucc_spec {m : σ} {t : RBNode Addr} {g : Addr → List Addr} {L : List Addr}
    {fuel : Nat} (hF : FreeTree m t g L) {x : Addr} {A B : List Addr}
    (e : inOrder t g = A ++ x :: B) (hf : L.length ≤ fuel) :
    treeSucc fuel m x = some (treeHeadPtr m, B.head?) := by
  have hM := hF.touch.1
  unfold treeSucc
  dsimp only
  rw [succ_spec hM.tree hM.groups (by decide) e (Nat.le_trans hF.depth_le hf), Option.map_some,
    List.headD_eq_head?_getD, ofSearch_getD fun a ha => hF.ne_treeHead (hF.mem_inOrder.1 ?_)]
  rw [e]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_mem_head? ha))

end Oris.Mem
