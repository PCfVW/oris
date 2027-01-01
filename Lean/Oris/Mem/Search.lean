-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Stores
import Oris.RB.Heap.Search

/-!
# The memory layer: the best-fit searches

Step 5 of the memory layer (`Lean/docs/memory-layer.md`, theorem 6 of §4, and §16), over any memory
with the two laws.

- **The tree's searches on the free tree** (`treeLowerBound_spec`, `treeUpperBound_spec`,
  `treeSucc_spec`, `treeNext_spec`): `RB/Heap/Search.lean`'s theorems, the keys being the blocks'
  sizes. A search changes memory only by the first touch of the sentinel, which keeps the
  invariant (`Inv.touch`).
- **Theorem 6, `extract`** (`extract_spec`): it returns the cached block if it fits, otherwise a
  block of the smallest fitting size in the tree, detached and in hand; or `None`, when no block of
  the cache or the tree fits (`Searched`). It does not look at the list, whose blocks are at most
  `MAX_SMALL_ALLOCATION` bytes: `None` says nothing of them.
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

/-! ## The first touch and the invariant -/

/-- **The first touch keeps the invariant**, every header and every payload. -/
theorem Inv.touch {s : State σ} {as : List Arena} {xs hand : List Addr} (h : Inv s as xs hand) :
    Inv { s with m := treeHeadPtr s.m } as xs hand ∧ KeepsHeaders s.m (treeHeadPtr s.m) as ∧
      KeepsPayloads s.m (treeHeadPtr s.m) as [] := by
  obtain ⟨t, g, hF⟩ := h.tree
  have hw := hF.touch.2
  have hp : PayloadsOnly s.m (treeHeadPtr s.m) [] := fun w h64 _ => hw w (.inr h64)
  have hk := hp.headers h.layout (by simp)
  refine ⟨h.move hk rfl ⟨t, g, hF.touched⟩ (h.list_kept (ns := []) (by simp) fun w ha => ?_)
    (List.Perm.refl _) h.large h.small h.coalesced, hk, hp.payloads h.layout (by simp)⟩
  exact hw w (ha treeHead (by simp))

/-! ## What the best-fit searches return -/

/-- **What a best-fit search did**, from `s` to `s'`, where `fits b` says that the block `b` serves
the request. -/
inductive Searched (fits : Addr → Prop) (s s' : State σ) (as : List Arena) (xs hand : List Addr) :
    Option Addr → Prop
  /-- It returned a block that fits, now in hand: the cached one; or, when that one does not fit,
  one of the tree's, the smallest size that fits there. It logged what `detach` logs. -/
  | found {b : Addr} {xs' : List Addr} {e : Event} :
      (s.mr = some b ∨ ((∀ c, s.mr = some c → ¬ fits c) ∧ b ∈ s.indexed.map headerOf ∧
        ∀ c ∈ s.indexed.map headerOf, fits c → size s.m b ≤ size s.m c)) →
      fits b → Inv s' as xs' (b :: hand) → Detached s b e → s'.log = s.log ++ [e] →
      Searched fits s s' as xs hand (some b)
  /-- It returned `None`: no block of the cache or the tree fits. The stores are as before, and it
  logged nothing. -/
  | none : (∀ c, s.mr = some c → ¬ fits c) → (∀ c ∈ s.indexed.map headerOf, ¬ fits c) →
      Inv s' as xs hand → s'.log = s.log → Searched fits s s' as xs hand none

/-- What both searches keep, whether they find a block or not. -/
structure SearchKeeps (s s' : State σ) (as : List Arena) (xs : List Addr) : Prop where
  /-- Every header. -/
  headers : KeepsHeaders s.m s'.m as
  /-- Every payload of a block that was in no store. -/
  payloads : KeepsPayloads s.m s'.m as (held s xs [])
  /-- No node joins the tree, so the fuel that sufficed still does. -/
  indexed : s'.indexed.length ≤ s.indexed.length

omit [LawfulWordMem σ] in
/-- `extract` returning the cached block. -/
theorem extract_cached {s s' : State σ} {fuel : Nat} {sz : Usize} {b : Addr} (hmr : s.mr = some b)
    (hfit : sz ≤ size s.m b) (hd : detach fuel b s = some ((), s')) :
    extract fuel sz s = some (some b, s') := by
  unfold extract
  simp [hmr, hfit, hd, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, getMem]

omit [LawfulWordMem σ] in
/-- `extract` past the cached block. -/
theorem extract_tree {s : State σ} {fuel : Nat} {sz : Usize} {m : σ} {r : Option Addr}
    (hmr : ∀ c, s.mr = some c → ¬ sz ≤ size s.m c)
    (hl : treeLowerBound fuel s.m sz = some (m, r)) :
    extract fuel sz s = match r with
      | none => some (none, { s with m := m })
      | some node => (detach fuel (headerOf (treeNext m node)) { s with m := m }).map
          fun p => (some (headerOf (treeNext m node)), p.2) := by
  unfold extract
  cases h : s.mr <;> cases r <;>
    simp [h, hl, hmr, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, getMem, setMem, liftOpt, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, Option.map_eq_bind, Function.comp_def]

/-- Detaching the block a search chose in the tree, after the first touch. -/
private theorem searched_tree {fits : Addr → Prop} {s : State σ} {as : List Arena}
    {xs hand : List Addr} {fuel : Nat} {n : Addr} (h : Inv s as xs hand)
    (hf : s.indexed.length ≤ fuel) (hmr : ∀ c, s.mr = some c → ¬ fits c) (hn : n ∈ s.indexed)
    (hfit : fits (headerOf n))
    (hmin : ∀ c ∈ s.indexed, fits (headerOf c) → size s.m (headerOf n) ≤ size s.m (headerOf c)) :
    ∃ s', detach fuel (headerOf n) { s with m := treeHeadPtr s.m } = some ((), s') ∧
      Searched fits s s' as xs hand (some (headerOf n)) ∧ SearchKeeps s s' as xs := by
  obtain ⟨hI, hk, hp⟩ := h.touch
  have hst := (h.indexed_block hn).2
  have hsz := (hk.fields (h.free_stored hst).1.header).size
  obtain ⟨s', xs', e, hd, hI', -, hlen, hk', hp', hD, hlog⟩ := detach_spec hI hst hf
  refine ⟨s', hd, .found (.inr ⟨hmr, List.mem_map_of_mem hn, fun c hc hfc => ?_⟩) hfit hI' ?_ hlog,
    hk.trans hk', .trans (fun b hb _ => hp b hb (by simp)) hk hp', hlen⟩
  · obtain ⟨n', hn', rfl⟩ := List.mem_map.1 hc; exact hmin n' hn' hfc
  · cases hD with
    | cached h => exact .cached h
    | tree h1 h2 h3 h4 => exact hsz ▸ .tree h1 (hsz ▸ h2) h3 h4
    | list h1 h2 => exact hsz ▸ .list h1 (hsz ▸ h2)

/-- Detaching the cached block. -/
private theorem searched_cached {fits : Addr → Prop} {s : State σ} {as : List Arena}
    {xs hand : List Addr} {fuel : Nat} {b : Addr} (h : Inv s as xs hand)
    (hf : s.indexed.length ≤ fuel) (hmr : s.mr = some b) (hfit : fits b) :
    ∃ s', detach fuel b s = some ((), s') ∧ Searched fits s s' as xs hand (some b) ∧
      SearchKeeps s s' as xs := by
  obtain ⟨s', xs', e, hd, hI', -, hlen, hk', hp', hD, hlog⟩ :=
    detach_spec h (b := b) (by simp [held, hmr]) hf
  exact ⟨s', hd, .found (.inl hmr) hfit hI' hD hlog, hk', hp', hlen⟩

/-- A search that finds nothing only touched the sentinel. -/
private theorem searched_none {fits : Addr → Prop} {s : State σ} {as : List Arena}
    {xs hand : List Addr} (h : Inv s as xs hand) (hmr : ∀ c, s.mr = some c → ¬ fits c)
    (hno : ∀ c ∈ s.indexed, ¬ fits (headerOf c)) :
    Searched fits s { s with m := treeHeadPtr s.m } as xs hand none ∧
      SearchKeeps s { s with m := treeHeadPtr s.m } as xs := by
  obtain ⟨hI, hk, hp⟩ := h.touch
  refine ⟨.none hmr (fun c hc => ?_) hI rfl, hk, fun b hb _ => hp b hb (by simp), Nat.le_refl _⟩
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hc; exact hno n hn

/-- **Theorem 6, `extract`.** From the invariant, `extract(size)` succeeds. It returns the cached
block if it has at least `size` bytes, otherwise a block of the smallest such size in the tree, and
that block is now in hand; or `None`, and then no block of the cache or the tree has `size` bytes.
The fuel is one more than the number of indexed nodes. The invariant is part of the conclusion, and
any `size` will do, so no `_needs_` theorem goes with it. -/
theorem extract_spec {s : State σ} {as : List Arena} {xs hand : List Addr} {fuel : Nat}
    (h : Inv s as xs hand) (sz : Usize) (hf : s.indexed.length + 1 ≤ fuel) :
    ∃ r s', extract fuel sz s = some (r, s') ∧
      Searched (fun b => sz ≤ size s.m b) s s' as xs hand r ∧ SearchKeeps s s' as xs := by
  by_cases hc : ∃ b, s.mr = some b ∧ sz ≤ size s.m b
  · obtain ⟨b, hmr, hfit⟩ := hc
    obtain ⟨s', hd, hS, hK⟩ := searched_cached (fits := fun b => sz ≤ size s.m b) h
      (Nat.le_of_succ_le hf) hmr hfit
    exact ⟨_, s', extract_cached hmr hfit hd, hS, hK⟩
  · have hmr : ∀ c, s.mr = some c → ¬ sz ≤ size s.m c := fun c h1 h2 => hc ⟨c, h1, h2⟩
    obtain ⟨t, g, hF⟩ := h.tree
    obtain ⟨r, hl, hr⟩ := treeLowerBound_spec hF sz hf
    rw [extract_tree hmr hl]
    cases hr with
    | none hno =>
      have := searched_none (fits := fun b => sz ≤ size s.m b) h hmr
        fun c hc => hno c (hF.mem_inOrder.2 hc)
      exact ⟨_, _, rfl, this⟩
    | @found A B a e ha hA =>
      have haL : a ∈ s.indexed := hF.mem_inOrder.1 (by rw [e]; simp)
      obtain ⟨hn, hns⟩ := treeNext_spec hF.touched haL
      rw [hF.touch_size hn, hF.touch_size haL] at hns
      obtain ⟨s', hd, hS, hK⟩ := searched_tree (fits := fun b => sz ≤ size s.m b) h
        (Nat.le_of_succ_le hf) hmr hn (by rw [hns]; exact ha) fun c hc hfc => by
          rw [hns]
          exact hF.first_le (p := fun x => sz ≤ size s.m (headerOf x)) e hA hc hfc
      exact ⟨_, s', by simp only [hd, Option.map_some], hS, hK⟩

end Oris.Mem
