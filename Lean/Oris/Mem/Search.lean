-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Coalesce
import Oris.RB.Heap.Search

/-!
# The memory layer: the best-fit searches

Step 5 of the memory layer (`Lean/docs/memory-layer.md`, theorem 6 of §4, and §16), over any memory
with the two laws.

- **The tree's searches on the free tree** (`treeLowerBound_spec`, `treeUpperBound_spec`,
  `treeSucc_spec`, `treeNext_spec`): `RB/Heap/Search.lean`'s theorems, the keys being the blocks'
  sizes. A search changes memory only by the first touch of the sentinel, which keeps the
  invariant (`Inv.touch`).
- **Theorem 6** (`extract_spec`, `extractAligned_spec`): each returns the cached block if it fits,
  otherwise a block of the smallest fitting size in the tree, detached and in hand; or `None`, when
  no block of the cache or the tree fits (`Searched`). Neither looks at the list, whose blocks are
  at most `MAX_SMALL_ALLOCATION` bytes: `None` says nothing of them.
- **What they need**: the invariant (`extract_spec_needs_inv`, `extractAligned_spec_needs_inv`); and
  for `extract_aligned`, its caller's guard and an alignment that is not 0
  (`extractAligned_spec_needs_guard`, `extractAligned_spec_needs_nonzero`), on runs of the model.
  That the fuel's bound is needed is not shown.
-/

namespace Oris.Mem
open Oris.Arith (Usize alignmentOffs alignmentOffs_lt alignedFit MAX_ALLOCATION)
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
  /-- It returned `None`: no block of the cache or the tree fits. The cache, the tree's
  nodes and the list are as before, and it logged nothing. -/
  | none : (∀ c, s.mr = some c → ¬ fits c) → (∀ c ∈ s.indexed.map headerOf, ¬ fits c) →
      Inv s' as xs hand → s'.mr = s.mr → s'.indexed = s.indexed → s'.log = s.log →
      Searched fits s s' as xs hand none

/-- What both searches keep, whether they find a block or not. -/
structure SearchKeeps (s s' : State σ) (as : List Arena) (xs : List Addr) : Prop where
  /-- Every header. -/
  headers : KeepsHeaders s.m s'.m as
  /-- Every payload of a block that was in no store. -/
  payloads : KeepsPayloads s.m s'.m as (held s xs [])
  /-- The tree has no more nodes than before, so the fuel that sufficed still does. -/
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
  obtain ⟨s', xs', e, hd, hI', -, hlen, hk', hp', hD, hlog, -⟩ := detach_spec hI hst hf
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
  obtain ⟨s', xs', e, hd, hI', -, hlen, hk', hp', hD, hlog, -⟩ :=
    detach_spec h (b := b) (by simp [held, hmr]) hf
  exact ⟨s', hd, .found (.inl hmr) hfit hI' hD hlog, hk', hp', hlen⟩

/-- A search that finds nothing only touched the sentinel. -/
private theorem searched_none {fits : Addr → Prop} {s : State σ} {as : List Arena}
    {xs hand : List Addr} (h : Inv s as xs hand) (hmr : ∀ c, s.mr = some c → ¬ fits c)
    (hno : ∀ c ∈ s.indexed, ¬ fits (headerOf c)) :
    Searched fits s { s with m := treeHeadPtr s.m } as xs hand none ∧
      SearchKeeps s { s with m := treeHeadPtr s.m } as xs := by
  obtain ⟨hI, hk, hp⟩ := h.touch
  refine ⟨.none hmr (fun c hc => ?_) hI rfl rfl rfl, hk, fun b hb _ => hp b hb (by simp),
    Nat.le_refl _⟩
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hc; exact hno n hn

/-- **Theorem 6, `extract`.** From the invariant, `extract(size)` succeeds. It returns the cached
block if it has at least `size` bytes, otherwise a block of the smallest such size in the tree, and
that block is now in hand; or `None`, and then no block of the cache or the tree has `size` bytes.
The fuel is one more than the number of indexed nodes. The invariant is
needed (`extract_spec_needs_inv`); any `size` will do. -/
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

/-! ## `extract_aligned` -/

/-- The walk's test reads the block's size in full: once the guard has passed,
`size + offset` does not wrap. -/
private theorem fit_iff {sz align o s : Usize}
    (hg : sz.toNat + align.toNat ≤ MAX_ALLOCATION.toNat) (ho : o.toNat < align.toNat) :
    sz + o ≤ s ↔ sz.toNat + o.toNat ≤ s.toNat := by
  rw [BitVec.le_def, (alignedFit sz align o hg ho).1]

/-- **The walk**, once the sentinel is initialised (`h0`), stops at the first node that is `last` or
fits, and changes nothing. -/
theorem extractAlignedLoop_spec {s : State σ} {t : RBNode Addr} {g : Addr → List Addr}
    {fuel : Nat} (hF : FreeTree s.m t g s.indexed) (h0 : treeHeadPtr s.m = s.m)
    (sz align : Usize) (last : Option Addr) (hf : s.indexed.length ≤ fuel) :
    ∀ {rest A : List Addr} {n : Nat}, inOrder t g = A ++ rest → rest.length + 1 ≤ n →
      ∃ r, extractAlignedLoop fuel sz align last n rest.head? s = some (r, s) ∧
        FirstIn (fun x => some x = last ∨
          sz + alignmentOffs (ofAddr x) align ≤ size s.m (headerOf x)) rest r := by
  intro rest
  induction rest with
  | nil =>
    intro A n _ hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact ⟨none, rfl, .none (by simp)⟩
  | cons x rest ih =>
    intro A n e hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [List.length_cons] at hn
    by_cases hx : some x = last ∨ sz + alignmentOffs (ofAddr x) align ≤ size s.m (headerOf x)
    · refine ⟨some x, ?_, .found (A := []) rfl hx (by simp)⟩
      by_cases h1 : some x = last
      · subst h1
        simp [extractAlignedLoop, pure, StateT.pure]
      · simp [extractAlignedLoop, h1, hx.resolve_left h1, bind, StateT.bind, get, getThe,
          MonadStateOf.get, StateT.get, pure, StateT.pure, getMem]
    · obtain ⟨h1, h2⟩ := not_or.1 hx
      obtain ⟨r, hr, hfi⟩ := ih (A := A ++ [x]) (n := n) (by rw [e]; simp) (by omega)
      have hs := treeSucc_spec hF e hf
      rw [h0] at hs
      refine ⟨r, ?_, ?_⟩
      · rw [← hr]
        simp [extractAlignedLoop, h1, h2, hs, bind, StateT.bind, get, getThe, MonadStateOf.get,
          StateT.get, pure, StateT.pure, getMem, setMem, liftOpt, modify, modifyGet,
          MonadStateOf.modifyGet, StateT.modifyGet]
      · cases hfi with
        | found e ha hA =>
          refine .found (A := x :: _) (by rw [e]; rfl) ha fun y hy => ?_
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hx
          · exact hA y hy
        | none hno =>
          refine .none fun y hy => ?_
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hx
          · exact hno y hy

omit [LawfulWordMem σ] in
/-- `extract_aligned` returning the cached block. -/
theorem extractAligned_cached {s s' : State σ} {fuel : Nat} {sz align : Usize} {b : Addr}
    (hmr : s.mr = some b) (hfit : sz + alignmentOffs (ofAddr (mem b)) align ≤ size s.m b)
    (hd : detach fuel b s = some ((), s')) :
    extractAligned fuel sz align s = some (some b, s') := by
  unfold extractAligned
  simp [hmr, hfit, hd, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, getMem]

omit [LawfulWordMem σ] in
/-- `extract_aligned` past the cached block. -/
theorem extractAligned_tree {s : State σ} {fuel : Nat} {sz align : Usize} {m m' : σ}
    {cur last r : Option Addr}
    (hmr : ∀ c, s.mr = some c → ¬ sz + alignmentOffs (ofAddr (mem c)) align ≤ size s.m c)
    (hl : treeLowerBound fuel s.m sz = some (m, cur))
    (hu : treeUpperBound fuel m (sz + align) = some (m', last))
    (hw : extractAlignedLoop fuel sz align last fuel cur { s with m := m' } =
      some (r, { s with m := m' })) :
    extractAligned fuel sz align s = match r with
      | none => some (none, { s with m := m' })
      | some node =>
        let best := headerOf (if some node = last then treeNext m' node else node)
        (detach fuel best { s with m := m' }).map fun p => (some best, p.2) := by
  unfold extractAligned
  obtain ⟨m₀, mr, allocated, indexed, log⟩ := s
  dsimp only at hmr hl hw ⊢
  cases mr <;> cases r <;>
    simp [hl, hu, hw, hmr, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      StateT.pure, getMem, setMem, liftOpt, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, Option.map_eq_bind, Function.comp_def]

/-- **Theorem 6, `extract_aligned`.** As `extract_spec`, where a block fits if it has `size` bytes
left after the offset that aligns its own payload. The block is the smallest that fits, in the
whole tree: the walk goes up in size from `lower_bound(size)`, and when it reaches
`upper_bound(size + alignment)`, every block of that size fits (`alignedFit`). Once
`alloc_aligned`'s guard has passed, no sum wraps. The guard, `align ≠ 0` and the invariant are
needed (`extractAligned_spec_needs_guard`, `extractAligned_spec_needs_nonzero`,
`extractAligned_spec_needs_inv`). The alignment need not be a power of two here; when it is, the
offset lands on a multiple of it (`alignmentOffs_spec`). -/
theorem extractAligned_spec {s : State σ} {as : List Arena} {xs hand : List Addr} {fuel : Nat}
    (h : Inv s as xs hand) {sz align : Usize} (h0 : align ≠ 0)
    (hg : sz.toNat + align.toNat ≤ MAX_ALLOCATION.toNat) (hf : s.indexed.length + 1 ≤ fuel) :
    ∃ r s', extractAligned fuel sz align s = some (r, s') ∧
      Searched (fun b => sz.toNat + (alignmentOffs (ofAddr (mem b)) align).toNat ≤
        (size s.m b).toNat) s s' as xs hand r ∧ SearchKeeps s s' as xs := by
  have ho := fun a : Addr => alignmentOffs_lt (ofAddr a) align h0
  by_cases hc : ∃ b, s.mr = some b ∧ sz + alignmentOffs (ofAddr (mem b)) align ≤ size s.m b
  · obtain ⟨b, hmr, hfit⟩ := hc
    obtain ⟨s', hd, hS, hK⟩ := searched_cached (fits := fun b => sz.toNat +
      (alignmentOffs (ofAddr (mem b)) align).toNat ≤ (size s.m b).toNat) h
      (Nat.le_of_succ_le hf) hmr ((fit_iff hg (ho _)).1 hfit)
    exact ⟨_, s', extractAligned_cached hmr hfit hd, hS, hK⟩
  · have hmr : ∀ c, s.mr = some c → ¬ sz + alignmentOffs (ofAddr (mem c)) align ≤ size s.m c :=
      fun c h1 h2 => hc ⟨c, h1, h2⟩
    have hmr' : ∀ c, s.mr = some c → ¬ sz.toNat + (alignmentOffs (ofAddr (mem c)) align).toNat ≤
        (size s.m c).toNat := fun c h1 h2 => hmr c h1 ((fit_iff hg (ho _)).2 h2)
    obtain ⟨t, g, hF⟩ := h.tree
    have hF' := hF.touched
    have htt : treeHeadPtr (treeHeadPtr s.m) = treeHeadPtr s.m := treeHeadPtr_of_multi hF.touch.1
    have hsz := fun {x} (hx : x ∈ s.indexed) => hF.touch_size hx
    obtain ⟨cur, hl, hcur⟩ := treeLowerBound_spec hF sz hf
    obtain ⟨last, hu, hlast⟩ := treeUpperBound_spec hF' (sz + align) hf
    rw [htt] at hu
    obtain ⟨A, rest, e, rfl, hA⟩ := hcur.split
    have hlen : (inOrder t g).length ≤ s.indexed.length :=
      hF.inOrder_nodup.length_le_of_subset fun x hx => hF.mem_inOrder.1 hx
    obtain ⟨r, hw, hr⟩ := extractAlignedLoop_spec (s := { s with m := treeHeadPtr s.m }) hF' htt
      sz align last (Nat.le_of_succ_le hf) e (n := fuel) (by
        rw [e, List.length_append] at hlen; omega)
    rw [extractAligned_tree hmr hl hu hw]
    -- No node before `cur` fits, and the nodes in `rest` that fit are those the walk tests.
    have hA' : ∀ x ∈ A, ¬ sz.toNat + (alignmentOffs (ofAddr x) align).toNat ≤
        (size s.m (headerOf x)).toNat := fun x hx hfx => hA x hx (BitVec.le_def.2 (by omega))
    have hmem : ∀ x ∈ s.indexed, mem (headerOf x) = x := fun x hx => (h.indexed_block hx).1
    cases hr with
    | none hno =>
      refine ⟨_, _, rfl, searched_none h hmr' fun c hc => ?_⟩
      rw [hmem c hc]
      have hco := hF.mem_inOrder.2 hc
      rw [e] at hco
      rcases List.mem_append.1 hco with hco | hco
      · exact hA' c hco
      · intro hfc
        refine hno c hco (.inr ?_)
        show _ ≤ size (treeHeadPtr s.m) (headerOf c)
        rw [hsz hc]; exact (fit_iff hg (ho _)).2 hfc
    | @found R₁ R₂ x e' hx hR =>
      have hxL : x ∈ s.indexed := hF.mem_inOrder.1 (by rw [e, e']; simp)
      have hbest : ∃ n ∈ s.indexed, (if some x = last then treeNext (treeHeadPtr s.m) x else x) =
          n ∧ size s.m (headerOf n) = size s.m (headerOf x) ∧
          sz.toNat + (alignmentOffs (ofAddr n) align).toNat ≤ (size s.m (headerOf n)).toNat := by
        by_cases hxl : some x = last
        · obtain ⟨hn, hns⟩ := treeNext_spec hF' hxL
          rw [hsz hn, hsz hxL] at hns
          refine ⟨_, hn, ite_eq_left hxl, hns, ?_⟩
          subst hxl
          cases hlast with
          | found _ hlt _ =>
            rw [hsz hxL, ← hns, BitVec.lt_def] at hlt
            have := ho (treeNext (treeHeadPtr s.m) x)
            have hgs : (sz + align).toNat = sz.toNat + align.toNat := by
              rw [BitVec.toNat_add]; rw [Oris.Arith.MAX_ALLOCATION_toNat] at hg
              exact Nat.mod_eq_of_lt (by omega)
            omega
        · have hx := hx.resolve_left hxl
          change _ ≤ size (treeHeadPtr s.m) (headerOf x) at hx
          rw [hsz hxL] at hx
          exact ⟨x, hxL, ite_eq_right hxl, rfl, (fit_iff hg (ho _)).1 hx⟩
      obtain ⟨n, hn, hif, hns, hfit⟩ := hbest
      obtain ⟨s', hd, hS, hK⟩ := searched_tree (fits := fun b => sz.toNat +
        (alignmentOffs (ofAddr (mem b)) align).toNat ≤ (size s.m b).toNat) h
        (Nat.le_of_succ_le hf) hmr' hn (by rw [hmem n hn]; exact hfit) fun c hc hfc => by
          rw [hns]
          rw [hmem c hc] at hfc
          refine hF.first_le (A := A ++ R₁) (B := R₂) (p := fun x => sz.toNat +
            (alignmentOffs (ofAddr x) align).toNat ≤ (size s.m (headerOf x)).toNat)
            (by rw [e, e', List.append_assoc]) (fun y hy => ?_) hc hfc
          rcases List.mem_append.1 hy with hy | hy
          · exact hA' y hy
          · intro hfy
            have hyL : y ∈ s.indexed := hF.mem_inOrder.1 (by rw [e, e']; simp [hy])
            refine hR y hy (.inr ?_)
            show _ ≤ size (treeHeadPtr s.m) (headerOf y)
            rw [hsz hyL]; exact (fit_iff hg (ho _)).2 hfy
      exact ⟨_, s', by simp only [hif, hd, Option.map_some], hS, hK⟩

/-! ## What the two searches need -/

/-- One arena whose only block, 65552 (its payload at 65568, 65488 bytes), is cached. For the
`_needs_` theorems below. -/
private noncomputable def cexCachedPage : State Mem := { cexCut [] [] with mr := some 65552 }

/-- `cexCachedPage` satisfies the invariant. -/
private theorem cexCachedPage_inv : Inv cexCachedPage [⟨65536, 65536, [65552]⟩] [] [] :=
  Checks.inv (by decide +kernel)

/-- A search that returned the cached block, which does not fit, did not do what `Searched` says. -/
private theorem not_searched {sz align : Usize}
    (hr : (extractAligned 1 sz align cexCachedPage).map Prod.fst = some (some 65552))
    (hfit : ¬ sz.toNat + (alignmentOffs (ofAddr (mem 65552)) align).toNat ≤
      (size cexCachedPage.m 65552).toNat) :
    ¬ ∃ r s', extractAligned 1 sz align cexCachedPage = some (r, s') ∧
      Searched (fun b => sz.toNat + (alignmentOffs (ofAddr (mem b)) align).toNat ≤
        (size cexCachedPage.m b).toNat) cexCachedPage s' [⟨65536, 65536, [65552]⟩] [] [] r := by
  rintro ⟨r, s', e, hS⟩
  rw [e] at hr
  obtain rfl : r = some 65552 := Option.some.inj hr
  cases hS with
  | found _ h _ _ _ => exact hfit h

/-- **`extractAligned_spec` needs the guard.** Asked for `2^64 - 65504` bytes aligned to `2^17`, the
cached block's offset is 65504, `size + offset` wraps to 0, and `extract_aligned` returns a block
of 65488 bytes. -/
theorem extractAligned_spec_needs_guard :
    let sz : Usize := BitVec.ofNat 64 (2 ^ 64 - 65504)
    let align : Usize := BitVec.ofNat 64 (2 ^ 17)
    Inv cexCachedPage [⟨65536, 65536, [65552]⟩] [] [] ∧ align ≠ 0 ∧
      ¬ sz.toNat + align.toNat ≤ MAX_ALLOCATION.toNat ∧ cexCachedPage.indexed.length + 1 ≤ 1 ∧
      ¬ ∃ r s', extractAligned 1 sz align cexCachedPage = some (r, s') ∧
        Searched (fun b => sz.toNat + (alignmentOffs (ofAddr (mem b)) align).toNat ≤
          (size cexCachedPage.m b).toNat) cexCachedPage s' [⟨65536, 65536, [65552]⟩] [] [] r :=
  ⟨cexCachedPage_inv, by decide, by decide, by decide +kernel,
    not_searched (by decide +kernel) (by decide +kernel)⟩

/-- **`extractAligned_spec` needs an alignment that is not 0.** With alignment 0 the cached block's
offset is `2^64 - 65568`, so for 65568 bytes `size + offset` wraps to 0, and `extract_aligned`
returns a block of 65488 bytes. -/
theorem extractAligned_spec_needs_nonzero :
    let sz : Usize := 65568
    let align : Usize := 0
    Inv cexCachedPage [⟨65536, 65536, [65552]⟩] [] [] ∧ ¬ align ≠ 0 ∧
      sz.toNat + align.toNat ≤ MAX_ALLOCATION.toNat ∧ cexCachedPage.indexed.length + 1 ≤ 1 ∧
      ¬ ∃ r s', extractAligned 1 sz align cexCachedPage = some (r, s') ∧
        Searched (fun b => sz.toNat + (alignmentOffs (ofAddr (mem b)) align).toNat ≤
          (size cexCachedPage.m b).toNat) cexCachedPage s' [⟨65536, 65536, [65552]⟩] [] [] r :=
  ⟨cexCachedPage_inv, by decide, by decide, by decide +kernel,
    not_searched (by decide +kernel) (by decide +kernel)⟩

/-- One arena whose only block, 65552, is cached although it is in use: no list and no hand give
the invariant. For the two theorems below and `Mem/Ops.lean`'s. -/
noncomputable def cexUsed : State Mem := { cexCut [] [65552] with mr := some 65552 }

/-- `cexUsed` does not satisfy the invariant. -/
theorem cexUsed_not_inv :
    ¬ ∃ xs hand, Inv cexUsed [⟨65536, 65536, [65552]⟩] xs hand := fun ⟨xs, hand, h⟩ => by
  have h1 := (h.free (b := 65552) (by simp [held, cexUsed])).2
  have h2 : used cexUsed.m 65552 = true := by decide +kernel
  rw [h2] at h1; cases h1

/-- A search that returned a block in use did not do what `Searched` says, whatever `fits` is. -/
private theorem not_searched_used {fits : Addr → Prop} {o : Option (Option Addr × State Mem)}
    {as : List Arena} {xs : List Addr}
    (hr : o.map (fun p => (p.1, used p.2.m 65552)) = some (some 65552, true)) :
    ¬ ∃ r s', o = some (r, s') ∧ Searched fits cexUsed s' as xs [] r := by
  rintro ⟨r, s', e, hS⟩
  subst e
  obtain ⟨rfl, h2⟩ := Prod.mk.inj (Option.some.inj hr)
  cases hS with
  | found _ _ hI _ _ =>
    have h1 := (hI.free (b := 65552) (by simp [held])).2
    exact Bool.false_ne_true (h1.symm.trans h2)

/-- **`extract_spec` needs the invariant**: with a block in use cached, `extract` returns it. -/
theorem extract_spec_needs_inv :
    (¬ ∃ xs hand, Inv cexUsed [⟨65536, 65536, [65552]⟩] xs hand) ∧
      cexUsed.indexed.length + 1 ≤ 1 ∧
      ∀ xs, ¬ ∃ r s', extract 1 48 cexUsed = some (r, s') ∧
        Searched (fun b => 48 ≤ size cexUsed.m b) cexUsed s' [⟨65536, 65536, [65552]⟩] xs [] r :=
  ⟨cexUsed_not_inv, by decide +kernel, fun _ => not_searched_used (by decide +kernel)⟩

/-- **`extractAligned_spec` needs the invariant**: as `extract_spec_needs_inv`, with alignment
16. -/
theorem extractAligned_spec_needs_inv :
    let sz : Usize := 48
    let align : Usize := 16
    (¬ ∃ xs hand, Inv cexUsed [⟨65536, 65536, [65552]⟩] xs hand) ∧ align ≠ 0 ∧
      sz.toNat + align.toNat ≤ MAX_ALLOCATION.toNat ∧ cexUsed.indexed.length + 1 ≤ 1 ∧
      ∀ xs, ¬ ∃ r s', extractAligned 1 sz align cexUsed = some (r, s') ∧
        Searched (fun b => sz.toNat + (alignmentOffs (ofAddr (mem b)) align).toNat ≤
          (size cexUsed.m b).toNat) cexUsed s' [⟨65536, 65536, [65552]⟩] xs [] r :=
  ⟨cexUsed_not_inv, by decide, by decide, by decide +kernel,
    fun _ => not_searched_used (by decide +kernel)⟩

end Oris.Mem
