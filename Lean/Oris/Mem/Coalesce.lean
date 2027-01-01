-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Stores

/-!
# The memory layer: `coalesce_block`

Step 4b of the memory layer (`Lean/docs/memory-layer.md`, theorem 5 of §4, and §15), over any memory
with the two laws.

- **`merge` keeps the invariant** (`merge_inv`), when neither the absorbed block nor the
  absorbing one is in a store.
- **Theorem 5** (`coalesceBlock_spec`): `coalesce_block` replaces a block in hand and its free
  neighbours by one free block whose neighbours are used. Every used block survives with its
  payload (`UsedKept`).
- **Each theorem needs the blocks where it says they are**: `attach_spec_needs_hand`,
  `detach_spec_needs_stored`, `coalesceBlock_spec_needs_stored`, `merge_inv_needs_prev` and
  `merge_inv_needs_unstored`, on runs of the model.
-/

namespace Oris.Mem

open Oris.Arith (ArenaDisjoint Usize)
open Oris.RB.Heap (Addr null)

variable {σ : Type} [WordMem σ]

/-! ## Blocks and their free neighbours -/

/-- A real block's free `next` is the next one in the list: the back fence is used. -/
theorem Tiled.next_free {m : σ} {base len b : Addr} {l r : List Addr}
    (h : Tiled m base len (l ++ b :: r)) (hu : used m (next m b) = false) :
    ∃ r', r = next m b :: r' := by
  obtain ⟨-, -, -, B, hB⟩ := h.around
  cases r with
  | nil =>
    rw [← (List.cons.inj hB).1, h.back.1] at hu; cases hu
  | cons q r => exact ⟨r, by rw [← (List.cons.inj hB).1]⟩

/-- A real block's free `prev` is the one before it in the list: the front fence is used. -/
theorem Tiled.prev_free {m : σ} {base len b : Addr} {l r : List Addr}
    (h : Tiled m base len (l ++ b :: r)) (hu : used m (prev m b) = false) :
    ∃ l', l = l' ++ [prev m b] := by
  obtain ⟨⟨A, hA⟩, -⟩ := h.around
  cases A with
  | nil =>
    rw [← (List.cons.inj hA).1, h.front.2.1] at hu; cases hu
  | cons q A => exact ⟨A, (List.cons.inj hA).2⟩

/-- The real blocks of a list of arenas, one of them singled out. -/
theorem real_mid {L R : List Arena} {base len c : Addr} {xs : List Addr} :
    Real (L ++ ⟨base, len, xs⟩ :: R) c ↔ c ∈ xs ∨ ∃ a, (a ∈ L ∨ a ∈ R) ∧ c ∈ a.blocks := by
  unfold Real
  constructor
  · rintro ⟨a, ha, hc⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact .inr ⟨a, .inl ha, hc⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact .inl hc
      · exact .inr ⟨a, .inr ha, hc⟩
  · rintro (hc | ⟨a, ha | ha, hc⟩)
    · exact ⟨⟨base, len, xs⟩, by simp, hc⟩
    · exact ⟨a, by simp [ha], hc⟩
    · exact ⟨a, by simp [ha], hc⟩

/-- **Taking a block out of an arena's list takes that block alone out of the real blocks.** -/
theorem Layout.real_erase {m : σ} {L R : List Arena} {base len t : Addr} {l r : List Addr}
    (h : Layout m (L ++ ⟨base, len, l ++ t :: r⟩ :: R)) (c : Addr) :
    Real (L ++ ⟨base, len, l ++ r⟩ :: R) c ↔
      Real (L ++ ⟨base, len, l ++ t :: r⟩ :: R) c ∧ c ≠ t := by
  have ht : Tiled m base len (l ++ t :: r) := h.tiled ⟨base, len, _⟩ (by simp)
  have hs : (l ++ t :: r).Pairwise (· < ·) :=
    (List.pairwise_cons.1 (List.pairwise_append.1 ht.sorted).1).2.imp fun h => by
      dsimp only [Addr] at *; omega
  rw [List.pairwise_append, List.pairwise_cons] at hs
  have hin : c ∈ l ++ r → c ≠ t := by
    rintro hc rfl
    rcases List.mem_append.1 hc with hc | hc
    · exact Nat.lt_irrefl _ (hs.2.2 c hc c List.mem_cons_self)
    · exact Nat.lt_irrefl _ (hs.2.1.1 c hc)
  have hout : ∀ a, (a ∈ L ∨ a ∈ R) → t ∉ a.blocks := fun a ha hta => by
    have hd := h.disjoint
    rw [List.map_append, List.map_cons, List.pairwise_append, List.pairwise_cons] at hd
    have hd' : ArenaDisjoint a.span (base, len) := by
      rcases ha with ha | ha
      · exact hd.2.2 _ (List.mem_map_of_mem ha) _ List.mem_cons_self
      · exact arenaDisjoint_symm (hd.2.1.1 _ (List.mem_map_of_mem ha))
    have h1 := ht.bounds t (by simp)
    have h2 := (h.tiled a (by rcases ha with ha | ha <;> simp [ha])).bounds t (by simp [hta])
    unfold ArenaDisjoint Arena.span at hd'
    dsimp only [Addr] at *; omega
  rw [real_mid, real_mid]
  constructor
  · rintro (hc | ⟨a, ha, hc⟩)
    · refine ⟨.inl ?_, hin hc⟩
      rcases List.mem_append.1 hc with hc | hc <;> simp [hc]
    · exact ⟨.inr ⟨a, ha, hc⟩, fun e => hout a ha (e ▸ hc)⟩
  · rintro ⟨hc | hc, hne⟩
    · refine .inl ?_
      simpa [hne] using hc
    · exact .inr hc

/-- **A block in hand between two used neighbours** leaves no two free neighbours: it can be
attached. -/
theorem Coalesced.of_used {m : σ} {as : List Arena} {c : Addr} (h : Layout m as)
    (hc : Coalesced m as [c]) (hn : used m (next m c) = true) (hp : used m (prev m c) = true) :
    Coalesced m as [] := by
  intro b hb h1 h2
  rcases hc b hb h1 h2 with e | e
  · rw [List.mem_singleton.1 e, hn] at h2; cases h2
  · obtain ⟨a, ha, hb⟩ := hb
    obtain ⟨l, r, e'⟩ := List.append_of_mem hb
    have ht := h.tiled a ha
    rw [e'] at ht
    obtain ⟨-, -, this, -⟩ := ht.around
    rw [List.mem_singleton.1 e] at this
    rw [this, h1] at hp; cases hp

/-! ## Used blocks survive -/

/-- **Every used block survives** from `m` and `as` to `m'` and `as'`: it is still a real block,
used, of the same size, with the same words in its payload. -/
def UsedKept (m : σ) (as : List Arena) (m' : σ) (as' : List Arena) : Prop :=
  ∀ b, Real as b → used m b = true → Real as' b ∧ used m' b = true ∧ size m' b = size m b ∧
    ∀ w, b + 16 ≤ w → w < b + 16 + (size m b).toNat → rd m' w = rd m w

/-- What `attach` and `detach` keep is enough for `UsedKept`. -/
theorem UsedKept.of_keeps {m m' : σ} {as : List Arena} {ps : List Addr}
    (hh : KeepsHeaders m m' as) (hu : KeepsPayloads m m' as ps)
    (hf : ∀ b ∈ ps, used m b = false) : UsedKept m as m' as := fun b hb h1 =>
  have hs := hh.fields hb.header
  ⟨hb, hs.used.trans h1, hs.size, hu b hb fun hm => by rw [hf b hm] at h1; cases h1⟩

/-- Nothing changed. -/
theorem UsedKept.refl (m : σ) (as : List Arena) : UsedKept m as m as :=
  fun _ hb h => ⟨hb, h, rfl, fun _ _ _ => rfl⟩

/-- One step after another. -/
theorem UsedKept.trans {m₁ m₂ m₃ : σ} {as₁ as₂ as₃ : List Arena}
    (h : UsedKept m₁ as₁ m₂ as₂) (h' : UsedKept m₂ as₂ m₃ as₃) : UsedKept m₁ as₁ m₃ as₃ := by
  intro b hb h1
  obtain ⟨r2, u2, s2, w2⟩ := h b hb h1
  obtain ⟨r3, u3, s3, w3⟩ := h' b r2 u2
  exact ⟨r3, u3, s3.trans s2, fun w h3 h4 => (w3 w h3 (s2.symm ▸ h4)).trans (w2 w h3 h4)⟩

/-! ## `merge` -/

/-- What `merge` of `t` leaves of the header `c`: all but the `prev` of `t`'s `next`, and the size
(so the `next`) of `t`'s `prev`. -/
structure MergeKeeps (m m' : σ) (t c : Addr) : Prop where
  /-- Its predecessor, unless it follows `t`. -/
  prev : c ≠ next m t → prev m' c = prev m c
  /-- Its flag. -/
  used : used m' c = used m c
  /-- Its size, unless it precedes `t`. -/
  size : c ≠ Mem.prev m t → size m' c = size m c
  /-- Its successor, unless it precedes `t`. -/
  next : c ≠ Mem.prev m t → next m' c = next m c

/-- **`merge` keeps the invariant**: a block `t` that is in no store (used, or in hand) is absorbed
by the block before it, `p`, which must be used or in hand (`merge_inv_needs_prev`): a stored `p`
would stay where its old size put it. That `t` is in no store is needed
(`merge_inv_needs_unstored`). `t` is in hand no more; `p` reaches `t`'s old `next` and keeps its
flag. The other headers are as `MergeKeeps` says, and no word of a real block's payload changes,
`t`'s included. -/
theorem merge_inv [LawfulWordMem σ] {s : State σ} {L R : List Arena} {base len t : Addr}
    {l r xs hand : List Addr}
    (h : Inv s (L ++ ⟨base, len, l ++ t :: r⟩ :: R) xs hand)
    (htu : used s.m t = true ∨ t ∈ hand)
    (hp : used s.m (prev s.m t) = true ∨ prev s.m t ∈ hand) :
    ∃ m', merge t s = some ((), { s with m := m', log := s.log ++ [.merge t] }) ∧
      Inv { s with m := m', log := s.log ++ [.merge t] } (L ++ ⟨base, len, l ++ r⟩ :: R) xs
        (hand.erase t) ∧
      (next m' (prev s.m t) = next s.m t ∧ used m' (prev s.m t) = used s.m (prev s.m t)) ∧
      (∀ c, Header (L ++ ⟨base, len, l ++ t :: r⟩ :: R) c → MergeKeeps s.m m' t c) ∧
      ∀ b, Real (L ++ ⟨base, len, l ++ t :: r⟩ :: R) b → ∀ w, b + 16 ≤ w →
        w < b + 16 + (size s.m b).toNat → rd m' w = rd s.m w := by
  have hL := h.layout
  have ht : Tiled s.m base len (l ++ t :: r) := hL.tiled ⟨base, len, _⟩ (by simp)
  have htr : Real (L ++ ⟨base, len, l ++ t :: r⟩ :: R) t := real_mid.2 (.inl (by simp))
  obtain ⟨m', hrun, hL', ⟨hsp, hup⟩, -⟩ := merge_layout hL
  have hm' : m' = unlink s.m t := by
    rw [merge_run] at hrun
    exact (congrArg (fun o => o.map fun x => x.2.m) hrun |> Option.some.inj).symm
  obtain ⟨-, hnp, hpn, -⟩ := ht.around
  have hP := hL.prev_header htr
  have hN := hL.next_header htr
  have aP := hL.header_bounds hP
  have aN := hL.header_bounds hN
  have fr : ∀ a : Addr, a ≠ next s.m t → a ≠ prev s.m t + 8 → rd m' a = rd s.m a := by
    intro a h1 h2; rw [hm']; exact unlink_frame s.m t h1 h2
  have hnext : next m' (prev s.m t) = next s.m t := by
    have e := hnp
    rw [next_eq] at e ⊢
    rw [hsp, next_eq]; dsimp only [Addr] at *; omega
  have hfld : ∀ c, Header (L ++ ⟨base, len, l ++ t :: r⟩ :: R) c → MergeKeeps s.m m' t c := by
    intro c hc
    have aC := hL.header_bounds hc
    have h8 : c ≠ prev s.m t → size m' c = size s.m c ∧ used m' c = used s.m c ∧
        next m' c = next s.m c := fun hne => hdr_of_rd.2 (fr _
      (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega))
    refine ⟨fun hne => hdr_of_rd.1 (fr c hne (by dsimp only [Addr] at *; omega)), ?_,
      fun hne => (h8 hne).1, fun hne => (h8 hne).2.2⟩
    by_cases e : c = prev s.m t
    · rw [e]; exact hup
    · exact (h8 e).2.1
  have hpay : ∀ b, Real (L ++ ⟨base, len, l ++ t :: r⟩ :: R) b → ∀ w, b + 16 ≤ w →
        w < b + 16 + (size s.m b).toNat → rd m' w = rd s.m w := by
    intro b hb w h1 h2
    have c1 := hL.clear hb hN
    have c2 := hL.clear hb hP
    have aB := hL.header_bounds hb.header
    exact fr w (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
  have hdis := h.distinct
  have hnst : ∀ b, b ∈ s.indexed.map headerOf ∨ b ∈ xs.map headerOf → b ≠ prev s.m t := by
    rintro b hb rfl
    have hbf : prev s.m t ∈ held s xs hand := by
      unfold held; simp only [List.mem_append]
      rcases hb with hb | hb
      · exact .inl (.inl (.inr hb))
      · exact .inl (.inr hb)
    rcases hp with hp | hp
    · rw [(h.free hbf).2] at hp; cases hp
    · have := hdis.2.2 _ hp
      exact hb.elim this.2.1 this.2.2
  refine ⟨m', hrun, ?_, ⟨hnext, hup⟩, hfld, hpay⟩
  have hheld : ∀ b, b ∈ held s xs (hand.erase t) ↔ b ∈ held s xs hand ∧ b ≠ t := by
    intro b
    by_cases hth : t ∈ hand
    · have hpm : (held s xs hand).Perm (t :: held s xs (hand.erase t)) :=
        List.perm_iff_count.2 fun a => by
          have := (List.perm_cons_erase hth).count_eq a
          simp only [count_held, List.count_cons] at this ⊢; omega
      have hnt := (List.nodup_cons.1 (hpm.nodup_iff.1 h.once)).1
      rw [hpm.mem_iff]
      constructor
      · exact fun hb => ⟨List.mem_cons_of_mem _ hb, fun e => hnt (e ▸ hb)⟩
      · rintro ⟨hb, hne⟩
        exact (List.mem_cons.1 hb).resolve_left hne
    · rw [List.erase_of_not_mem hth]
      refine ⟨fun hb => ⟨hb, fun e => ?_⟩, And.left⟩
      have hut := htu.resolve_right hth
      rw [e] at hb
      rw [(h.free hb).2] at hut; cases hut
  constructor
  · exact hL'
  · exact h.counted.edit rfl
  · obtain ⟨tr, g, hF⟩ := h.tree
    have key : ∀ a ∈ s.indexed, ∀ w, a ≤ w → w < a + 40 → rd m' w = rd s.m w := by
      intro a ha w h1 h2
      have h3 := h.indexed_block ha
      have h4 := hL.real_size (h.free_stored h3.2).1
      have h5 := h3.1
      rw [mem_eq] at h5
      exact hpay _ (h.free_stored h3.2).1 w (by dsimp only [Addr] at *; omega)
        (by dsimp only [Addr] at *; omega)
    refine ⟨tr, g, hF.frame (fun a ha w h1 h2 => ?_) fun a ha => ?_⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      · unfold treeHead at h2
        exact fr w (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
      · exact key a ha w h1 h2
    · have h3 := h.indexed_block ha
      have h4 := hL.header_bounds (h.free_stored h3.2).1.header
      have h5 := h3.1
      have h6 := hnst _ (.inl (List.mem_map_of_mem ha))
      rw [mem_eq] at h5
      exact fr _ (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
  · refine h.list.frame fun x hx => ?_
    rcases List.mem_cons.1 hx with rfl | hx
    · unfold listHead
      exact ⟨fr _ (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega),
        fr _ (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)⟩
    · have h3 := h.listed_block hx
      have h4 := hL.real_size (h.free_stored h3.2).1
      have h5 := h3.1
      rw [mem_eq] at h5
      exact ⟨hpay _ (h.free_stored h3.2).1 _ (by dsimp only [Addr] at *; omega)
        (by dsimp only [Addr] at *; omega), hpay _ (h.free_stored h3.2).1 _
        (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)⟩
  · intro b
    show b ∈ held s xs (hand.erase t) ↔ _
    rw [hheld, h.stored, hL.real_erase, and_right_comm]
    exact and_congr_right fun hb => by rw [(hfld b hb.1.header).used]
  · exact h.once.sublist (List.erase_sublist.append_left _)
  · intro n hn
    have h3 := h.indexed_block hn
    show _ < size m' _
    rw [(hfld _ (h.free_stored h3.2).1.header).size (hnst _ (.inl (List.mem_map_of_mem hn)))]
    exact h.large n hn
  · intro n hn
    have h3 := h.listed_block hn
    show size m' _ ≤ _
    rw [(hfld _ (h.free_stored h3.2).1.header).size (hnst _ (.inr (List.mem_map_of_mem hn)))]
    exact h.small n hn
  · intro b hb h1 h2
    obtain ⟨hb, hne⟩ := (hL.real_erase b).1 hb
    have f := hfld b hb.header
    change used m' b = false at h1
    change used m' (next m' b) = false at h2
    show b ∈ hand.erase t ∨ next m' b ∈ hand.erase t
    by_cases e : b = prev s.m t
    · refine .inl ?_
      rcases hp with hp | hp
      · rw [f.used, e, hp] at h1; cases h1
      · exact (List.mem_erase_of_ne hne).2 (e ▸ hp)
    · rw [f.next e] at h2 ⊢
      rw [(hfld _ (hL.next_header hb)).used] at h2
      have hnt : next s.m b ≠ t := fun e' => e (by
        obtain ⟨a, ha, hba⟩ := hb
        obtain ⟨l', r', e''⟩ := List.append_of_mem hba
        have hta := hL.tiled a ha
        rw [e''] at hta
        obtain ⟨-, -, this, -⟩ := hta.around
        rw [e'] at this; exact this.symm)
      exact (h.coalesced b hb (f.used ▸ h1) h2).imp (List.mem_erase_of_ne hne).2
        (List.mem_erase_of_ne hnt).2

/-! ## `coalesce_block` -/

/-- `coalesce_block` runs as its two halves do: the next neighbour's, then the previous one's. -/
theorem coalesceBlock_run {s s₁ s₂ : State σ} {fuel : Nat} {b c : Addr}
    (h1 : (used s.m (next s.m b) = true ∧ s₁ = s) ∨ (used s.m (next s.m b) = false ∧
      ∃ d, detach fuel (next s.m b) s = some ((), d) ∧ merge (next s.m b) d = some ((), s₁)))
    (h2 : (used s₁.m (prev s₁.m b) = true ∧ s₂ = s₁ ∧ c = b) ∨
      (used s₁.m (prev s₁.m b) = false ∧ c = prev s₁.m b ∧
        ∃ d, detach fuel (prev s₁.m b) s₁ = some ((), d) ∧ merge b d = some ((), s₂))) :
    coalesceBlock fuel b s = some (c, s₂) := by
  unfold coalesceBlock
  rcases h1 with ⟨u1, rfl⟩ | ⟨u1, d1, e1, e2⟩ <;>
    rcases h2 with ⟨u2, rfl, rfl⟩ | ⟨u2, rfl, d2, e3, e4⟩
  · simp [bind, StateT.bind, getMem, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
      u1, u2]
  · simp [bind, StateT.bind, getMem, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
      u1, u2, e3, e4]
  · simp [bind, StateT.bind, getMem, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
      u1, u2, e1, e2]
  · simp [bind, StateT.bind, getMem, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
      u1, u2, e1, e2, e3, e4]

/-- The block before `b`, if it is free. -/
def prevFree (m : σ) (b : Addr) : List Addr := if used m (prev m b) then [] else [prev m b]

/-- The block after `b`, if it is free. -/
def nextFree (m : σ) (b : Addr) : List Addr := if used m (next m b) then [] else [next m b]

/-- **The first half of `coalesce_block`**: a free next neighbour is detached and merged into `b`,
which is then followed by a used header. Nothing before `b` changes but its stores' links: each
header there keeps its flag, size and `prev`, and is cached if and only if it was; and no block is
new. -/
theorem absorb_next [LawfulWordMem σ] {s : State σ} {L R : List Arena} {base len b : Addr}
    {l r xs : List Addr}
    {fuel : Nat} (h : Inv s (L ++ ⟨base, len, l ++ b :: (nextFree s.m b ++ r)⟩ :: R) xs [b])
    (hf : s.indexed.length ≤ fuel) :
    ∃ s₁ xs₁, ((used s.m (next s.m b) = true ∧ s₁ = s) ∨ (used s.m (next s.m b) = false ∧
      ∃ d, detach fuel (next s.m b) s = some ((), d) ∧
        merge (next s.m b) d = some ((), s₁))) ∧
      Inv s₁ (L ++ ⟨base, len, l ++ b :: r⟩ :: R) xs₁ [b] ∧
      used s₁.m (next s₁.m b) = true ∧
      next s₁.m b = (if used s.m (next s.m b) then next s.m b else next s.m (next s.m b)) ∧
      prev s₁.m b = prev s.m b ∧
      (∀ c, Header (L ++ ⟨base, len, l ++ b :: (nextFree s.m b ++ r)⟩ :: R) c →
        used s₁.m c = used s.m c ∧ (c < b → size s₁.m c = size s.m c ∧ prev s₁.m c = prev s.m c)) ∧
      (∀ c, Real (L ++ ⟨base, len, l ++ b :: r⟩ :: R) c →
        Real (L ++ ⟨base, len, l ++ b :: (nextFree s.m b ++ r)⟩ :: R) c) ∧
      (∀ c, c < b → (s₁.mr = some c ↔ s.mr = some c)) ∧
      s₁.indexed.length ≤ s.indexed.length ∧
      UsedKept s.m (L ++ ⟨base, len, l ++ b :: (nextFree s.m b ++ r)⟩ :: R)
        s₁.m (L ++ ⟨base, len, l ++ b :: r⟩ :: R) ∧
      ∃ es, s₁.log = s.log ++ es ∧
        ((used s.m (next s.m b) = true ∧ es = []) ∨ (used s.m (next s.m b) = false ∧
          ∃ e, Detached s (next s.m b) e ∧ es = [e, .merge (next s.m b)])) := by
  cases hu : used s.m (next s.m b) with
  | true =>
    have hnf : nextFree s.m b = [] := by simp [nextFree, hu]
    rw [hnf, List.nil_append] at h
    rw [hnf, List.nil_append]
    exact ⟨s, xs, .inl ⟨rfl, rfl⟩, h, hu, by simp, rfl, fun _ _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩,
      fun _ => id, fun _ _ => Iff.rfl, Nat.le_refl _, .refl _ _, [], by simp, .inl ⟨rfl, rfl⟩⟩
  | false =>
    have hnf : nextFree s.m b = [next s.m b] := by simp [nextFree, hu]
    rw [hnf, List.singleton_append] at h
    rw [hnf, List.singleton_append]
    generalize hn : next s.m b = n at *
    have hL := h.layout
    have ht : Tiled s.m base len (l ++ b :: n :: r) := hL.tiled ⟨base, len, _⟩ (by simp)
    have hbr : Real (L ++ ⟨base, len, l ++ b :: n :: r⟩ :: R) b := real_mid.2 (.inl (by simp))
    have hnr : Real (L ++ ⟨base, len, l ++ b :: n :: r⟩ :: R) n := real_mid.2 (.inl (by simp))
    have hbn : b < n := by
      have := next_eq s.m b
      rw [hn] at this; dsimp only [Addr] at *; omega
    have hnn : n < next s.m n := by rw [next_eq]; dsimp only [Addr] at *; omega
    have hpn : prev s.m n = b := by
      obtain ⟨-, -, e, -⟩ := ht.around
      rwa [hn] at e
    have hst : n ∈ held s xs [] := by
      have := (h.stored n).2 ⟨hnr, hu⟩
      simp only [held, List.mem_append, List.mem_singleton, List.append_nil] at this ⊢
      exact this.resolve_right fun e => by rw [e] at hbn; exact Nat.lt_irrefl _ hbn
    have hunn : used s.m (next s.m n) = true := by
      cases hu2 : used s.m (next s.m n) with
      | true => rfl
      | false =>
        rcases h.coalesced n hnr hu hu2 with e | e <;> rw [List.mem_singleton] at e <;>
          (dsimp only [Addr] at *; omega)
    obtain ⟨d, xs₁, e, hd, hI, hmr, hlen, hkh, hku, hDe, hlog, -⟩ := detach_spec h hst hf
    have fb := hkh.fields hbr.header
    have fn := hkh.fields hnr.header
    have hI' : Inv d (L ++ ⟨base, len, (l ++ [b]) ++ n :: r⟩ :: R) xs₁ (n :: [b]) := by
      simpa using hI
    obtain ⟨m', hm, hIm, hnx, hfl, hpay⟩ := merge_inv hI' (.inr List.mem_cons_self)
      (.inr (by rw [fn.prev, hpn]; simp))
    simp only [List.append_assoc, List.singleton_append] at hIm hfl hpay
    rw [List.erase_cons_head] at hIm
    rw [fn.prev, hpn, fn.next] at hnx
    have hpd : prev d.m n = b := fn.prev.trans hpn
    have hnd : next d.m n = next s.m n := fn.next
    refine ⟨_, xs₁, .inr ⟨rfl, d, hd, hm⟩, hIm, ?_, ?_, ?_, fun c hc => ?_, fun c hc => ?_,
      fun c hc => ?_, hlen,
      (UsedKept.of_keeps hkh hku fun b hb => (h.free_stored hb).2).trans fun c hc huc => ?_,
      [e, .merge n], ?_,
      .inr ⟨rfl, e, hDe, rfl⟩⟩
    · show used m' (next m' b) = true
      rw [hnx.1, (hfl _ (hL.next_header hnr)).used, (hkh.fields (hL.next_header hnr)).used, hunn]
    · simpa using hnx.1
    · show prev m' b = _
      rw [(hfl b hbr.header).prev (by rw [hnd]; dsimp only [Addr] at *; omega), fb.prev]
    · have f1 := hfl c hc
      have f2 := hkh.fields hc
      refine ⟨f1.used.trans f2.used, fun hlt => ⟨?_, ?_⟩⟩
      · exact (f1.size (by rw [hpd]; dsimp only [Addr] at *; omega)).trans f2.size
      · exact (f1.prev (by rw [hnd]; dsimp only [Addr] at *; omega)).trans f2.prev
    · have := ((hI'.layout.real_erase c).1 (by simpa using hc)).1
      simpa using this
    · show d.mr = _ ↔ _
      rw [hmr]
      exact and_iff_left (by dsimp only [Addr] at *; omega)
    · have hne : c ≠ n := fun e => by
        rw [e, fn.used, hu] at huc; cases huc
      have hne' : c ≠ b := fun e => by
        rw [e, (hI.free (b := b) (by simp [held])).2] at huc; cases huc
      refine ⟨?_, (hfl c hc.header).used.trans huc, (hfl c hc.header).size (hpd ▸ hne'), hpay c hc⟩
      have := (hI'.layout.real_erase c).2 ⟨by simpa using hc, hne⟩
      simpa using this
    · show d.log ++ _ = _
      rw [hlog]; simp

/-- **Theorem 5, `coalesce_block`.** With `b` alone in hand, `coalesce_block(b)` succeeds and
returns the free block `c` that replaces, in its arena's list, `b` and its free neighbours: it
starts where they start (`b`, or its free `prev`) and ends where they end. Both neighbours of `c`
are used, so the run is maximal, and no two free neighbours are left. `c` is the only block in
hand. Every used block survives with its payload, and no block is new or changes its flag. The
events are, for the next neighbour and then for the previous one, its `detach` and a `merge`, of the
next neighbour and then of `b`. The fuel is the number of indexed nodes. That a free neighbour is in
a store is needed (`coalesceBlock_spec_needs_stored`). -/
theorem coalesceBlock_spec [LawfulWordMem σ] {s : State σ} {as : List Arena} {xs : List Addr}
    {b : Addr}
    {fuel : Nat} (h : Inv s as xs [b]) (hf : s.indexed.length ≤ fuel) :
    ∃ s' xs' c L R base len l r,
      coalesceBlock fuel b s = some (c, s') ∧
      as = L ++ ⟨base, len, l ++ (prevFree s.m b ++ b :: nextFree s.m b) ++ r⟩ :: R ∧
      c = (if used s.m (prev s.m b) then b else prev s.m b) ∧
      next s'.m c = (if used s.m (next s.m b) then next s.m b else next s.m (next s.m b)) ∧
      Inv s' (L ++ ⟨base, len, l ++ c :: r⟩ :: R) xs' [c] ∧
      used s'.m (prev s'.m c) = true ∧ used s'.m (next s'.m c) = true ∧
      Coalesced s'.m (L ++ ⟨base, len, l ++ c :: r⟩ :: R) [] ∧
      s'.indexed.length ≤ s.indexed.length ∧
      UsedKept s.m as s'.m (L ++ ⟨base, len, l ++ c :: r⟩ :: R) ∧
      (∀ x, Real (L ++ ⟨base, len, l ++ c :: r⟩ :: R) x →
        Real as x ∧ used s'.m x = used s.m x) ∧
      ∃ e₁ e₂, (used s.m (next s.m b) = false → Detached s (next s.m b) e₁) ∧
        (used s.m (prev s.m b) = false → Detached s (prev s.m b) e₂) ∧
        s'.log = s.log ++
          (if used s.m (next s.m b) then [] else [e₁, .merge (next s.m b)]) ++
          (if used s.m (prev s.m b) then [] else [e₂, .merge b]) := by
  obtain ⟨⟨⟨base, len, zs⟩, ha, hb⟩, hub⟩ := h.free (b := b) (by simp [held])
  obtain ⟨L, R, rfl⟩ := List.append_of_mem ha
  obtain ⟨l, r₀, rfl⟩ := List.append_of_mem (show b ∈ zs from hb)
  have ht : Tiled s.m base len (l ++ b :: r₀) := h.layout.tiled ⟨base, len, _⟩ (by simp)
  obtain ⟨r, rfl⟩ : ∃ r, r₀ = nextFree s.m b ++ r := by
    unfold nextFree
    cases hu : used s.m (next s.m b) with
    | true => exact ⟨r₀, by simp⟩
    | false =>
      obtain ⟨r, e⟩ := ht.next_free hu
      exact ⟨r, by simpa using e⟩
  have hbr : Real (L ++ ⟨base, len, l ++ b :: (nextFree s.m b ++ r)⟩ :: R) b :=
    real_mid.2 (.inl (by simp))
  have hPh := h.layout.prev_header hbr
  have hPlt : prev s.m b < b := by
    have := ht.prev_bound (x := b) (by simp); dsimp only [Addr] at *; omega
  obtain ⟨s₁, xs₁, run1, hI, hun, hnx, hpv, hhd, hre, hmr, hlen, huk, es, hlog, hes⟩ :=
    absorb_next h hf
  obtain ⟨hup, hkp⟩ := hhd _ hPh
  obtain ⟨e₁, he₁, hes'⟩ : ∃ e₁, (used s.m (next s.m b) = false → Detached s (next s.m b) e₁) ∧
      es = if used s.m (next s.m b) then [] else [e₁, .merge (next s.m b)] := by
    rcases hes with ⟨hu, rfl⟩ | ⟨hu, e, hD, rfl⟩
    · exact ⟨.mr none, fun h => (by rw [hu] at h; cases h), by rw [hu]; rfl⟩
    · exact ⟨e, fun _ => hD, by rw [hu]; rfl⟩
  cases hu : used s.m (prev s.m b) with
  | true =>
    have hpu : used s₁.m (prev s₁.m b) = true := by rw [hpv, hup, hu]
    refine ⟨s₁, xs₁, b, L, R, base, len, l, r,
      coalesceBlock_run run1 (.inl ⟨by rw [hpv, hup, hu], rfl, rfl⟩), by simp [prevFree, hu],
      by simp, hnx, hI, hpu, hun,
      hI.coalesced.of_used hI.layout hun hpu, hlen, huk,
      fun x hx => ⟨hre x hx, (hhd x (hre x hx).header).1⟩, e₁, .mr none, he₁,
      fun h => (by cases h), by rw [hlog, hes']; simp⟩
  | false =>
    obtain ⟨l', rfl⟩ := ht.prev_free hu
    generalize hp : prev s.m b = p at *
    have hL := hI.layout
    have hpr : Real (L ++ ⟨base, len, (l' ++ [p]) ++ b :: r⟩ :: R) p := real_mid.2 (.inl (by simp))
    have hbr' : Real (L ++ ⟨base, len, (l' ++ [p]) ++ b :: r⟩ :: R) b :=
      real_mid.2 (.inl (by simp))
    have hpr0 := h.layout.real_of_unused hPh hu
    have ht0 : Tiled s.m base len (l' ++ p :: (b :: (nextFree s.m b ++ r))) := by simpa using ht
    have hpplt : prev s.m p < p := by
      have := ht0.prev_bound (x := p) (by simp); dsimp only [Addr] at *; omega
    obtain ⟨-, hppb, -⟩ := ht0.around
    have hPP := h.layout.prev_header hpr0
    have hupp : used s.m (prev s.m p) = true := by
      cases hu2 : used s.m (prev s.m p) with
      | true => rfl
      | false =>
        rcases h.coalesced _ (h.layout.real_of_unused hPP hu2) hu2 (by rw [hppb]; exact hu) with
          e | e <;> rw [List.mem_singleton] at e <;> (dsimp only [Addr] at *; omega)
    have hst : p ∈ held s₁ xs₁ [] := by
      have := (hI.stored p).2 ⟨hpr, hup.trans hu⟩
      simp only [held, List.mem_append, List.mem_singleton, List.append_nil] at this ⊢
      exact this.resolve_right fun e => by rw [e] at hPlt; exact Nat.lt_irrefl _ hPlt
    obtain ⟨d, xs₂, e, hd, hI2, -, hlen2, hkh, hku, hDe, hlog2, -⟩ :=
      detach_spec hI hst (Nat.le_trans hlen hf)
    have fb := hkh.fields hbr'.header
    have fp := hkh.fields hpr.header
    have hpd : prev d.m b = p := fb.prev.trans hpv
    obtain ⟨m', hm, hIm, hnx2, hfl, hpay⟩ := merge_inv hI2 (.inr (by simp))
      (.inr (by rw [hpd]; simp))
    have her : [p, b].erase b = [p] := by simp [Nat.ne_of_lt hPlt]
    simp only [List.append_assoc, List.singleton_append] at hIm
    rw [her] at hIm
    rw [hpd] at hnx2
    have hbp : p < next d.m b := by
      rw [next_eq]; dsimp only [Addr] at *; omega
    have hDe' : Detached s p e := by
      have hsz := (hkp hPlt).1
      cases hDe with
      | cached h => exact .cached ((hmr p hPlt).1 h)
      | tree h1 h2 h3 h4 => exact hsz ▸ .tree (fun e => h1 ((hmr p hPlt).2 e)) (hsz ▸ h2) h3 h4
      | list h1 h2 => exact hsz ▸ .list (fun e => h1 ((hmr p hPlt).2 e)) (hsz ▸ h2)
    have hNh := hL.next_header hbr'
    have hPPs : prev s₁.m p = prev s.m p := (hkp hPlt).2
    have hPP1 := hL.prev_header hpr
    have hpu : used m' (prev m' p) = true := by
      rw [(hfl p hpr.header).prev (by dsimp only [Addr] at *; omega), fp.prev, (hfl _ hPP1).used,
        (hkh.fields hPP1).used, hPPs, (hhd _ hPP).1, hupp]
    have hnu : used m' (next m' p) = true := by
      rw [hnx2.1, fb.next, (hfl _ hNh).used, (hkh.fields hNh).used, hun]
    refine ⟨_, xs₂, p, L, R, base, len, l', r,
      coalesceBlock_run run1 (.inr ⟨by rw [hpv, hup, hu], hpv.symm, d, hpv ▸ hd, hm⟩),
      by simp [prevFree, hu, hp], by simp, (hnx2.1.trans fb.next).trans hnx, hIm, hpu, hnu,
      hIm.coalesced.of_used hIm.layout hnu hpu, Nat.le_trans hlen2 hlen,
      huk.trans ((UsedKept.of_keeps hkh hku fun b hb => (hI.free_stored hb).2).trans
        fun c hc huc => ?_), fun x hx => ?_, e₁, e, he₁, fun _ => hDe', ?_⟩
    · have hne : c ≠ b := fun e => by
        rw [e, (hI2.free (b := b) (by simp [held])).2] at huc; cases huc
      have hne' : c ≠ p := fun e => by
        rw [e, (hI2.free (b := p) (by simp [held])).2] at huc; cases huc
      refine ⟨?_, (hfl c hc.header).used.trans huc, (hfl c hc.header).size (hpd ▸ hne'), hpay c hc⟩
      have := (hI2.layout.real_erase c).2 ⟨hc, hne⟩
      simpa using this
    · have h1 := ((hI2.layout.real_erase x).1 (by simpa using hx)).1
      have h2 := hre x h1
      exact ⟨h2, (hfl x h1.header).used.trans ((hkh.fields h1.header).used.trans
        (hhd x h2.header).1)⟩
    · show d.log ++ _ = _
      rw [hlog2, hlog, hes']; simp

/-! ## Each condition is needed -/

/-- The sentinel's `prev`, unless null or the sentinel, is an element of the list. The memory alone
thus shows that an address is listed, in whichever list the memory holds. For the `_needs_`
theorems below. -/
theorem ListRing.last_mem {m : σ} {xs : List Addr} (h : ListRing m xs)
    (h0 : linkPrev m listHead ≠ null) (h1 : linkPrev m listHead ≠ listHead) :
    linkPrev m listHead ∈ xs := by
  rcases h.ring with ⟨-, e⟩ | hr
  · exact absurd e h0
  · exact (List.mem_cons.1 (Ring.last_mem hr)).resolve_left h1

/-- A list whose sentinel's `prev` is null is empty. For the `_needs_` theorems below. -/
theorem ListRing.nil_of_fresh {m : σ} {xs : List Addr}
    (h : ListRing m xs) (h0 : linkPrev m listHead = null) : xs = [] := by
  rcases h.ring with ⟨e, -⟩ | hr
  · exact e
  · rcases List.mem_cons.1 (Ring.last_mem hr) with e | e <;> rw [h0] at e
    · cases e
    · have := (h.arena _ e).1; unfold null at this; dsimp only [Addr] at *; omega

/-- The parts of `Inv` about the stores, on the list `bs` of real blocks. For `Checks`. -/
private def StoresCheck (s : State Mem) (bs xs hand : List Addr) : Prop :=
  (∀ b ∈ held s xs hand, b ∈ bs ∧ used s.m b = false) ∧
    (∀ b ∈ bs, used s.m b = false → b ∈ held s xs hand) ∧ (held s xs hand).Nodup ∧
    (∀ x ∈ xs, size s.m (headerOf x) ≤ MAX_SMALL_ALLOCATION) ∧
    ∀ b ∈ bs, used s.m b = false → used s.m (next s.m b) = false →
      b ∈ hand ∨ next s.m b ∈ hand

/-- `StoresCheck` is decidable, conjunct by conjunct. -/
private instance (s : State Mem) (bs xs hand : List Addr) :
    Decidable (StoresCheck s bs xs hand) := by
  unfold StoresCheck
  exact @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
    (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance inferInstance)))

/-- `Inv` when no block is indexed, in a form the kernel decides: it gives `Inv` (`Checks.inv`).
Used by the `_needs_` theorems below and by `Mem/Search.lean`'s. -/
def Checks (s : State Mem) (as : List Arena) (xs hand : List Addr) : Prop :=
  (Layout s.m as ∧ Counted s as) ∧
    (s.indexed = [] ∧ toAddr (rd s.m (childAddr treeHead .right)) = null) ∧ ListRing s.m xs ∧
    StoresCheck s (as.flatMap Arena.blocks) xs hand

/-- `Checks` is decidable. -/
instance (s : State Mem) (as : List Arena) (xs hand : List Addr) :
    Decidable (Checks s as xs hand) := by unfold Checks; infer_instance

/-- The real blocks, as one list. -/
theorem real_iff {as : List Arena} {b : Addr} :
    Real as b ↔ b ∈ as.flatMap Arena.blocks := by
  unfold Real; rw [List.mem_flatMap]

/-- `Checks` gives the invariant. -/
theorem Checks.inv {s : State Mem} {as : List Arena} {xs hand : List Addr}
    (h : Checks s as xs hand) : Inv s as xs hand := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1, h2, ⟨.nil, fun _ => [], .inl ⟨h4, rfl⟩,
      fun x => by simp [Oris.RB.Heap.Stored, h3], by simp [h3], by simp [h3]⟩, h5,
    fun b => ⟨fun hb => ⟨real_iff.2 (h6 b hb).1, (h6 b hb).2⟩,
      fun hb => h7 b (real_iff.1 hb.1) hb.2⟩,
    h8, by simp [h3], h9, fun b hb => h10 b (real_iff.1 hb)⟩

/-- The tree after one `grow` from empty, of one page at 65536, whose block at 65552 is then cut
into blocks of sizes `ns` and a rest; the blocks of `us` are set used, the others are free and in no
store. For the memories below and those of `Mem/Search.lean` and `Mem/Edit.lean`. -/
noncomputable def cexCut (ns : List Usize) (us : List Addr) : State Mem :=
  match grow 0 (some 65536) 256 (State.empty : State Mem) with
  | some (_, s) =>
    let p := ns.foldl (fun (p : Mem × Addr) n =>
      match splitBlock p.2 n { s with m := p.1 } with
      | some (_, s') => (s'.m, next s'.m p.2)
      | none => p) (s.m, 65552)
    { s with m := us.foldl setUsed p.1 }
  | none => State.empty

/-- `s` with the block `b` pushed onto the list. For the memories below and `Mem/Edit.lean`'s. -/
noncomputable def cexPush (s : State Mem) (b : Addr) : State Mem :=
  { s with m := pushBack s.m (mem b) }

/-- `attach_spec_needs_hand`'s state: 65552 (size 64) free and cached, 65632 used. -/
private noncomputable def cexCached : State Mem :=
  { cexCut [64] [65632] with mr := some 65552 }

/-- **`attach_spec` needs the block in hand.** With 65552 already cached and nothing in hand, every
other condition holds; `attach` of 65552 pushes it onto the list and caches it again, so it is in
two stores, and no list `xs'` gives the invariant. -/
theorem attach_spec_needs_hand :
    Inv cexCached [⟨65536, 65536, [65552, 65632]⟩] [] [] ∧
    (¬ ∃ xs, Inv cexCached [⟨65536, 65536, [65552, 65632]⟩] xs [65552]) ∧
    Coalesced cexCached.m [⟨65536, 65536, [65552, 65632]⟩] [] ∧
    cexCached.indexed.length + 1 ≤ 1 ∧
    ∃ s', attach 1 (some 65552) cexCached = some ((), s') ∧
      ¬ ∃ xs', Inv s' [⟨65536, 65536, [65552, 65632]⟩] xs' [] := by
  have h : Inv cexCached [⟨65536, 65536, [65552, 65632]⟩] [] [] :=
    Checks.inv (by decide +kernel)
  refine ⟨h, fun ⟨_, hI⟩ => (hI.distinct.2.2 65552 (by simp)).1 (by decide +kernel),
    h.coalesced, by decide +kernel, _, rfl, fun ⟨xs', hI⟩ => ?_⟩
  have hm := hI.list.last_mem (by decide +kernel) (by decide +kernel)
  refine (hI.distinct.1 65552 (by decide +kernel)).2 (List.mem_map.2 ⟨_, hm, by decide +kernel⟩)

/-- Five blocks: 65552 (size 64), free and listed; 65632, 65696 and 65760 (size 48 each); and
65824. Those of `us` are used. For `detach_spec_needs_stored` and
`coalesceBlock_spec_needs_stored`. -/
private noncomputable def cexStale (us : List Addr) : State Mem :=
  cexPush (cexCut [64, 48, 48, 48] us) 65552

/-- **`detach_spec` needs the block in a store.** With 65696 in hand, every other condition holds;
`detach` of 65696 unlinks a node whose two links are 0, which writes 0 to the list sentinel's
`prev` (at `0 + 8`). The list is then empty, 65552 is free and in no store, and no list `xs'` gives
the invariant, even with 65696 counted in hand once. -/
theorem detach_spec_needs_stored :
    Inv (cexStale [65632, 65760, 65824])
      [⟨65536, 65536, [65552, 65632, 65696, 65760, 65824]⟩] [65568] [65696] ∧
    65696 ∉ held (cexStale [65632, 65760, 65824]) [65568] [] ∧
    (cexStale [65632, 65760, 65824]).indexed.length ≤ 0 ∧
    ∃ s', detach 0 65696 (cexStale [65632, 65760, 65824]) = some ((), s') ∧
      ¬ ∃ xs', Inv s' [⟨65536, 65536, [65552, 65632, 65696, 65760, 65824]⟩] xs' [65696] := by
  refine ⟨Checks.inv (by decide +kernel), by decide +kernel, by decide +kernel, _, rfl,
    fun ⟨xs', hI⟩ => ?_⟩
  have hn := hI.list.nil_of_fresh (by decide +kernel)
  subst hn
  have := (hI.stored 65552).2 ⟨real_iff.2 (by decide +kernel), by decide +kernel⟩
  exact absurd this (by decide +kernel)

/-- **`coalesceBlock_spec` needs a free neighbour to be in a store**, which `Inv` with `b` alone in
hand says. With 65696 and its free next neighbour 65760 both in hand, `coalesce_block` of 65696
returns it, grown over 65760, but has emptied the list as in `detach_spec_needs_stored`: 65552 is
free and in no store. -/
theorem coalesceBlock_spec_needs_stored :
    Inv (cexStale [65632, 65824])
      [⟨65536, 65536, [65552, 65632, 65696, 65760, 65824]⟩] [65568] [65696, 65760] ∧
    (used (cexStale [65632, 65824]).m 65760 = false ∧
      65760 ∉ held (cexStale [65632, 65824]) [65568] []) ∧
    (cexStale [65632, 65824]).indexed.length ≤ 0 ∧
    ∃ s', coalesceBlock 0 65696 (cexStale [65632, 65824]) = some (65696, s') ∧
      ¬ ∃ xs', Inv s' [⟨65536, 65536, [65552, 65632, 65696, 65824]⟩] xs' [65696] := by
  refine ⟨Checks.inv (by decide +kernel), by decide +kernel, by decide +kernel, _, rfl,
    fun ⟨xs', hI⟩ => ?_⟩
  have hn := hI.list.nil_of_fresh (by decide +kernel)
  subst hn
  have := (hI.stored 65552).2 ⟨real_iff.2 (by decide +kernel), by decide +kernel⟩
  exact absurd this (by decide +kernel)

/-- `merge_inv_needs_prev`'s state: 65552 (size 240), free and listed; 65808 (size 48), free; the
rest used. -/
private noncomputable def cexGrows : State Mem := cexPush (cexCut [240, 48] [65872]) 65552

/-- **`merge_inv` needs the absorbing block used or in hand.** Merging 65808 into 65552, which is
in the list, makes its size 304: above `MAX_SMALL_ALLOCATION` and still in the list. -/
theorem merge_inv_needs_prev :
    Inv cexGrows [⟨65536, 65536, [65552, 65808, 65872]⟩] [65568] [65808] ∧
    65808 ∈ [65808] ∧
    ¬ (used cexGrows.m (prev cexGrows.m 65808) = true ∨ prev cexGrows.m 65808 ∈ ([] : List Addr)) ∧
    ∃ s', merge 65808 cexGrows = some ((), s') ∧
      ¬ ∃ xs', Inv s' [⟨65536, 65536, [65552, 65872]⟩] xs' [] := by
  refine ⟨Checks.inv (by decide +kernel), by simp, by decide +kernel, _, rfl, fun ⟨xs', hI⟩ => ?_⟩
  have hm := hI.list.last_mem (by decide +kernel) (by decide +kernel)
  exact absurd (hI.small _ hm) (by decide +kernel)

/-- `merge_inv_needs_unstored`'s state: 65552 used, 65808 (size 48) free and listed, the rest used.
-/
private noncomputable def cexListed : State Mem :=
  cexPush (cexCut [240, 48] [65552, 65872]) 65808

/-- **`merge_inv` needs the absorbed block in no store.** Merging 65808, which is in the list, into
65552 leaves in the list a node that is no block's any more. -/
theorem merge_inv_needs_unstored :
    Inv cexListed [⟨65536, 65536, [65552, 65808, 65872]⟩] [65824] [] ∧
    ¬ (used cexListed.m 65808 = true ∨ 65808 ∈ ([] : List Addr)) ∧
    used cexListed.m (prev cexListed.m 65808) = true ∧
    ∃ s', merge 65808 cexListed = some ((), s') ∧
      ¬ ∃ xs', Inv s' [⟨65536, 65536, [65552, 65872]⟩] xs' [] := by
  refine ⟨Checks.inv (by decide +kernel), by decide +kernel, by decide +kernel, _, rfl,
    fun ⟨xs', hI⟩ => ?_⟩
  have hm := hI.list.last_mem (by decide +kernel) (by decide +kernel)
  have := (hI.free_stored (hI.listed_block hm).2).1
  exact absurd (real_iff.1 this) (by decide +kernel)

end Oris.Mem
