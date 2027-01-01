-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Ops

/-!
# The memory layer: `resize`

Step 6b of the memory layer (`Lean/docs/memory-layer.md`, theorem 7 of §4, and §18), over any
memory with the two laws.

- **`resize`** (`resize_spec`) never moves the payload, returns its block's size, and changes no
  word of the payload that is still in the block.
- It keeps the invariant and the data of every other live allocation (`Evolves`), as the
  operations of `Mem/Ops.lean` do.

`absorb`, `trim`, `shrinkTo` and `growNext` are proof devices: lines that `tree.rs` writes out in
`realloc`, `realloc_aligned` and `resize` alike, cut out as functions. The model's `resize` is shown
equal to them (`resize_shrink`, `resize_grow`).
-/

namespace Oris.Mem

open Oris.Arith (Usize BLOCK_HEADER MAX_ALLOCATION MAX_ALLOCATION_toNat SPLIT_REMAINDER_MIN growSize
  normalizeSize normalizeSize_spec alignmentOffs neighbourSize reallocSums_spec resizeSum_toNat)
open Oris.RB.Heap (Addr null)

variable {σ : Type} [WordMem σ]

/-! ## The pieces the three operations share

Proof devices: the Rust writes these lines out in each operation. -/

/-- A free neighbour absorbed by the block before it: `detach`, then `merge`. -/
def absorb (fuel : Nat) (t : Addr) : M σ Unit := do
  detach fuel t
  merge t

/-- The remainder of a used block past `sz` bytes, if it is worth a block: split off and attached
as it is. -/
def trim (fuel : Nat) (b : Addr) (sz : Usize) : M σ Unit := do
  if size (← getMem) b ≥ sz + SPLIT_REMAINDER_MIN then
    split b sz
    let rem := next (← getMem) b
    attach fuel (some rem)

/-- The same where the next block may be free: the remainder is coalesced first. -/
def shrinkTo (fuel : Nat) (b : Addr) (sz : Usize) : M σ Unit := do
  if size (← getMem) b ≥ sz + SPLIT_REMAINDER_MIN then
    split b sz
    let nx := next (← getMem) b
    let nx ← coalesceBlock fuel nx
    attach fuel (some nx)

/-- Growth into the free next block. -/
def growNext (fuel : Nat) (b : Addr) (sz : Usize) : M σ Unit := do
  let nx := next (← getMem) b
  absorb fuel nx
  trim fuel b sz

omit [WordMem σ] in
/-- `getMem` reads the memory and changes nothing. -/
theorem getMem_run (s : State σ) : getMem s = some (s.m, s) := rfl

/-- **What a step that leaves a used block where it is did**, from `s` to `s'`: the block `b` is
still used, now of at least `sz` bytes, and every word that was in its payload and still is has not
changed. Every other used block keeps its data, and none is new. -/
structure Refitted (s : State σ) (as : List Arena) (s' : State σ) (as' : List Arena) (b : Addr)
    (sz : Nat) : Prop where
  real : Real as' b
  used : used s'.m b = true
  fits : sz ≤ (size s'.m b).toNat
  words : ∀ w, b + 16 ≤ w → w < b + 16 + (size s.m b).toNat →
    w < b + 16 + (size s'.m b).toNat → rd s'.m w = rd s.m w
  evolves : Evolves s as s' as' (some b) none

variable [LawfulWordMem σ]

/-- A used block with the two sizes of the split test, as numbers. -/
theorem split_test {sz z : Usize} (h : sz.toNat ≤ z.toNat) (hz : z.toNat < 2 ^ 63) :
    sz + SPLIT_REMAINDER_MIN ≤ z ↔ sz.toNat + 56 ≤ z.toNat := by
  rw [BitVec.le_def, BitVec.toNat_add, show SPLIT_REMAINDER_MIN.toNat = 56 from rfl,
    Nat.mod_eq_of_lt (by omega)]

omit [LawfulWordMem σ] in
/-- Nothing to split off: the block stays as it is. -/
theorem Refitted.refl {s : State σ} {as : List Arena} {b : Addr} {sz : Nat} (hr : Real as b)
    (hu : Mem.used s.m b = true) (hsz : sz ≤ (size s.m b).toNat) : Refitted s as s as b sz :=
  ⟨hr, hu, hsz, fun _ _ _ _ => rfl, fun _ hc hcu _ => ⟨hc, hcu, Nat.le_refl _, fun _ _ _ => rfl⟩,
    fun _ hc hcu => .inr ⟨hc, hcu⟩, id, id⟩

/-- **`trim`**, on a used block before a used header. -/
theorem trim_spec {s : State σ} {as : List Arena} {xs : List Addr} {b : Addr} {fuel : Nat}
    {sz : Usize} (h : Inv s as xs []) (hr : Real as b) (hu : used s.m b = true)
    (hn : used s.m (next s.m b) = true) (h16 : sz.toNat % 16 = 0) (h48 : 48 ≤ sz.toNat)
    (hsz : sz.toNat ≤ (size s.m b).toNat) (hf : s.indexed.length + 1 ≤ fuel) :
    ∃ s' as' xs', trim fuel b sz s = some ((), s') ∧ Inv s' as' xs' [] ∧
      s'.indexed.length ≤ s.indexed.length + 1 ∧ Refitted s as s' as' b sz.toNat := by
  have hz := h.layout.real_size hr
  have ht := split_test hsz (by dsimp only [Addr] at *; omega)
  unfold trim
  rw [bind_run (getMem_run s)]
  by_cases hsp : sz + SPLIT_REMAINDER_MIN ≤ size s.m b
  · rw [ite_eq_left hsp]
    obtain ⟨⟨base, len, zs⟩, ha, hb⟩ := id hr
    obtain ⟨L, R, rfl⟩ := List.append_of_mem ha
    obtain ⟨l, r, rfl⟩ := List.append_of_mem (show b ∈ zs from hb)
    obtain ⟨s₁, run1, hI1, ⟨z1, u1, n1, n1', u1', -⟩, w1, i1, E1⟩ :=
      split_inv h (.inl hu) h16 h48 (ht.1 hsp)
    have hL1 := hI1.layout
    have hbr1 : Real (L ++ ⟨base, len, l ++ b :: (b + 16 + sz.toNat) :: r⟩ :: R) b :=
      real_mid.2 (.inl (by simp))
    have hcp : prev s₁.m (b + 16 + sz.toNat) = b := by
      obtain ⟨-, -, this, -⟩ := Tiled.around (b := b) (l := l) (r := (b + 16 + sz.toNat) :: r)
        (hL1.tiled ⟨base, len, _⟩ (by simp))
      rw [← n1]; exact this
    obtain ⟨s₂, xs₂, run2, hI2, -, i2, k2, p2, es, hes, hlog⟩ :=
      attach_spec (bl := some (b + 16 + sz.toNat)) (hand := []) hI1
        (hI1.coalesced.shrink hL1 (.inl (by rw [n1', u1', hn])) (.inl (by rw [hcp, u1, hu])))
        (by rw [i1]; exact hf)
    have E2 : Evolves s₁ _ s₂ _ none none := .of_keeps k2 p2
      (fun c hc => (hI1.free_stored hc).2) (by rw [hlog]; exact mapped_attached hes.quiet)
    obtain ⟨-, q2, -, q4⟩ := E2.kept b hbr1 (u1.trans hu) (by simp)
    have q3 := (k2.fields hbr1.header).size
    refine ⟨s₂, _, xs₂, ?_, hI2, by rw [← i1]; exact i2, hbr1, q2,
      by rw [q3, z1]; exact Nat.le_refl _, fun w h1 h2 h3 => ?_, E1.trans E2⟩
    · rw [bind_run run1, bind_run (getMem_run s₁), n1]; exact run2
    · have hnb := next_eq s.m b
      rw [q3, z1] at h3
      rw [q4 w h1 (by rw [z1]; exact h3)]
      exact w1 w h1 (by rw [hnb]; exact h2) (by dsimp only [Addr] at *; omega)
        (by dsimp only [Addr] at *; omega)
  · rw [ite_eq_right hsp]
    exact ⟨s, as, xs, rfl, h, Nat.le_succ _, .refl hr hu hsz⟩

/-- **`shrinkTo`**, on a used block. -/
theorem shrinkTo_spec {s : State σ} {as : List Arena} {xs : List Addr} {b : Addr} {fuel : Nat}
    {sz : Usize} (h : Inv s as xs []) (hr : Real as b) (hu : used s.m b = true)
    (h16 : sz.toNat % 16 = 0) (h48 : 48 ≤ sz.toNat)
    (hsz : sz.toNat ≤ (size s.m b).toNat) (hf : s.indexed.length + 1 ≤ fuel) :
    ∃ s' as' xs', shrinkTo fuel b sz s = some ((), s') ∧ Inv s' as' xs' [] ∧
      s'.indexed.length ≤ s.indexed.length + 1 ∧ Refitted s as s' as' b sz.toNat := by
  have hz := h.layout.real_size hr
  have ht := split_test hsz (by dsimp only [Addr] at *; omega)
  unfold shrinkTo
  rw [bind_run (getMem_run s)]
  by_cases hsp : sz + SPLIT_REMAINDER_MIN ≤ size s.m b
  · rw [ite_eq_left hsp]
    obtain ⟨⟨base, len, zs⟩, ha, hb⟩ := id hr
    obtain ⟨L, R, rfl⟩ := List.append_of_mem ha
    obtain ⟨l, r, rfl⟩ := List.append_of_mem (show b ∈ zs from hb)
    obtain ⟨s₁, run1, hI1, ⟨z1, u1, n1, -⟩, w1, i1, E1⟩ :=
      split_inv h (.inl hu) h16 h48 (ht.1 hsp)
    have hbr1 : Real (L ++ ⟨base, len, l ++ b :: (b + 16 + sz.toNat) :: r⟩ :: R) b :=
      real_mid.2 (.inl (by simp))
    obtain ⟨s₂, as₂, xs₂, c, run2, hI2, -, i2, q3, E2⟩ := putBack_spec hI1 (by rw [i1]; exact hf)
    have q3 := q3 b hbr1 (u1.trans hu)
    obtain ⟨q1, q2, -, q4⟩ := E2.kept b hbr1 (u1.trans hu) (by simp)
    refine ⟨s₂, _, xs₂, ?_, hI2, by rw [← i1]; exact i2, q1, q2,
      by rw [q3, z1]; exact Nat.le_refl _, fun w h1 h2 h3 => ?_, E1.trans E2⟩
    · rw [bind_run run1, bind_run (getMem_run s₁), n1]; exact run2
    · have hnb := next_eq s.m b
      rw [q3, z1] at h3
      rw [q4 w h1 (by rw [z1]; exact h3)]
      exact w1 w h1 (by rw [hnb]; exact h2) (by dsimp only [Addr] at *; omega)
        (by dsimp only [Addr] at *; omega)
  · rw [ite_eq_right hsp]
    exact ⟨s, as, xs, rfl, h, Nat.le_succ _, .refl hr hu hsz⟩

/-- **`absorb`**: the free block `t`, in a store, becomes the end of the block `p` before it, used
or in hand. No word of `p`'s payload changes, and every used block keeps its data. -/
theorem absorb_spec {s : State σ} {L R : List Arena} {base len p t : Addr} {l r xs hand : List Addr}
    {fuel : Nat} (h : Inv s (L ++ ⟨base, len, l ++ p :: t :: r⟩ :: R) xs hand)
    (hp : used s.m p = true ∨ p ∈ hand) (ht : used s.m t = false) (hth : t ∉ hand)
    (hf : s.indexed.length ≤ fuel) :
    ∃ s' xs', absorb fuel t s = some ((), s') ∧
      Inv s' (L ++ ⟨base, len, l ++ p :: r⟩ :: R) xs' hand ∧
      (next s'.m p = next s.m t ∧ used s'.m p = used s.m p ∧
        (size s'.m p).toNat = (size s.m p).toNat + 16 + (size s.m t).toNat ∧
        prev s'.m p = prev s.m p ∧ used s'.m (prev s.m p) = used s.m (prev s.m p) ∧
        used s'.m (next s.m t) = used s.m (next s.m t)) ∧
      (∀ w, p + 16 ≤ w → w < p + 16 + (size s.m p).toNat → rd s'.m w = rd s.m w) ∧
      s'.indexed.length ≤ s.indexed.length ∧
      Evolves s (L ++ ⟨base, len, l ++ p :: t :: r⟩ :: R) s'
        (L ++ ⟨base, len, l ++ p :: r⟩ :: R) none none := by
  have hL := h.layout
  have htr : Real (L ++ ⟨base, len, l ++ p :: t :: r⟩ :: R) t := real_mid.2 (.inl (by simp))
  have hpr : Real (L ++ ⟨base, len, l ++ p :: t :: r⟩ :: R) p := real_mid.2 (.inl (by simp))
  have hts : t ∈ held s xs [] := by
    by_cases hm : t ∈ held s xs []
    · exact hm
    · exact absurd ((h.hand_iff t).2 ⟨htr, ht, hm⟩) hth
  have hps : p ∉ held s xs [] := fun hm => by
    rcases hp with hp | hp
    · rw [(h.free_stored hm).2] at hp; cases hp
    · exact ((h.hand_iff p).1 hp).2.2 hm
  obtain ⟨d, xs₁, e, run1, hI1, -, hi1, hkh, hkp, hD, hlog⟩ := detach_spec h hts hf
  have E1 : Evolves s _ d _ none none := .of_keeps hkh hkp (fun c hc => (h.free_stored hc).2)
    (by rw [hlog, mapped_snoc, hD.quiet])
  have fp := hkh.fields hpr.header
  have ft := hkh.fields htr.header
  have hut : used d.m t = false := ft.used.trans ht
  obtain ⟨s', run2, hI2, ⟨n2, u2, z2, p2, up2, un2⟩, w2, i2, -, E2⟩ :=
    join_inv (out := none) hI1 (.inr List.mem_cons_self)
      (hp.imp (fun hp => fp.used.trans hp) (List.mem_cons_of_mem _))
      (fun hu => by rw [hut] at hu; cases hu)
  rw [List.erase_cons_head] at hI2
  rw [fp.prev, (hkh.fields (hL.prev_header hpr)).used] at up2
  rw [ft.next, (hkh.fields (hL.next_header htr)).used] at un2
  refine ⟨s', xs₁, (bind_run run1).trans run2, hI2, ⟨n2.trans ft.next, u2.trans fp.used,
    by rw [z2, fp.size, ft.size], p2.trans fp.prev, up2, un2⟩, fun w h1 h2 => ?_,
    by rw [i2]; exact hi1, E1.trans E2⟩
  rw [w2 p hpr w h1 (by rw [fp.size]; exact h2)]
  exact hkp p hpr hps w h1 h2

/-- **`growNext`**, on a used block whose next block is free, when the two together have `sz`
bytes. -/
theorem growNext_spec {s : State σ} {as : List Arena} {xs : List Addr} {b : Addr} {fuel : Nat}
    {sz : Usize} (h : Inv s as xs []) (hr : Real as b) (hu : used s.m b = true)
    (hn : used s.m (next s.m b) = false) (h16 : sz.toNat % 16 = 0) (h48 : 48 ≤ sz.toNat)
    (hsz : sz.toNat ≤ (size s.m b).toNat + ((size s.m (next s.m b)).toNat + 16))
    (hf : s.indexed.length + 1 ≤ fuel) :
    ∃ s' as' xs', growNext fuel b sz s = some ((), s') ∧ Inv s' as' xs' [] ∧
      s'.indexed.length ≤ s.indexed.length + 1 ∧ Refitted s as s' as' b sz.toNat := by
  have hnr := h.layout.real_of_unused (h.layout.next_header hr) hn
  obtain ⟨hnn, -⟩ := h.coalesced.neighbours h.layout hnr hn
  obtain ⟨⟨base, len, zs⟩, ha, hb⟩ := id hr
  obtain ⟨L, R, rfl⟩ := List.append_of_mem ha
  obtain ⟨l, r, rfl⟩ := List.append_of_mem (show b ∈ zs from hb)
  obtain ⟨r, rfl⟩ := (h.layout.tiled ⟨base, len, l ++ b :: r⟩ (by simp)).next_free hn
  obtain ⟨s₁, xs₁, run1, hI1, ⟨n1, u1, z1, -, -, un1⟩, w1, i1, E1⟩ :=
    absorb_spec h (.inl hu) hn (by simp) (Nat.le_of_succ_le hf)
  have hbr1 : Real (L ++ ⟨base, len, l ++ b :: r⟩ :: R) b := real_mid.2 (.inl (by simp))
  obtain ⟨s', as', xs', run2, hI2, i2, hR⟩ := trim_spec (sz := sz) (fuel := fuel) hI1 hbr1
    (u1.trans hu) (by rw [n1, un1, hnn]) h16 h48 (by omega)
    (Nat.le_trans (Nat.succ_le_succ i1) hf)
  refine ⟨s', as', xs', ?_, hI2, Nat.le_trans i2 (Nat.succ_le_succ i1), hR.real, hR.used, hR.fits,
    fun w h1 h2 h3 => ?_, E1.after hR.evolves⟩
  · unfold growNext; rw [bind_run (getMem_run s), bind_run run1]; exact run2
  · rw [hR.words w h1 (by dsimp only [Addr] at *; omega) h3, w1 w h1 h2]

/-! ## `resize` -/

/-- The bytes `b` can have without moving: its own, and the next block's with its header if that
one is free. -/
def withNext (m : σ) (b : Addr) : Nat :=
  (size m b).toNat + if used m (next m b) then 0 else (size m (next m b)).toNat + 16

omit [LawfulWordMem σ] in
/-- `resize` of a request above `MAX_ALLOCATION`. -/
theorem resize_large {fuel : Nat} {p : Addr} {size0 : Usize} (h : normalizeSize size0 = none)
    (s : State σ) : resize fuel p size0 s = some (size s.m (headerOf p), s) := by
  unfold resize; rw [h]; rfl

omit [LawfulWordMem σ] in
/-- `resize` of a block large enough. -/
theorem resize_shrink {s : State σ} {fuel : Nat} {p : Addr} {size0 sz : Usize}
    (h : normalizeSize size0 = some sz) (h1 : sz ≤ size s.m (headerOf p)) :
    resize fuel p size0 s = (shrinkTo fuel (headerOf p) sz >>= fun _ =>
      getMem >>= fun m => pure (size m (headerOf p))) s := by
  unfold resize shrinkTo
  rw [h]
  dsimp only
  rw [bind_run (getMem_run s), ite_eq_left h1, bind_assoc, bind_run (getMem_run s)]
  by_cases h2 : sz + SPLIT_REMAINDER_MIN ≤ size s.m (headerOf p)
  · simp only [ge_iff_le, h2, ite_true, bind_assoc]
  · simp only [ge_iff_le, h2, ite_false, pure_bind]

omit [LawfulWordMem σ] in
/-- `resize` of a block too small: growth into the next block, if that is enough. -/
theorem resize_grow {s : State σ} {fuel : Nat} {p : Addr} {size0 sz : Usize}
    (h : normalizeSize size0 = some sz) (h1 : ¬ sz ≤ size s.m (headerOf p)) :
    resize fuel p size0 s = ((if used s.m (next s.m (headerOf p)) = false ∧
        sz ≤ size s.m (headerOf p) + size s.m (next s.m (headerOf p)) + BLOCK_HEADER then
      growNext fuel (headerOf p) sz else pure ()) >>= fun _ =>
      getMem >>= fun m => pure (size m (headerOf p))) s := by
  unfold resize growNext absorb trim
  rw [h]
  dsimp only
  rw [bind_run (getMem_run s), ite_eq_right h1, bind_run (getMem_run s), bind_run (getMem_run s),
    bind_run (getMem_run s)]
  by_cases h2 : used s.m (next s.m (headerOf p)) = false ∧
      sz ≤ size s.m (headerOf p) + size s.m (next s.m (headerOf p)) + BLOCK_HEADER
  · rw [ite_eq_left h2, ite_eq_left (by simpa using h2), bind_assoc, bind_run (getMem_run s)]
    simp only [bind_assoc]
    refine congrFun ?_ s
    congr 1; funext _; congr 1; funext _; congr 1; funext m
    by_cases h3 : sz + SPLIT_REMAINDER_MIN ≤ size m (headerOf p)
    · simp only [ge_iff_le, h3, ite_true, bind_assoc]
    · simp only [ge_iff_le, h3, ite_false, pure_bind]
  · rw [ite_eq_right h2, ite_eq_right (by simpa using h2)]; rfl

/-- **Theorem 7, `resize`.** From the invariant with nothing in hand, `resize` of a live payload
succeeds and keeps it. The payload stays where it is, and `resize` returns its block's size. That
is at least the request, or else the block is as it was, and the request is above
`MAX_ALLOCATION` or the next block could not serve it. Every word of the payload that is still in
it has not changed, and every other live allocation keeps its data (theorem 8). The fuel is one
more than the number of indexed nodes. -/
theorem resize_spec {s : State σ} {as : List Arena} {xs : List Addr} {fuel n : Nat} {p : Addr}
    {size0 : Usize} (h : Inv s as xs []) (hp : Payload s.m as p n)
    (hf : s.indexed.length + 1 ≤ fuel) :
    ∃ z s' as' xs', resize fuel p size0 s = some (z, s') ∧ Inv s' as' xs' [] ∧
      s'.indexed.length ≤ s.indexed.length + 1 ∧ z = size s'.m (headerOf p) ∧
      Payload s'.m as' p z.toNat ∧
      (size0.toNat ≤ z.toNat ∨ s' = s ∧ ∀ sz, normalizeSize size0 = some sz →
        withNext s.m (headerOf p) < sz.toNat) ∧
      (∀ w, p ≤ w → w < p + (size s.m (headerOf p)).toNat → w < p + z.toNat →
        rd s'.m w = rd s.m w) ∧
      Evolves s as s' as' (some (headerOf p)) none := by
  have hpb := hp.block
  rw [mem_eq] at hpb
  have hz := h.layout.real_size hp.real
  have fin : ∀ {s' : State σ} {as' : List Arena} {k : Nat}, Refitted s as s' as' (headerOf p) k →
      Payload s'.m as' p (size s'.m (headerOf p)).toNat ∧
      (∀ w, p ≤ w → w < p + (size s.m (headerOf p)).toNat →
        w < p + (size s'.m (headerOf p)).toNat → rd s'.m w = rd s.m w) ∧
      Evolves s as s' as' (some (headerOf p)) none := fun hR =>
    ⟨⟨hp.block, hR.real, hR.used, Nat.le_refl _⟩, fun w h1 h2 h3 =>
      hR.words w (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
        (by dsimp only [Addr] at *; omega), hR.evolves⟩
  cases hs : normalizeSize size0 with
  | none =>
    obtain ⟨f1, f2, f3⟩ := fin (.refl hp.real hp.used (Nat.zero_le _))
    exact ⟨_, s, as, xs, resize_large hs s, h, Nat.le_succ _, rfl, f1,
      .inr ⟨rfl, fun _ e => by cases e⟩, f2, f3⟩
  | some sz =>
    obtain ⟨h16, h48, hle, -⟩ := normalized hs
    by_cases h1 : sz ≤ size s.m (headerOf p)
    · obtain ⟨s', as', xs', run, hI, hi, hR⟩ :=
        shrinkTo_spec h hp.real hp.used h16 h48 (BitVec.le_def.1 h1) hf
      obtain ⟨f1, f2, f3⟩ := fin hR
      refine ⟨_, s', as', xs', ?_, hI, hi, rfl, f1, .inl (Nat.le_trans hle hR.fits), f2, f3⟩
      rw [resize_shrink hs h1, bind_run run]; rfl
    · rw [resize_grow hs h1]
      have h1' : ¬ sz.toNat ≤ (size s.m (headerOf p)).toNat := fun e => h1 (BitVec.le_def.2 e)
      by_cases hn : used s.m (next s.m (headerOf p)) = true
      · obtain ⟨f1, f2, f3⟩ := fin (.refl hp.real hp.used (Nat.zero_le _))
        refine ⟨_, s, as, xs, ?_, h, Nat.le_succ _, rfl, f1,
          .inr ⟨rfl, fun _ e => ?_⟩, f2, f3⟩
        · rw [ite_eq_right (by simp [hn])]; rfl
        · cases e; unfold withNext; rw [hn]; simpa using h1'
      · have hn : used s.m (next s.m (headerOf p)) = false := by simpa using hn
        have hnz := h.layout.real_size (h.layout.real_of_unused (h.layout.next_header hp.real) hn)
        have hnb := next_eq s.m (headerOf p)
        have hsum : (size s.m (headerOf p) + size s.m (next s.m (headerOf p)) +
            BLOCK_HEADER).toNat = (size s.m (headerOf p)).toNat +
              (size s.m (next s.m (headerOf p))).toNat + 16 := by
          rw [BitVec.toNat_add, BitVec.toNat_add, show BLOCK_HEADER.toNat = 16 from rfl]
          dsimp only [Addr] at *; omega
        by_cases h2 : sz ≤ size s.m (headerOf p) + size s.m (next s.m (headerOf p)) + BLOCK_HEADER
        · obtain ⟨s', as', xs', run, hI, hi, hR⟩ := growNext_spec h hp.real hp.used hn h16 h48
            (by have := BitVec.le_def.1 h2; rw [hsum] at this; omega) hf
          obtain ⟨f1, f2, f3⟩ := fin hR
          refine ⟨_, s', as', xs', ?_, hI, hi, rfl, f1, .inl (Nat.le_trans hle hR.fits), f2, f3⟩
          rw [ite_eq_left ⟨hn, h2⟩, bind_run run]; rfl
        · obtain ⟨f1, f2, f3⟩ := fin (.refl hp.real hp.used (Nat.zero_le _))
          refine ⟨_, s, as, xs, ?_, h, Nat.le_succ _, rfl, f1,
            .inr ⟨rfl, fun _ e => ?_⟩, f2, f3⟩
          · rw [ite_eq_right (fun e => h2 e.2)]; rfl
          · cases e
            have : ¬ _ ≤ _ := fun e => h2 (BitVec.le_def.2 e)
            rw [hsum] at this
            unfold withNext; rw [hn]; simp only [Bool.false_eq_true, ite_false]; omega

end Oris.Mem
