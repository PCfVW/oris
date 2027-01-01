-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Ops

/-!
# The memory layer: `resize`, `realloc` and `realloc_aligned`

Step 6b of the memory layer (`Lean/docs/memory-layer.md`, theorem 7 of §4, and §18), over any
memory with the two laws.

- **`resize`** (`resize_spec`) never moves the payload, returns its block's size, and changes no
  word of the payload that is still in the block.
- **`realloc`** (`realloc_spec`) returns a payload, the old one or a new one, that holds the old
  data as far as the old block and the request go, or `None` for one of the two reasons `tree.rs`
  can have, with the old allocation as it was (`Moved`).
- **`realloc_aligned`** (`reallocAligned_spec`) does the same, and keeps the payload aligned, for
  any power of two.
- All three keep the invariant and the data of every other live allocation (`Evolves`), as the
  operations of `Mem/Ops.lean` do.

`absorb`, `trim`, `shrinkTo`, `growNext`, `gather`, `moveTo`, `moveToRead` and `moveOut` are proof
devices: lines that `tree.rs` writes out in these operations, cut out as functions. The model's
functions are shown equal to them (`resize_shrink`, `resize_grow`, `realloc_shrink`, `realloc_grow`,
`reallocAligned_shrink`, `reallocAligned_grow`).
-/

namespace Oris.Mem

open Oris.Arith (Usize BLOCK_HEADER MAX_ALLOCATION MAX_ALLOCATION_toNat SPLIT_REMAINDER_MIN growSize
  normalizeSize normalizeSize_spec neighbourSize alignmentOffs alignmentOffs_lt
  alloc_aligned_guard)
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
    obtain ⟨s₂, xs₂, run2, hI2, -, i2, k2, p2, -, es, hes, hlog⟩ :=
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
  obtain ⟨d, xs₁, e, run1, hI1, -, hi1, hkh, hkp, hD, hlog, -⟩ := detach_spec h hts hf
  have E1 : Evolves s _ d _ none none := .of_keeps hkh hkp (fun c hc => (h.free_stored hc).2)
    (by rw [hlog, mapped_snoc, hD.quiet])
  have fp := hkh.fields hpr.header
  have ft := hkh.fields htr.header
  have hut : used d.m t = false := ft.used.trans ht
  obtain ⟨s', run2, hI2, ⟨n2, u2, z2, p2, up2, un2⟩, w2, -, i2, -, E2⟩ :=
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

omit [WordMem σ] [LawfulWordMem σ] in
/-- The operations write what follows a split, `k`, in both branches of its test; here it comes
once, after the test. -/
theorem ite_then {α : Type} {c : Prop} [Decidable c] {g k : M σ α} {x : M σ Unit}
    (h : g = x >>= fun _ => k) :
    (if c then g else k) = (if c then x else pure ()) >>= fun _ => k := by
  split
  · exact h
  · rfl

/-! ## `resize` -/

/-- The bytes `b` can have without moving: its own, and the next block's with its header if that
one is free. A definition of the statements below, not of the model, as `withBoth` and
`prevOffs`. -/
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
  exact congrFun (ite_then (by simp only [bind_assoc])) s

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
    exact ite_then (by simp only [bind_assoc])
  · rw [ite_eq_right h2, ite_eq_right (by simpa using h2)]; rfl

/-- **Theorem 7, `resize`.** From the invariant with nothing in hand, `resize` of a live payload
succeeds and keeps it. The payload stays where it is, and `resize` returns its block's size. That
is at least the request, or else the block is as it was, and the request is above
`MAX_ALLOCATION` or the next block could not serve it. The size returned can be more than the
request, also after a shrink: no bound above is stated. Every word of the payload that is still in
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

/-! ## `realloc` -/

/-- The bytes `b` can have if it may also move down: as `withNext`, and the previous block's with
its header if that one is free. -/
def withBoth (m : σ) (b : Addr) : Nat :=
  withNext m b + if used m (prev m b) then 0 else (size m (prev m b)).toNat + 16

/-- The merges of a growth into the previous block `pv` of `b`, and into the next one, `nx`, if it
is free: `pv` comes out in hand and covers them all. A proof device, as `absorb`. -/
def gather (fuel : Nat) (pv b nx : Addr) (nextUsed : Bool) : M σ Unit := do
  detach fuel pv
  merge b
  if !nextUsed then absorb fuel nx

/-- The end of a growth into the previous block: the block `c` is marked used, `n` words are copied
from `p` to its payload, and what is left is split off. A proof device, as `absorb`. -/
def moveTo (fuel : Nat) (c p : Addr) (n : Nat) (sz : Usize) : M σ (Option Addr) := do
  withMem fun m => setUsed m c
  withMem fun m => copyWords m (mem c) p n
  trim fuel c sz
  return some (mem c)

/-- The end of a reallocation through a new allocation `q`: copy, then free. A proof device, as
`absorb`. -/
def moveOut (fuel : Nat) (q p : Addr) (n : Nat) : M σ (Option Addr) := do
  withMem fun m => copyWords m q p n
  free fuel p
  return some q

omit [WordMem σ] [LawfulWordMem σ] in
/-- `withMem` changes the memory and nothing else. -/
theorem withMem_run (f : σ → σ) (s : State σ) :
    withMem f s = some ((), { s with m := f s.m }) := rfl

omit [LawfulWordMem σ] in
/-- `realloc` of a request above `MAX_ALLOCATION`. -/
theorem realloc_large {fuel : Nat} {os : Option Addr} {p : Addr} {size0 : Usize}
    (h : normalizeSize size0 = none) (s : State σ) :
    realloc fuel os p size0 s = some (none, s) := by
  unfold realloc; rw [h]; rfl

omit [LawfulWordMem σ] in
/-- `realloc` of a block large enough. -/
theorem realloc_shrink {s : State σ} {fuel : Nat} {os : Option Addr} {p : Addr} {size0 sz : Usize}
    (h : normalizeSize size0 = some sz) (h1 : sz ≤ size s.m (headerOf p)) :
    realloc fuel os p size0 s = (shrinkTo fuel (headerOf p) sz >>= fun _ => pure (some p)) s := by
  unfold realloc shrinkTo
  rw [h]
  dsimp only
  rw [bind_run (getMem_run s), ite_eq_left h1, bind_assoc, bind_run (getMem_run s)]
  exact congrFun (ite_then (by simp only [bind_assoc])) s

omit [LawfulWordMem σ] in
/-- The test of a neighbour `c`, then the rest: what the rest is given is 0 if `c` is used, else its
size with its header. -/
theorem neighbour_run {α : Type} (s : State σ) (c : Addr) (k : Usize → M σ α) :
    (if used s.m c = true then pure 0 >>= k else getMem >>= fun m =>
      pure (neighbourSize false (size m c)) >>= k) s =
      k (neighbourSize (used s.m c) (size s.m c)) s := by
  cases used s.m c <;> rfl

omit [LawfulWordMem σ] in
/-- `realloc` past its first test, in terms of the pieces. -/
theorem realloc_grow {s : State σ} {fuel : Nat} {os : Option Addr} {p : Addr} {size0 sz : Usize}
    (h : normalizeSize size0 = some sz) (h1 : ¬ sz ≤ size s.m (headerOf p)) :
    let b := headerOf p
    let nx := next s.m b
    let pv := prev s.m b
    realloc fuel os p size0 s =
      (if sz ≤ size s.m b + neighbourSize (used s.m nx) (size s.m nx) then
        growNext fuel b sz >>= fun _ => pure (some p)
      else if sz ≤ size s.m b + neighbourSize (used s.m pv) (size s.m pv) +
          neighbourSize (used s.m nx) (size s.m nx) then
        gather fuel pv b nx (used s.m nx) >>= fun _ => moveTo fuel pv p ((size s.m b).toNat / 8) sz
      else alloc fuel os sz >>= fun r => match r with
        | none => pure none
        | some q => moveOut fuel q p ((size s.m b).toNat / 8)) s := by
  intro b nx pv
  unfold realloc growNext gather moveTo moveOut absorb trim
  rw [h]
  dsimp only
  rw [bind_run (getMem_run s), ite_eq_right h1, bind_run (getMem_run s), bind_run (getMem_run s),
    neighbour_run s]
  by_cases h2 : sz ≤ size s.m b + neighbourSize (used s.m nx) (size s.m nx)
  · rw [ite_eq_left h2, ite_eq_left h2, bind_assoc, bind_run (getMem_run s)]
    simp only [bind_assoc]
    refine congrFun ?_ s
    congr 1; funext _; congr 1; funext _; congr 1; funext m
    exact ite_then (by simp only [b, bind_assoc])
  · rw [ite_eq_right h2, ite_eq_right h2, bind_run (getMem_run s), bind_run (getMem_run s),
      neighbour_run s]
    by_cases h3 : sz ≤ size s.m b + neighbourSize (used s.m pv) (size s.m pv) +
        neighbourSize (used s.m nx) (size s.m nx)
    · rw [ite_eq_left h3, ite_eq_left h3]
      refine congrFun ?_ s
      simp only [bind_assoc]
      congr 1; funext _; congr 1; funext _
      have tail : ∀ c : Addr, (do
          withMem fun m => setUsed m c
          withMem fun m => copyWords m (mem c) p ((size s.m b).toNat / 8)
          if size (← getMem) c ≥ sz + SPLIT_REMAINDER_MIN then
            split c sz
            let rem := next (← getMem) c
            attach fuel (some rem)
          return some (mem c) : M σ (Option Addr)) = (do
          withMem fun m => setUsed m c
          withMem fun m => copyWords m (mem c) p ((size s.m b).toNat / 8)
          let m ← getMem
          (if size m c ≥ sz + SPLIT_REMAINDER_MIN then do
            split c sz
            let rem := next (← getMem) c
            attach fuel (some rem)
           else pure ()) >>= fun _ => pure (some (mem c))) := by
        intro c
        congr 1; funext _; congr 1; funext _; congr 1; funext m
        exact ite_then (by simp only [bind_assoc])
      cases hu : used s.m nx
      · simp only [nx, b] at hu
        simp only [Bool.not_false, ite_true, bind_assoc]
        congr 1; funext _; congr 1; funext _
        exact tail pv
      · simp only [nx, b] at hu
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, pure_bind]
        exact tail pv
    · rw [ite_eq_right h3, ite_eq_right h3]
      refine congrFun ?_ s
      congr 1; funext r
      cases r <;> rfl

omit [LawfulWordMem σ] in
/-- The neighbour sums of `realloc` and `realloc_aligned` are `withNext` and `withBoth`: nothing
overflows. -/
theorem sums_toNat {m : σ} {as : List Arena} {b : Addr} (hL : Layout m as) (hr : Real as b) :
    (size m b + neighbourSize (used m (next m b)) (size m (next m b))).toNat = withNext m b ∧
      (size m b + neighbourSize (used m (prev m b)) (size m (prev m b)) +
        neighbourSize (used m (next m b)) (size m (next m b))).toNat = withBoth m b := by
  have hz := hL.real_size hr
  have hnz := fun hn => hL.real_size (hL.real_of_unused (hL.next_header hr) hn)
  have hpz := fun hp => hL.real_size (hL.real_of_unused (hL.prev_header hr) hp)
  have hnb := next_eq m b
  have h16 : BLOCK_HEADER.toNat = 16 := rfl
  have h0 : (0 : Usize).toNat = 0 := rfl
  unfold withBoth withNext neighbourSize
  cases hn : used m (next m b) <;> cases hp : used m (prev m b) <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, BitVec.toNat_add, h16, h0] <;>
    (try have h1 := hnz hn) <;> (try have h2 := hpz hp) <;>
    constructor <;> (dsimp only [Addr] at *; omega)

/-- **`gather`**, on a used block `b` whose previous block `pv` is free: `pv` comes out in hand,
between two used headers, over the payload of `b`, which has not changed. `b` is a block no more,
and every other used block keeps its data. -/
theorem gather_spec {s : State σ} {as : List Arena} {xs : List Addr} {b : Addr} {fuel : Nat}
    (h : Inv s as xs []) (hr : Real as b) (hu : used s.m b = true)
    (hp : used s.m (prev s.m b) = false) (hf : s.indexed.length ≤ fuel) :
    ∃ s' as' xs', gather fuel (prev s.m b) b (next s.m b) (used s.m (next s.m b)) s =
        some ((), s') ∧ Inv s' as' xs' [prev s.m b] ∧
      (used s'.m (next s'.m (prev s.m b)) = true ∧ used s'.m (prev s'.m (prev s.m b)) = true ∧
        (size s'.m (prev s.m b)).toNat = withBoth s.m b ∧
        next s'.m (prev s.m b) = b + 16 + withNext s.m b) ∧
      b = prev s.m b + 16 + (size s.m (prev s.m b)).toNat ∧ ¬ Real as' b ∧
      (∀ w, b + 16 ≤ w → w < b + 16 + (size s.m b).toNat → rd s'.m w = rd s.m w) ∧
      s'.indexed.length ≤ s.indexed.length ∧ Evolves s as s' as' (some b) none := by
  have hL := h.layout
  have hpr := hL.real_of_unused (hL.prev_header hr) hp
  obtain ⟨-, hpp⟩ := h.coalesced.neighbours hL hpr hp
  obtain ⟨⟨base, len, zs⟩, ha, hb⟩ := id hr
  obtain ⟨L, R, rfl⟩ := List.append_of_mem ha
  obtain ⟨l, r, rfl⟩ := List.append_of_mem (show b ∈ zs from hb)
  have hT := hL.tiled ⟨base, len, l ++ b :: r⟩ (by simp)
  have hnpv : next s.m (prev s.m b) = b := hT.around.2.1
  have hbe := next_eq s.m (prev s.m b)
  rw [hnpv] at hbe
  have hz := hL.real_size hr
  have hzp := hL.real_size hpr
  have hnb := next_eq s.m b
  obtain ⟨d, xs₁, e, run1, hI1, -, hi1, hkh, hkp, hD, hlog, -⟩ :=
    detach_spec h ((h.stored _).2 ⟨hpr, hp⟩) hf
  have E1 : Evolves s _ d _ none none := .of_keeps hkh hkp (fun c hc => (h.free_stored hc).2)
    (by rw [hlog, mapped_snoc, hD.quiet])
  have fb := hkh.fields hr.header
  have fp := hkh.fields hpr.header
  have hbp : b ≠ prev s.m b := by dsimp only [Addr] at *; omega
  have hbh : b ∉ held s xs [] := fun hm => by rw [(h.free_stored hm).2] at hu; cases hu
  have w1 := hkp b hr hbh
  -- what `b` being covered means for a later layout
  have hcov : ∀ {t : State σ} {cs : List Arena} {ys : List Addr}, Inv t cs ys [prev s.m b] →
      b < next t.m (prev s.m b) → ¬ Real cs b := fun hI hlt hbr => by
    have hpr' := ((hI.hand_iff (prev s.m b)).1 (by simp)).1
    have h1 := hI.layout.real_apart hpr' hbr (Ne.symm hbp)
    rw [next_eq] at hlt
    dsimp only [Addr] at *; omega
  generalize hpv : prev s.m b = pv at *
  obtain ⟨l, rfl⟩ := hT.prev_free (by rw [hpv]; exact hp)
  rw [hpv] at hI1 hkh hr hpr E1 hT hL ⊢
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hI1 hkh hr hpr E1 hT hL ⊢
  obtain ⟨s₂, run2, hI2, ⟨n2, u2, z2, p2, up2, un2⟩, w2, sz2, i2, -, E2⟩ :=
    join_inv (out := some b) hI1 (.inl (fb.used.trans hu)) (.inr List.mem_cons_self) (fun _ => rfl)
  rw [List.erase_of_not_mem (by simpa using hbp)] at hI2
  rw [fb.next] at n2 un2
  rw [fp.size, fb.size] at z2
  rw [fp.prev, (hkh.fields (hL.prev_header hpr)).used] at up2
  rw [fp.prev] at p2
  rw [(hkh.fields (hL.next_header hr)).used] at un2
  have w12 : ∀ w, b + 16 ≤ w → w < b + 16 + (size s.m b).toNat → rd s₂.m w = rd s.m w :=
    fun w h1 h2 => (w2 b hr w h1 (by rw [fb.size]; exact h2)).trans (w1 w h1 h2)
  have hpu2 : used s₂.m (prev s₂.m pv) = true := by rw [p2, up2, hpp]
  have hi2 : s₂.indexed.length ≤ s.indexed.length := by rw [i2]; exact hi1
  cases hn : used s.m (next s.m b) with
  | true =>
    have hwn : withNext s.m b = (size s.m b).toNat := by unfold withNext; rw [hn]; rfl
    have hwb : withBoth s.m b = (size s.m b).toNat + ((size s.m pv).toNat + 16) := by
      unfold withBoth; rw [hpv, hp, hwn]; rfl
    refine ⟨s₂, _, xs₁, ?_, hI2, ⟨by rw [n2, un2, hn], hpu2, by rw [z2, hwb]; omega,
      by rw [n2, hwn, hnb]⟩, hbe, hcov hI2 (by rw [n2]; dsimp only [Addr] at *; omega), w12, hi2,
      E1.after E2⟩
    unfold gather
    rw [bind_run run1, bind_run run2]; rfl
  | false =>
    have hnr := hL.real_of_unused (hL.next_header hr) hn
    have hnz := hL.real_size hnr
    have hnn := next_eq s.m (next s.m b)
    have hwn : withNext s.m b = (size s.m b).toNat + ((size s.m (next s.m b)).toNat + 16) := by
      unfold withNext; rw [hn]; rfl
    have hwb : withBoth s.m b = (size s.m b).toNat + ((size s.m (next s.m b)).toNat + 16) +
        ((size s.m pv).toNat + 16) := by
      unfold withBoth; rw [hpv, hp, hwn]; rfl
    obtain ⟨r, rfl⟩ := Tiled.next_free (l := l ++ [pv]) (by simpa using hT) hn
    have hnr2 : Real (L ++ ⟨base, len, l ++ pv :: next s.m b :: r⟩ :: R) (next s.m b) :=
      real_mid.2 (.inl (by simp))
    have hun2 : used s₂.m (next s.m b) = false := by rw [un2, hn]
    have hsn : size s₂.m (next s.m b) = size s.m (next s.m b) := by
      rw [sz2 _ hnr.header (by dsimp only [Addr] at *; omega), (hkh.fields hnr.header).size]
    have hnn2 : next s₂.m (next s.m b) = next s.m (next s.m b) := by
      rw [next_eq, hsn, hnn]
    have hnu : used s₂.m (next s₂.m (next s.m b)) = true := by
      cases hc : used s₂.m (next s₂.m (next s.m b)) with
      | true => rfl
      | false =>
        rcases hI2.coalesced _ hnr2 hun2 hc with e | e <;>
          (rw [List.mem_singleton] at e; try rw [hnn2] at e) <;> (dsimp only [Addr] at *; omega)
    obtain ⟨s₃, xs₃, run3, hI3, ⟨n3, u3, z3, p3, up3, un3⟩, w3, i3, E3⟩ :=
      absorb_spec (fuel := fuel) hI2 (.inr List.mem_cons_self) hun2
        (by rw [List.mem_singleton]; dsimp only [Addr] at *; omega) (Nat.le_trans hi2 hf)
    refine ⟨s₃, _, xs₃, ?_, hI3, ⟨by rw [n3, un3, hnu], by rw [p3, up3, hpu2],
      by rw [z3, z2, hsn, hwb]; omega, by rw [n3, hnn2, hwn, hnn, hnb]; dsimp only [Addr]; omega⟩,
      hbe, hcov hI3 (by rw [n3, hnn2]; dsimp only [Addr] at *; omega),
      fun w h1 h2 => (w3 w (by dsimp only [Addr] at *; omega)
        (by rw [z2]; dsimp only [Addr] at *; omega)).trans (w12 w h1 h2),
      Nat.le_trans i3 hi2, (E1.after E2).trans E3⟩
    unfold gather
    rw [bind_run run1, bind_run run2]; exact run3

/-- **`moveTo`**, on a block `c` in hand before a used header: its payload then holds the `n` words
that were at `p`, as far as it goes. The source is in the block's payload, at or after its start,
so the copy goes down. -/
theorem moveTo_spec {s : State σ} {as : List Arena} {xs : List Addr} {c p : Addr} {fuel n : Nat}
    {sz : Usize} (h : Inv s as xs [c]) (hn : used s.m (next s.m c) = true)
    (h16 : sz.toNat % 16 = 0) (h48 : 48 ≤ sz.toNat) (hsz : sz.toNat ≤ (size s.m c).toNat)
    (hd : c + 16 ≤ p) (hsrc : p + 8 * n ≤ c + 16 + (size s.m c).toNat)
    (hf : s.indexed.length + 1 ≤ fuel) :
    ∃ s' as' xs', moveTo fuel c p n sz s = some (some (c + 16), s') ∧ Inv s' as' xs' [] ∧
      Payload s'.m as' (c + 16) sz.toNat ∧
      (∀ i, i < n → 8 * i < sz.toNat → rd s'.m (c + 16 + 8 * i) = rd s.m (p + 8 * i)) ∧
      s'.indexed.length ≤ s.indexed.length + 1 ∧ Evolves s as s' as' none (some c) := by
  obtain ⟨hr, huc, -⟩ := (h.hand_iff c).1 (by simp)
  obtain ⟨hI1, E1⟩ := setUsed_inv h
  obtain ⟨hI2, k2, E2⟩ := copyWords_inv (dst := c + 16) (src := p) (n := n) hI1 hr
    (used_setUsed_self s.m c) (Nat.le_refl _)
    (by show _ ≤ c + 16 + (size (setUsed s.m c) c).toNat
        rw [size_setUsed]; dsimp only [Addr] at *; omega)
  have fc := k2.fields hr.header
  have hz2 : size (copyWords (setUsed s.m c) (c + 16) p n) c = size s.m c :=
    fc.size.trans (size_setUsed _ _ _)
  have hnc : next (setUsed s.m c) c = next s.m c := next_setUsed _ _ _
  have hu2 : used (copyWords (setUsed s.m c) (c + 16) p n)
      (next (copyWords (setUsed s.m c) (c + 16) p n) c) = true := by
    have hne : next s.m c ≠ c := by rw [next_eq]; dsimp only [Addr]; omega
    have hh : Header as (next s.m c) := h.layout.next_header hr
    rw [fc.next]
    show used _ (next (setUsed s.m c) c) = true
    rw [hnc, (k2.fields hh).used]
    exact (used_setUsed_ne hne).trans hn
  obtain ⟨s', as', xs', run, hI', hi, hR⟩ := trim_spec (fuel := fuel) hI2 hr
    (fc.used.trans (used_setUsed_self s.m c)) hu2 h16 h48 (by rw [hz2]; exact hsz) hf
  have hh : headerOf (c + 16) = c := headerOf_mem c
  refine ⟨s', as', xs', ?_, hI', ⟨by rw [hh]; rfl, by rw [hh]; exact hR.real,
    by rw [hh]; exact hR.used, by rw [hh]; exact hR.fits⟩, fun i hi hi' => ?_, hi,
    E1.comp (E2.comp (out := some c) (new := none) hR.evolves (fun _ _ _ hne => ⟨hne, hne⟩)
      (fun _ _ _ e => by rcases e with e | e <;> cases e))
      (fun b _ hbu _ => ⟨by simp, fun e => by rw [← Option.some.inj e, huc] at hbu; cases hbu⟩)
      (fun b _ _ e => e.imp id fun e => by cases e)⟩
  · unfold moveTo
    rw [bind_run (withMem_run _ s), bind_run (withMem_run _ _)]
    exact (bind_run run).trans rfl
  · have := hR.fits
    rw [hR.words _ (Nat.le_add_right _ _)
      (by show _ < c + 16 + (size (copyWords (setUsed s.m c) (c + 16) p n) c).toNat
          rw [hz2]; dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)]
    refine (copyWords_rd (setUsed s.m c) (.inl hd) hi).trans ?_
    unfold setUsed sfAddr
    exact rd_wr_of_ne (by dsimp only [Addr] at *; omega)

/-- **What a reallocation returned**, from `s` and its arenas `as` to `s'` and `as'`, for the live
payload `p` and a request of `size` bytes. -/
inductive Moved (s : State σ) (as : List Arena) (s' : State σ) (as' : List Arena) (p : Addr)
    (size : Nat) (why : Prop) : Option Addr → Prop
  /-- A payload `q` of a used block of at least `size` bytes, a multiple of 16: `p` itself, or the
  payload of a block that was not used, and then `p`'s block is used no more. The words of the old
  payload are at the same offsets in the new one, as far as the old block and `size` go. Every
  other used block keeps its data, and no other is used now. -/
  | payload {q : Addr} : Payload s'.m as' q size → q % 16 = 0 →
      (q = p ∨ ¬ (Real as (headerOf q) ∧ used s.m (headerOf q) = true)) →
      (q ≠ p → ¬ (Real as' (headerOf p) ∧ used s'.m (headerOf p) = true)) →
      (∀ i, 8 * i < (Mem.size s.m (headerOf p)).toNat → 8 * i < size →
        rd s'.m (q + 8 * i) = rd s.m (p + 8 * i)) →
      Evolves s as s' as' (some (headerOf p)) (some (headerOf q)) →
      Moved s as s' as' p size why (some q)
  /-- `None`, for the reason `why`. The arenas, the cache, the tree's nodes and the log are as
  before, and every used block keeps its data, `p`'s included. -/
  | refused : why → as' = as → s'.mr = s.mr → s'.indexed = s.indexed → s'.log = s.log →
      Evolves s as s' as' none none → Moved s as s' as' p size why none

omit [LawfulWordMem σ] in
/-- A block refitted where it is, as a reallocation. -/
theorem Moved.of_refitted {s s' : State σ} {as as' : List Arena} {p : Addr} {n size k : Nat}
    {why : Prop} (hp : Payload s.m as p n) (h16 : p % 16 = 0)
    (h : Refitted s as s' as' (headerOf p) k) (hk : size ≤ k) :
    Moved s as s' as' p size why (some p) := by
  have hpb := hp.block
  have hf := h.fits
  rw [mem_eq] at hpb
  refine .payload ⟨hp.block, h.real, h.used, Nat.le_trans hk h.fits⟩ h16 (.inl rfl)
    (fun e => absurd rfl e) (fun i h1 h2 => h.words _ ?_ ?_ ?_)
    ⟨h.evolves.kept, fun b hb hu => .inr ((h.evolves.back b hb hu).resolve_left (by simp)),
      h.evolves.arenas, h.evolves.fronts⟩ <;> (dsimp only [Addr] at *; omega)

/-- **The end of a move**: the payload `p` is freed once its data is in `q`'s payload, just
allocated, in the memory `m'`. What was copied stays, and every used block but `p`'s is as it was.
-/
theorem freeMoved_spec {s s₁ : State σ} {as as₁ : List Arena} {xs : List Addr} {p q : Addr}
    {fuel n k : Nat} {m' : σ} (hp : Payload s.m as p n) (hq : Payload s₁.m as₁ q k)
    (hqs : ¬ (Real as (headerOf q) ∧ used s.m (headerOf q) = true))
    (E1 : Evolves s as s₁ as₁ none (some (headerOf q)))
    (h : Inv { s₁ with m := m' } as₁ xs []) (hkh : KeepsHeaders s₁.m m' as₁)
    (E2 : Evolves s₁ as₁ { s₁ with m := m' } as₁ (some (headerOf q)) none)
    (hf : s₁.indexed.length + 1 ≤ fuel) :
    ∃ s' as' xs', free fuel p { s₁ with m := m' } = some ((), s') ∧ Inv s' as' xs' [] ∧
      s'.indexed.length ≤ s₁.indexed.length + 1 ∧ Payload s'.m as' q k ∧
      (∀ w, q ≤ w → w < q + k → rd s'.m w = rd m' w) ∧
      ¬ (Real as' (headerOf p) ∧ used s'.m (headerOf p) = true) ∧
      Evolves s as s' as' (some (headerOf p)) (some (headerOf q)) := by
  have hbq : headerOf q ≠ headerOf p := fun e => hqs (by rw [e]; exact ⟨hp.real, hp.used⟩)
  have hp2 := ((hp.evolves E1 (by simp)).1.evolves E2 (by simpa using hbq)).1
  obtain ⟨s', as', xs', c, run, hI', -, hgone, hi, E3⟩ := free_spec (fuel := fuel) h hp2 hf
  have hq2 : Payload m' as₁ q k :=
    ⟨hq.block, hq.real, (hkh.fields hq.real.header).used.trans hq.used,
      by rw [(hkh.fields hq.real.header).size]; exact hq.size⟩
  obtain ⟨hq3, wq3⟩ := hq2.evolves E3 (by simpa using Ne.symm hbq)
  have E12 := E1.comp (out := none) (new := some (headerOf q)) E2
    (fun b hb hu _ => ⟨by simp, fun e => hqs (by rw [Option.some.inj e]; exact ⟨hb, hu⟩)⟩)
    (fun b _ _ e => e.imp id fun e => by cases e)
  exact ⟨s', as', xs', run, hI', hi, hq3, wq3, hgone, E12.comp E3 (fun _ _ _ hne => ⟨by simp, hne⟩)
    (fun b _ _ e => e.imp id fun e => by cases e)⟩

/-- **`moveOut`**: the payload `p` of a block of `k` bytes copied to the payload `q` just allocated,
of at least as many, then freed. -/
theorem moveOut_spec {s s₁ : State σ} {as as₁ : List Arena} {xs : List Addr} {p q : Addr}
    {fuel n size k : Nat} {why : Prop} (hL : Layout s.m as) (hp : Payload s.m as p n)
    (h : Inv s₁ as₁ xs []) (hq : Payload s₁.m as₁ q k) (hq16 : q % 16 = 0)
    (hqs : ¬ (Real as (headerOf q) ∧ used s.m (headerOf q) = true))
    (E1 : Evolves s as s₁ as₁ none (some (headerOf q)))
    (hk : (Mem.size s.m (headerOf p)).toNat ≤ k) (hsk : size ≤ k)
    (hf : s₁.indexed.length + 1 ≤ fuel) :
    ∃ s' as' xs', moveOut fuel q p ((Mem.size s.m (headerOf p)).toNat / 8) s₁ = some (some q, s') ∧
      Inv s' as' xs' [] ∧ s'.indexed.length ≤ s₁.indexed.length + 1 ∧
      Moved s as s' as' p size why (some q) := by
  obtain ⟨a, ha, hba⟩ := id hp.real
  have h8 := ((hL.tiled a ha).real _ hba).2
  have hpf : Payload s.m as p (Mem.size s.m (headerOf p)).toNat :=
    ⟨hp.block, hp.real, hp.used, Nat.le_refl _⟩
  obtain ⟨hp1, wp1⟩ := hpf.evolves E1 (by simp)
  have hap := hq.apart h.layout hp1 fun e => hqs (by rw [e]; exact ⟨hp.real, hp.used⟩)
  have hqb := hq.block
  have hqz := hq.size
  rw [mem_eq] at hqb
  obtain ⟨hI2, k2, E2⟩ := copyWords_inv (dst := q) (src := p)
    (n := (Mem.size s.m (headerOf p)).toNat / 8) h hq.real hq.used
    (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
  obtain ⟨s', as', xs', run, hI', hi, hq3, wq3, hgone, E3⟩ :=
    freeMoved_spec hp hq hqs E1 hI2 k2 E2 hf
  refine ⟨s', as', xs', ?_, hI', hi, .payload ⟨hq3.block, hq3.real, hq3.used,
    Nat.le_trans hsk hq3.size⟩ hq16 (.inr hqs) (fun _ => hgone) (fun i h1 h2 => ?_) E3⟩
  · unfold moveOut
    rw [bind_run (withMem_run _ s₁)]
    exact (bind_run run).trans rfl
  · rw [wq3 _ (Nat.le_add_right _ _) (by dsimp only [Addr] at *; omega)]
    refine (copyWords_rd s₁.m (by dsimp only [Addr] at *; omega) (by omega)).trans ?_
    exact wp1 _ (Nat.le_add_right _ _) (by dsimp only [Addr] at *; omega)

/-- A normalized size that is not too large is its own normalization. -/
theorem normalizeSize_idem {size0 sz : Usize} (h : normalizeSize size0 = some sz)
    (hm : sz.toNat ≤ MAX_ALLOCATION.toNat) : normalizeSize sz = some sz := by
  obtain ⟨h16, h48, -, -⟩ := normalized h
  obtain ⟨n, e, -, h1, h2, -, h3⟩ := (normalizeSize_spec sz).1 hm
  rw [e]; congr 1; exact BitVec.eq_of_toNat_eq (by omega)

/-- **Theorem 7, `realloc`.** From the invariant with nothing in hand, `realloc` of a live payload
succeeds and keeps it. It returns a payload of at least the request, `p` or a new one, that holds
the old data, as far as the old block and the request go; or `None`, with the old allocation as it
was: only if the normalized size is above `MAX_ALLOCATION`, or the OS refused, the block and its
free neighbours together are too small, and no block of the cache or the tree is large enough.
The pointer returned is `p` if the block, with the next one if that is free, has the bytes. Every
other live allocation keeps its data (theorem 8). The fuel is two more than the number of
indexed nodes: the new block's remainder and the old block may both be attached. -/
theorem realloc_spec {s : State σ} {as : List Arena} {xs : List Addr} {fuel n : Nat}
    {os : Option Addr} {p : Addr} {size0 : Usize} (h : Inv s as xs []) (hp : Payload s.m as p n)
    (ho : ∀ base sz, os = some base → normalizeSize size0 = some sz →
      sz.toNat ≤ MAX_ALLOCATION.toNat → OsAnswer base (growSize sz).toNat (as.map Arena.span))
    (hf : s.indexed.length + 2 ≤ fuel) :
    ∃ r s' as' xs', realloc fuel os p size0 s = some (r, s') ∧ Inv s' as' xs' [] ∧
      s'.indexed.length ≤ s.indexed.length + 2 ∧
      (∀ sz, normalizeSize size0 = some sz → sz.toNat ≤ withNext s.m (headerOf p) → r = some p) ∧
      Moved s as s' as' p size0.toNat
        ((∀ sz, normalizeSize size0 = some sz → MAX_ALLOCATION.toNat < sz.toNat) ∨
          os = none ∧ ∀ sz, normalizeSize size0 = some sz → withBoth s.m (headerOf p) < sz.toNat ∧
            ∀ c ∈ s.mr.toList ++ s.indexed.map headerOf, ¬ sz ≤ size s.m c) r := by
  have hpb := hp.block
  rw [mem_eq] at hpb
  have hL := h.layout
  have hz := hL.real_size hp.real
  have hp16 := hp.mod16 hL
  obtain ⟨a, ha, hba⟩ := id hp.real
  have hz16 := ((hL.tiled a ha).real _ hba).2
  cases hs : normalizeSize size0 with
  | none =>
    exact ⟨none, s, as, xs, realloc_large hs s, h, Nat.le_add_right _ _,
      (fun _ e => by cases e), .refused (.inl fun _ e => by cases e) rfl rfl rfl rfl
        (.of_keeps (ps := []) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ _ _ => rfl) (by simp) rfl)⟩
  | some sz =>
    obtain ⟨h16, h48, hle, -⟩ := normalized hs
    by_cases h1 : sz ≤ size s.m (headerOf p)
    · obtain ⟨s', as', xs', run, hI, hi, hR⟩ :=
        shrinkTo_spec h hp.real hp.used h16 h48 (BitVec.le_def.1 h1) (Nat.le_of_succ_le hf)
      refine ⟨some p, s', as', xs', ?_, hI, by omega, (fun _ _ _ => rfl),
        .of_refitted hp hp16 hR hle⟩
      rw [realloc_shrink hs h1, bind_run run]; rfl
    · rw [realloc_grow hs h1]
      have h1' : ¬ sz.toNat ≤ (size s.m (headerOf p)).toNat := fun e => h1 (BitVec.le_def.2 e)
      obtain ⟨sum1, sum2⟩ := sums_toNat hL hp.real
      have t1 : sz ≤ size s.m (headerOf p) +
            neighbourSize (used s.m (next s.m (headerOf p))) (size s.m (next s.m (headerOf p))) ↔
          sz.toNat ≤ withNext s.m (headerOf p) := by rw [BitVec.le_def, sum1]
      have t2 : sz ≤ size s.m (headerOf p) +
            neighbourSize (used s.m (prev s.m (headerOf p))) (size s.m (prev s.m (headerOf p))) +
            neighbourSize (used s.m (next s.m (headerOf p))) (size s.m (next s.m (headerOf p))) ↔
          sz.toNat ≤ withBoth s.m (headerOf p) := by rw [BitVec.le_def, sum2]
      by_cases h2 : sz.toNat ≤ withNext s.m (headerOf p)
      · have hn : used s.m (next s.m (headerOf p)) = false := by
          cases hn : used s.m (next s.m (headerOf p)) with
          | false => rfl
          | true => unfold withNext at h2; rw [hn] at h2; exact absurd h2 h1'
        obtain ⟨s', as', xs', run, hI, hi, hR⟩ := growNext_spec h hp.real hp.used hn h16 h48
          (by unfold withNext at h2; rw [hn] at h2; exact h2) (Nat.le_of_succ_le hf)
        refine ⟨some p, s', as', xs', ?_, hI, by omega, (fun _ _ _ => rfl),
          .of_refitted hp hp16 hR hle⟩
        rw [ite_eq_left (t1.2 h2), bind_run run]; rfl
      · have hst : ∀ {r : Option Addr} (sz' : Usize), some sz = some sz' →
            sz'.toNat ≤ withNext s.m (headerOf p) → r = some p := fun _ e h => by
          cases e; exact absurd h h2
        rw [ite_eq_right (mt t1.1 h2)]
        by_cases h3 : sz.toNat ≤ withBoth s.m (headerOf p)
        · have hpv : used s.m (prev s.m (headerOf p)) = false := by
            cases hpv : used s.m (prev s.m (headerOf p)) with
            | false => rfl
            | true => unfold withBoth at h3; rw [hpv] at h3; exact absurd h3 h2
          obtain ⟨s₁, as₁, xs₁, run1, hI1, ⟨hn1, -, z1, n1⟩, hbe, hgone, w1, i1, E1⟩ :=
            gather_spec h hp.real hp.used hpv (show _ ≤ fuel by omega)
          have hnx := next_eq s₁.m (prev s.m (headerOf p))
          have hwn : (size s.m (headerOf p)).toNat ≤ withNext s.m (headerOf p) :=
            Nat.le_add_right _ _
          obtain ⟨s', as', xs', run2, hI2, hP, hw, i2, E2⟩ := moveTo_spec (p := p) (fuel := fuel)
            (n := (size s.m (headerOf p)).toNat / 8) hI1 hn1 h16 h48 (by rw [z1]; exact h3)
            (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega) (by omega)
          have hvr := ((hI1.hand_iff _).1 (List.mem_singleton.2 rfl))
          have hh : headerOf (prev s.m (headerOf p) + 16) = prev s.m (headerOf p) := headerOf_mem _
          have hvb := hL.header_bounds (hL.prev_header hp.real)
          refine ⟨_, s', as', xs', ?_, hI2, by omega, hst, .payload ⟨hP.block, hP.real, hP.used,
            Nat.le_trans hle hP.size⟩ (by dsimp only [Addr] at *; omega) (.inr fun e => ?_)
            (fun _ e => ?_) (fun i h4 h5 => ?_) ?_⟩
          · rw [ite_eq_left (t2.2 h3), bind_run run1]; exact run2
          · rw [hh, hpv] at e; cases e.2
          · rcases E2.back _ e.1 e.2 with e' | e'
            · have := Option.some.inj e'; dsimp only [Addr] at *; omega
            · exact hgone e'.1
          · rw [hw i (by omega) (by omega)]
            exact w1 _ (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
          · rw [hh]
            exact E1.comp E2 (fun _ _ _ e => ⟨e, by simp⟩)
              (fun _ _ _ e => e.symm.imp id fun e => by cases e)
        · rw [ite_eq_right (mt t2.1 h3)]
          obtain ⟨r, s₁, as₁, xs₁, run1, hI1, i1, hR⟩ := alloc_spec (fuel := fuel) (os := os)
            (size0 := sz) h (fun base sz' e e' => by
              by_cases hm : sz.toNat ≤ MAX_ALLOCATION.toNat
              · rw [normalizeSize_idem hs hm] at e'; cases e'; exact ho base sz e hs hm
              · rw [(normalizeSize_spec sz).2 (by omega)] at e'; cases e')
            (Nat.le_of_succ_le hf)
          rw [bind_run run1]
          cases hR with
          | refused why e1 e2 e3 e4 E1 =>
            refine ⟨none, s₁, as₁, xs₁, rfl, hI1, by omega, hst, .refused ?_ e1 e2 e3 e4 E1⟩
            by_cases hm : sz.toNat ≤ MAX_ALLOCATION.toNat
            · rcases why with e | ⟨e, hno⟩
              · omega
              · exact .inr ⟨e, fun sz' e' => by
                  cases e'; exact ⟨by omega, hno sz (normalizeSize_idem hs hm)⟩⟩
            · exact .inl fun sz' e' => by cases e'; omega
          | payload hP hq16 hfr E1 =>
            obtain ⟨s', as', xs', run2, hI2, i2, hM⟩ := moveOut_spec (fuel := fuel) hL hp hI1 hP
              hq16 hfr E1 (by omega) hle (by omega)
            exact ⟨_, s', as', xs', run2, hI2, by omega, hst, hM⟩

/-! ## `realloc_aligned` -/

omit [LawfulWordMem σ] in
/-- `realloc_aligned` of a request that its guard refuses. -/
theorem reallocAligned_large {fuel : Nat} {os : Option Addr} {p : Addr} {size0 align : Usize}
    (h : ∀ sz, normalizeSize size0 = some sz →
      align > MAX_ALLOCATION ∨ sz > MAX_ALLOCATION - align) (s : State σ) :
    reallocAligned fuel os p size0 align s = some (none, s) := by
  unfold reallocAligned
  cases hs : normalizeSize size0 with
  | none => rfl
  | some sz => simp only [h sz hs, ite_true]; rfl

omit [LawfulWordMem σ] in
/-- `realloc_aligned` of a block large enough. -/
theorem reallocAligned_shrink {s : State σ} {fuel : Nat} {os : Option Addr} {p : Addr}
    {size0 align sz : Usize} (h : normalizeSize size0 = some sz)
    (hg : ¬ (align > MAX_ALLOCATION ∨ sz > MAX_ALLOCATION - align))
    (h1 : sz ≤ size s.m (headerOf p)) :
    reallocAligned fuel os p size0 align s =
      (shrinkTo fuel (headerOf p) sz >>= fun _ => pure (some p)) s := by
  unfold reallocAligned shrinkTo
  rw [h]
  dsimp only
  rw [ite_eq_right hg, bind_run (getMem_run s), ite_eq_left h1, bind_assoc,
    bind_run (getMem_run s)]
  exact congrFun (ite_then (by simp only [bind_assoc])) s

/-- `moveTo` as `realloc_aligned` writes it: the block's size is read before the copy. A proof
device. -/
def moveToRead (fuel : Nat) (c p : Addr) (n : Nat) (sz : Usize) : M σ (Option Addr) := do
  withMem fun m => setUsed m c
  let z := size (← getMem) c
  withMem fun m => copyWords m (mem c) p n
  if z ≥ sz + SPLIT_REMAINDER_MIN then
    split c sz
    let rem := next (← getMem) c
    attach fuel (some rem)
  return some (mem c)

omit [LawfulWordMem σ] in
/-- The two orders agree if the copy leaves the size. -/
theorem moveToRead_eq {s : State σ} {fuel n : Nat} {c p : Addr} {sz : Usize}
    (h : size (copyWords (setUsed s.m c) (mem c) p n) c = size (setUsed s.m c) c) :
    moveToRead fuel c p n sz s = moveTo fuel c p n sz s := by
  unfold moveToRead moveTo trim
  rw [bind_run (withMem_run _ s), bind_run (withMem_run _ s), bind_run (getMem_run _),
    bind_run (withMem_run _ _), bind_run (withMem_run _ _), bind_assoc, bind_run (getMem_run _)]
  dsimp only
  rw [h]
  exact congrFun (ite_then (by simp only [bind_assoc])) _

/-- The offset that `realloc_aligned` asks of the previous block `c`: none if it is used. -/
def prevOffs (m : σ) (c : Addr) (align : Usize) : Usize :=
  if used m c then 0 else alignmentOffs (ofAddr (mem c)) align

omit [LawfulWordMem σ] in
/-- **`realloc_aligned` past its first test**, in terms of the pieces: as `realloc_grow`, with the
previous block aligned between the merges and the copy. -/
theorem reallocAligned_grow {s : State σ} {fuel : Nat} {os : Option Addr} {p : Addr}
    {size0 align sz : Usize} (h : normalizeSize size0 = some sz)
    (hg : ¬ (align > MAX_ALLOCATION ∨ sz > MAX_ALLOCATION - align))
    (h1 : ¬ sz ≤ size s.m (headerOf p)) :
    let b := headerOf p
    let nx := next s.m b
    let pv := prev s.m b
    reallocAligned fuel os p size0 align s =
      (if sz ≤ size s.m b + neighbourSize (used s.m nx) (size s.m nx) then
        growNext fuel b sz >>= fun _ => pure (some p)
      else if sz + prevOffs s.m pv align ≤ size s.m b + neighbourSize (used s.m pv) (size s.m pv) +
          neighbourSize (used s.m nx) (size s.m nx) then
        gather fuel pv b nx (used s.m nx) >>= fun _ =>
          (if used s.m pv then pure pv else alignBlock fuel align pv) >>= fun c =>
          moveToRead fuel c p ((size s.m b).toNat / 8) sz
      else allocAligned fuel os sz align >>= fun r => match r with
        | none => pure none
        | some q => moveOut fuel q p ((size s.m b).toNat / 8)) s := by
  intro b nx pv
  unfold reallocAligned growNext gather moveOut absorb trim
  rw [h]
  dsimp only
  rw [ite_eq_right hg, bind_run (getMem_run s), ite_eq_right h1, bind_run (getMem_run s),
    bind_run (getMem_run s), neighbour_run s]
  by_cases h2 : sz ≤ size s.m b + neighbourSize (used s.m nx) (size s.m nx)
  · rw [ite_eq_left h2, ite_eq_left h2, bind_assoc, bind_run (getMem_run s)]
    simp only [bind_assoc]
    refine congrFun ?_ s
    congr 1; funext _; congr 1; funext _; congr 1; funext m
    exact ite_then (by simp only [b, bind_assoc])
  · rw [ite_eq_right h2, ite_eq_right h2, bind_run (getMem_run s), bind_run (getMem_run s),
      neighbour_run s]
    by_cases h3 : sz + prevOffs s.m pv align ≤ size s.m b + neighbourSize (used s.m pv)
        (size s.m pv) + neighbourSize (used s.m nx) (size s.m nx)
    · show (if sz + prevOffs s.m pv align ≤ size s.m b + neighbourSize (used s.m pv) (size s.m pv) +
        neighbourSize (used s.m nx) (size s.m nx) then _ else _ : M σ (Option Addr)) s = _
      rw [ite_eq_left h3, ite_eq_left h3]
      refine congrFun ?_ s
      simp only [bind_assoc]
      congr 1; funext _; congr 1; funext _
      have tail : (do
          let mut pv := pv
          if prevOffs s.m pv align ≥ SPLIT_REMAINDER_MIN then
            split pv (prevOffs s.m pv align - BLOCK_HEADER)
            attach fuel (some pv)
            pv := next (← getMem) pv
          else if prevOffs s.m pv align > 0 then
            pv ← shift pv (prevOffs s.m pv align)
          moveToRead fuel pv p ((size s.m b).toNat / 8) sz : M σ (Option Addr)) =
          (if used s.m pv then pure pv else alignBlock fuel align pv) >>= fun c =>
            moveToRead fuel c p ((size s.m b).toNat / 8) sz := by
        unfold alignBlock prevOffs
        cases hup : used s.m pv
        · simp only [hup, Bool.false_eq_true, ite_false]
          by_cases c1 : SPLIT_REMAINDER_MIN ≤ alignmentOffs (ofAddr (mem pv)) align
          · simp only [ge_iff_le, c1, ite_true, bind_assoc, pure_bind]
          · by_cases c2 : 0 < alignmentOffs (ofAddr (mem pv)) align
            · simp only [ge_iff_le, c1, ite_false, gt_iff_lt, c2, ite_true]
            · simp only [ge_iff_le, c1, ite_false, gt_iff_lt, c2, pure_bind]
        · simp only [hup, ite_true]; rfl
      unfold moveToRead prevOffs at tail
      unfold moveToRead
      cases hu : used s.m nx
      · simp only [Bool.not_false, ite_true, bind_assoc]
        congr 1; funext _; congr 1; funext _
        exact tail
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false, pure_bind]
        exact tail
    · show (if sz + prevOffs s.m pv align ≤ size s.m b + neighbourSize (used s.m pv) (size s.m pv) +
        neighbourSize (used s.m nx) (size s.m nx) then _ else _ : M σ (Option Addr)) s = _
      rw [ite_eq_right h3, ite_eq_right h3]
      refine congrFun ?_ s
      congr 1; funext r
      cases r <;> rfl

/-- **Theorem 7, `realloc_aligned`.** As `realloc_spec`, and the payload returned is a multiple of
the alignment, for a power of two and a payload that was one: the Rust's contract. It is `p` as
there, if the guard passes, which the clause needs (`reallocAligned_spec_needs_room`). `None` comes
only if the normalized size and the alignment add up to more than `MAX_ALLOCATION`, or if the OS
refused, the block and its free neighbours are too small, the previous one counted past its gap, and
no block of the cache or the tree is large enough past its own. The fuel is three more than the
number of indexed nodes: `alloc_aligned` may attach two blocks, and the old one is freed. -/
theorem reallocAligned_spec {s : State σ} {as : List Arena} {xs : List Addr} {fuel n : Nat}
    {os : Option Addr} {p : Addr} {size0 align : Usize} (h : Inv s as xs [])
    (hp : Payload s.m as p n) (h0 : align ≠ 0)
    (ho : ∀ base sz, os = some base → normalizeSize size0 = some sz →
      sz.toNat + align.toNat ≤ MAX_ALLOCATION.toNat →
      OsAnswer base (growSize (sz + align)).toNat (as.map Arena.span))
    (hf : s.indexed.length + 3 ≤ fuel) :
    ∃ r s' as' xs', reallocAligned fuel os p size0 align s = some (r, s') ∧ Inv s' as' xs' [] ∧
      s'.indexed.length ≤ s.indexed.length + 3 ∧
      (∀ q k, r = some q → align.toNat = 2 ^ k → p % align.toNat = 0 → q % align.toNat = 0) ∧
      (∀ sz, normalizeSize size0 = some sz → sz.toNat + align.toNat ≤ MAX_ALLOCATION.toNat →
        sz.toNat ≤ withNext s.m (headerOf p) → r = some p) ∧
      Moved s as s' as' p size0.toNat
        ((∀ sz, normalizeSize size0 = some sz →
            MAX_ALLOCATION.toNat < sz.toNat + align.toNat) ∨
          os = none ∧ ∀ sz, normalizeSize size0 = some sz → withNext s.m (headerOf p) < sz.toNat ∧
            withBoth s.m (headerOf p) <
              sz.toNat + (prevOffs s.m (prev s.m (headerOf p)) align).toNat ∧
            ∀ c ∈ s.mr.toList ++ s.indexed.map headerOf,
              ¬ sz.toNat + (alignmentOffs (ofAddr (mem c)) align).toNat ≤
                (size s.m c).toNat) r := by
  have hpb := hp.block
  rw [mem_eq] at hpb
  have hL := h.layout
  have hz := hL.real_size hp.real
  have hp16 := hp.mod16 hL
  obtain ⟨a, ha, hba⟩ := id hp.real
  have hz16 := ((hL.tiled a ha).real _ hba).2
  by_cases hg : ∀ sz, normalizeSize size0 = some sz →
      align > MAX_ALLOCATION ∨ sz > MAX_ALLOCATION - align
  · have hbig : ∀ sz, normalizeSize size0 = some sz →
        MAX_ALLOCATION.toNat < sz.toNat + align.toNat := fun sz hs => by
      rcases Decidable.em (align > MAX_ALLOCATION) with h1 | h1
      · have := BitVec.lt_def.1 h1; omega
      · have h2 := BitVec.lt_def.1 ((hg sz hs).resolve_left h1)
        rw [gt_iff_lt, BitVec.lt_def] at h1
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by omega))] at h2; omega
    exact ⟨none, s, as, xs, reallocAligned_large hg s, h, Nat.le_add_right _ _,
      (fun _ _ e => by cases e), (fun sz e h1 _ => absurd h1 (Nat.not_le_of_lt (hbig sz e))),
      .refused (.inl hbig) rfl rfl rfl rfl
        (.of_keeps (ps := []) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ _ _ => rfl) (by simp) rfl)⟩
  · obtain ⟨sz, hg⟩ := Classical.not_forall.1 hg
    obtain ⟨hs, hg⟩ := Classical.not_imp.1 hg
    obtain ⟨h16, h48, hle, -⟩ := normalized hs
    obtain ⟨-, -, hmax⟩ := alloc_aligned_guard sz align (fun e => hg (.inl e))
      (fun e => hg (.inr e))
    by_cases h1 : sz ≤ size s.m (headerOf p)
    · obtain ⟨s', as', xs', run, hI, hi, hR⟩ :=
        shrinkTo_spec h hp.real hp.used h16 h48 (BitVec.le_def.1 h1) (show _ ≤ fuel by omega)
      refine ⟨some p, s', as', xs', ?_, hI, by omega,
        (fun q k e _ hpa => by rw [← Option.some.inj e]; exact hpa), (fun _ _ _ _ => rfl),
        .of_refitted hp hp16 hR hle⟩
      rw [reallocAligned_shrink hs hg h1, bind_run run]; rfl
    · rw [reallocAligned_grow hs hg h1]
      have h1' : ¬ sz.toNat ≤ (size s.m (headerOf p)).toNat := fun e => h1 (BitVec.le_def.2 e)
      obtain ⟨sum1, sum2⟩ := sums_toNat hL hp.real
      have hoff : (prevOffs s.m (prev s.m (headerOf p)) align).toNat ≤ align.toNat := by
        unfold prevOffs; split
        · exact Nat.zero_le _
        · exact Nat.le_of_lt (alignmentOffs_lt _ align h0)
      have sum3 : (sz + prevOffs s.m (prev s.m (headerOf p)) align).toNat =
          sz.toNat + (prevOffs s.m (prev s.m (headerOf p)) align).toNat := by
        rw [MAX_ALLOCATION_toNat] at hmax
        rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
      have t1 : sz ≤ size s.m (headerOf p) +
            neighbourSize (used s.m (next s.m (headerOf p))) (size s.m (next s.m (headerOf p))) ↔
          sz.toNat ≤ withNext s.m (headerOf p) := by rw [BitVec.le_def, sum1]
      have t2 : sz + prevOffs s.m (prev s.m (headerOf p)) align ≤ size s.m (headerOf p) +
            neighbourSize (used s.m (prev s.m (headerOf p))) (size s.m (prev s.m (headerOf p))) +
            neighbourSize (used s.m (next s.m (headerOf p))) (size s.m (next s.m (headerOf p))) ↔
          sz.toNat + (prevOffs s.m (prev s.m (headerOf p)) align).toNat ≤
            withBoth s.m (headerOf p) := by rw [BitVec.le_def, sum2, sum3]
      by_cases h2 : sz.toNat ≤ withNext s.m (headerOf p)
      · have hn : used s.m (next s.m (headerOf p)) = false := by
          cases hn : used s.m (next s.m (headerOf p)) with
          | false => rfl
          | true => unfold withNext at h2; rw [hn] at h2; exact absurd h2 h1'
        obtain ⟨s', as', xs', run, hI, hi, hR⟩ := growNext_spec h hp.real hp.used hn h16 h48
          (by unfold withNext at h2; rw [hn] at h2; exact h2) (show _ ≤ fuel by omega)
        refine ⟨some p, s', as', xs', ?_, hI, by omega,
          (fun q k e _ hpa => by rw [← Option.some.inj e]; exact hpa), (fun _ _ _ _ => rfl),
          .of_refitted hp hp16 hR hle⟩
        rw [ite_eq_left (t1.2 h2), bind_run run]; rfl
      · have hst : ∀ {r : Option Addr} (sz' : Usize), normalizeSize size0 = some sz' →
            sz'.toNat + align.toNat ≤ MAX_ALLOCATION.toNat →
            sz'.toNat ≤ withNext s.m (headerOf p) → r = some p := fun _ e _ h => by
          rw [hs] at e; cases e; exact absurd h h2
        rw [ite_eq_right (mt t1.1 h2)]
        by_cases h3 : sz.toNat + (prevOffs s.m (prev s.m (headerOf p)) align).toNat ≤
            withBoth s.m (headerOf p)
        · have hpv : used s.m (prev s.m (headerOf p)) = false := by
            cases hpv : used s.m (prev s.m (headerOf p)) with
            | false => rfl
            | true =>
              unfold withBoth at h3; rw [hpv] at h3
              exact absurd (Nat.le_trans (Nat.le_add_right _ _) h3) h2
          have hoe : prevOffs s.m (prev s.m (headerOf p)) align =
              alignmentOffs (ofAddr (mem (prev s.m (headerOf p)))) align := by
            unfold prevOffs; rw [hpv]; rfl
          obtain ⟨s₁, as₁, xs₁, run1, hI1, ⟨hn1, hpu1, z1, n1⟩, hbe, hgone, w1, i1, E1⟩ :=
            gather_spec h hp.real hp.used hpv (show _ ≤ fuel by omega)
          obtain ⟨c, s₂, as₂, xs₂, run2, hI2, hn2, hz2, hal, i2, E2, hpc, n2, w2⟩ :=
            alignBlock_spec (fuel := fuel) hI1 hn1 hpu1 h48 (by rw [z1, ← hoe]; exact h3)
              (by omega)
          have hnx := next_eq s₂.m c
          rw [n2, n1] at hnx
          have hwn : (size s.m (headerOf p)).toNat ≤ withNext s.m (headerOf p) :=
            Nat.le_add_right _ _
          obtain ⟨hcr, hcu, -⟩ := (hI2.hand_iff c).1 (List.mem_singleton.2 rfl)
          have hcb := hI2.layout.header_bounds hcr.header
          have hclt : c < headerOf p := by dsimp only [Addr] at *; omega
          obtain ⟨s', as', xs', run3, hI3, hP, hw, i3, E3⟩ := moveTo_spec (p := p) (fuel := fuel)
            (n := (size s.m (headerOf p)).toNat / 8) hI2 hn2 h16 h48 hz2
            (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega) (by omega)
          have hh : headerOf (c + 16) = c := headerOf_mem _
          have E12 := E1.trans E2
          refine ⟨_, s', as', xs', ?_, hI3, by omega,
            (fun q k e hk _ => by rw [← Option.some.inj e]; exact hal k hk), hst,
            .payload ⟨hP.block, hP.real, hP.used,
            Nat.le_trans hle hP.size⟩ (by dsimp only [Addr] at *; omega) (.inr fun e => ?_)
            (fun _ e => ?_) (fun i h4 h5 => ?_) ?_⟩
          · rw [ite_eq_left (t2.2 h3), bind_run run1, hpv]
            refine (bind_run run2).trans ((moveToRead_eq ?_).trans run3)
            have k := (copyWords_inv (dst := c + 16) (src := p)
              (n := (size s.m (headerOf p)).toNat / 8) (setUsed_inv hI2).1 hcr
              (used_setUsed_self s₂.m c) (Nat.le_refl _)
              (by show _ ≤ c + 16 + (size (setUsed s₂.m c) c).toNat
                  rw [size_setUsed]; dsimp only [Addr] at *; omega)).2.1
            exact (k.fields hcr.header).size
          · rw [hh] at e
            have := (E12.kept c e.1 e.2 (fun e => by
              have := Option.some.inj e; dsimp only [Addr] at *; omega)).2.1
            rw [hcu] at this; cases this
          · rcases E3.back _ e.1 e.2 with e' | e'
            · have := Option.some.inj e'; dsimp only [Addr] at *; omega
            · exact hgone ((E2.back _ e'.1 e'.2).resolve_left (by simp)).1
          · rw [hw i (by omega) (by omega), w2 _ (by dsimp only [Addr] at *; omega)
              (by rw [n1]; dsimp only [Addr] at *; omega)]
            exact w1 _ (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
          · rw [hh]
            exact E12.comp E3 (fun _ _ _ e => ⟨e, by simp⟩)
              (fun _ _ _ e => e.symm.imp id fun e => by cases e)
        · rw [ite_eq_right (mt t2.1 h3)]
          have hid := normalizeSize_idem hs (by omega)
          obtain ⟨r, s₁, as₁, xs₁, run1, hI1, i1, hal, hR⟩ := allocAligned_spec (fuel := fuel)
            (os := os) (size0 := sz) h h0 (fun base sz' e e' => by
              rw [hid] at e'; cases e'; exact ho base sz e hs) (show _ ≤ fuel by omega)
          rw [bind_run run1]
          cases hR with
          | refused why e1 e2 e3 e4 E1 =>
            refine ⟨none, s₁, as₁, xs₁, rfl, hI1, by omega, (fun _ _ e => by cases e), hst,
              .refused ?_ e1 e2 e3 e4 E1⟩
            rcases why with e | ⟨e, hno⟩
            · have := e sz hid; omega
            · exact .inr ⟨e, fun sz' e' => by
                rw [hs] at e'; cases e'; exact ⟨by omega, by omega, hno sz hid⟩⟩
          | payload hP hq16 hfr E1 =>
            obtain ⟨s', as', xs', run2, hI2, i2, hM⟩ := moveOut_spec (fuel := fuel) hL hp hI1 hP
              hq16 hfr E1 (by omega) hle (by omega)
            exact ⟨_, s', as', xs', run2, hI2, by omega,
              (fun q k e hk _ => hal q k e hk), hst, hM⟩

/-! ## The invariant is needed

Runs of the model, computed by the kernel. The conditions on the pointer, the alignment and the OS's
answer have theirs in `Mem/Run.lean`. -/

/-- After a shrink of `cexUsed`'s block, in use and cached: `attach` has moved it to the tree, still
in use. -/
private theorem not_inv_used {s' : State Mem} (hx : 65568 ∈ s'.indexed)
    (hu : used s'.m 65552 = true) : ¬ ∃ as' xs', Inv s' as' xs' [] := fun ⟨_, _, hI⟩ => by
  rw [(hI.free (b := 65552) (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.2 ⟨65568, hx, rfl⟩))))).2] at hu
  cases hu

/-- The live payload of the three theorems below. -/
private theorem cexUsed_payload : Payload cexUsed.m [⟨65536, 65536, [65552]⟩] 65568 48 :=
  ⟨rfl, real_iff.2 (by decide +kernel), by decide +kernel, by decide +kernel⟩

/-- **`resize_spec` needs the invariant**: with the block in use cached already, shrinking it caches
its remainder and puts the block itself in the tree. -/
theorem resize_spec_needs_inv :
    (¬ ∃ xs hand, Inv cexUsed [⟨65536, 65536, [65552]⟩] xs hand) ∧
      Payload cexUsed.m [⟨65536, 65536, [65552]⟩] 65568 48 ∧ cexUsed.indexed.length + 1 ≤ 1 ∧
      ∃ z s', resize 1 65568 400 cexUsed = some (z, s') ∧ ¬ ∃ as' xs', Inv s' as' xs' [] :=
  ⟨cexUsed_not_inv, cexUsed_payload, by decide +kernel, _, _, rfl,
    not_inv_used (by decide +kernel) (by decide +kernel)⟩

/-- **`realloc_spec` needs the invariant**, as `resize_spec_needs_inv`. -/
theorem realloc_spec_needs_inv :
    (¬ ∃ xs hand, Inv cexUsed [⟨65536, 65536, [65552]⟩] xs hand) ∧
      Payload cexUsed.m [⟨65536, 65536, [65552]⟩] 65568 48 ∧ cexUsed.indexed.length + 2 ≤ 2 ∧
      ∃ r s', realloc 2 none 65568 400 cexUsed = some (r, s') ∧ ¬ ∃ as' xs', Inv s' as' xs' [] :=
  ⟨cexUsed_not_inv, cexUsed_payload, by decide +kernel, _, _, rfl,
    not_inv_used (by decide +kernel) (by decide +kernel)⟩

/-- **`reallocAligned_spec` needs the invariant**, as `resize_spec_needs_inv`, with alignment 16. -/
theorem reallocAligned_spec_needs_inv :
    (¬ ∃ xs hand, Inv cexUsed [⟨65536, 65536, [65552]⟩] xs hand) ∧
      Payload cexUsed.m [⟨65536, 65536, [65552]⟩] 65568 48 ∧ (16 : Usize) ≠ 0 ∧
      cexUsed.indexed.length + 3 ≤ 3 ∧
      ∃ r s', reallocAligned 3 none 65568 400 16 cexUsed = some (r, s') ∧
        ¬ ∃ as' xs', Inv s' as' xs' [] :=
  ⟨cexUsed_not_inv, cexUsed_payload, by decide, by decide +kernel, _, _, rfl,
    not_inv_used (by decide +kernel) (by decide +kernel)⟩

end Oris.Mem
