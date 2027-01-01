-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Run
import Oris.Mem.Route

/-!
# The memory layer: what `Orisnik::realloc_aligned` asks of the tree

Step 6b of the memory layer (`Lean/docs/memory-layer.md`, theorem 8 of §4, decision 1 and §18), on
`Mem/Route.lean`'s transcription of the router.

- **The routing lemma** (`reallocAligned_only`): for an alignment that is a power of two, the router
  calls `Tree::realloc_aligned` only with a pointer that the alignment divides. That is the
  hypothesis of `reallocAligned_spec`'s alignment clause, so no caller has to supply it.
- **`Orisnik.reallocAligned_spec`**: for any live pointer of the tree, aligned or not, an answer
  from the tree is aligned and holds the old data, byte by byte (`MovedBytes`).
- **The copy of bytes** (`copyBytes_rd`, `copyBytes_inv`): the partial last word too.

The bucket test and the bucket path are inputs of the router's model; nothing is proven about them.
-/

namespace Oris.Mem

open Oris.Arith (Usize MAX_ALLOCATION MAX_ALLOCATION_toNat growSize growSize_spec normalizeSize)
open Oris.RB.Heap (Addr null)

variable {σ : Type} [WordMem σ]

/-! ## A copy of bytes -/

/-- The byte at `a`, in the word that holds it (little-endian, as `mergeLow`). -/
def byteAt (m : σ) (a : Addr) : BitVec 8 := (rd m (a - a % 8)).extractLsb' (8 * (a % 8)) 8

/-- The low bytes of a merged word are `new`'s. -/
theorem mergeLow_low {k j : Nat} (new old : Word) (hj : j < k) (hk : k < 8) :
    (mergeLow k new old).extractLsb' (8 * j) 8 = new.extractLsb' (8 * j) 8 := by
  have hm : ∀ i, i < 64 → (BitVec.ofNat 64 (2 ^ (8 * k) - 1)).getLsbD i = decide (i < 8 * k) := by
    intro i hi
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]; simp [hi]
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  unfold mergeLow
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hm (8 * j + i) (by omega)]
  have h1 : 8 * j + i < 8 * k := by omega
  simp [h1]

/-- The byte `i` after a word's address. -/
theorem byteAt_add (m : σ) {a : Addr} (h : a % 8 = 0) (i : Nat) :
    byteAt m (a + i) = (rd m (a + 8 * (i / 8))).extractLsb' (8 * (i % 8)) 8 := by
  unfold byteAt
  have e1 : a + i - (a + i) % 8 = a + 8 * (i / 8) := by dsimp only [Addr] at *; omega
  have e2 : (a + i) % 8 = i % 8 := by dsimp only [Addr] at *; omega
  rw [e1, e2]

variable [LawfulWordMem σ]

/-- **What a copy of `n` bytes leaves**, between ranges that start at words and do not overlap: each
byte of the source at the destination. -/
theorem copyBytes_rd (m : σ) {dst src n : Nat} (hd : dst % 8 = 0) (hs : src % 8 = 0)
    (h : dst + n ≤ src ∨ src + n ≤ dst) {i : Nat} (hi : i < n) :
    byteAt (copyBytes m dst src n) (dst + i) = byteAt m (src + i) := by
  have c1 : ∀ j, j < n / 8 → rd (copyWords m dst src (n / 8)) (dst + 8 * j) =
    rd m (src + 8 * j) := fun j hj => copyWords_rd m (by omega) hj
  rw [byteAt_add _ hd, byteAt_add _ hs]
  unfold copyBytes; dsimp only
  by_cases hi' : i < 8 * (n / 8)
  · congr 1
    split
    · exact c1 _ (by omega)
    · have hne : dst + 8 * (i / 8) ≠ dst + 8 * (n / 8) := by omega
      rw [rd_wr_of_ne hne]; exact c1 _ (by omega)
  · have e5 : i / 8 = n / 8 := by omega
    have hn : ¬ n % 8 = 0 := by omega
    rw [ite_eq_right hn, e5, LawfulWordMem.rd_wr_self, mergeLow_low _ _ (by omega) (by omega),
      copyWords_frame m fun j hj => by omega]

/-- **A copy of bytes into a used block's payload does not disturb `tree.rs`**, as `copyWords_inv`.
-/
theorem copyBytes_inv {s : State σ} {as : List Arena} {xs hand : List Addr} {b : Addr}
    {dst src n : Nat} (h : Inv s as xs hand) (hr : Real as b) (hu : used s.m b = true)
    (h1 : b + 16 ≤ dst) (h2 : dst + n ≤ b + 16 + (size s.m b).toNat) :
    Inv { s with m := copyBytes s.m dst src n } as xs hand ∧
      KeepsHeaders s.m (copyBytes s.m dst src n) as ∧
      Evolves s as { s with m := copyBytes s.m dst src n } as (some b) none := by
  obtain ⟨hI, hk, hE⟩ := copyWords_inv (dst := dst) (src := src) (n := n / 8) h hr hu h1 (by omega)
  unfold copyBytes; dsimp only
  split
  · exact ⟨hI, hk, hE⟩
  · have f := hk.fields hr.header
    obtain ⟨s', e, hI', hk', -, -, -, hE'⟩ := write_inv (a := dst + 8 * (n / 8))
      (v := mergeLow (n % 8) (rd (copyWords s.m dst src (n / 8)) (src + 8 * (n / 8)))
        (rd (copyWords s.m dst src (n / 8)) (dst + 8 * (n / 8)))) hI hr (f.used.trans hu)
      (by dsimp only [Addr] at *; omega)
      (by show _ < b + 16 + (size (copyWords s.m dst src (n / 8)) b).toNat
          rw [f.size]; dsimp only [Addr] at *; omega)
    have e' := (congrArg Prod.snd (Option.some.inj e)).symm
    subst e'
    refine ⟨hI', fun c hc => ⟨(hk' c hc).1.trans (hk c hc).1, (hk' c hc).2.trans (hk c hc).2⟩,
      hE.comp hE' (fun c _ _ hne => ⟨hne, hne⟩) fun c _ _ hc => ?_⟩
    rcases hc with hc | hc <;> cases hc

/-! ## The routing lemma -/

omit [WordMem σ] [LawfulWordMem σ] in
/-- The router's test of a pointer: `ptr & (alignment - 1)` is 0 exactly if the alignment, a power
of two, divides it. -/
theorem misaligned_iff {p k : Nat} {align : Usize} (hk : align.toNat = 2 ^ k) :
    ((ofAddr p &&& (align - 1)) != 0) = true ↔ p % align.toNat ≠ 0 := by
  have h1 : (align - 1).toNat = 2 ^ k - 1 := by
    have := Nat.two_pow_pos k
    have := align.isLt
    rw [BitVec.toNat_sub, hk]; show (2 ^ 64 - 1 + 2 ^ k) % 2 ^ 64 = _; omega
  have h2 : (ofAddr p &&& (align - 1)).toNat = p % align.toNat := by
    have hk64 : k ≤ 64 := by
      have := align.isLt
      rw [hk] at this
      exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by decide)).1 this)
    rw [BitVec.toNat_and, h1, Nat.and_two_pow_sub_one_eq_mod, hk]
    show p % 2 ^ 64 % 2 ^ k = p % 2 ^ k
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk64)
  rw [bne_iff_ne, ← h2]
  exact not_congr ⟨fun e => by rw [e]; rfl, fun e => BitVec.eq_of_toNat_eq e⟩

/-- `Orisnik.reallocAligned` with its call of `Tree::realloc_aligned` left open: a proof device, for
`reallocAligned_only`. -/
def reallocAlignedVia (tree : Nat → Option Addr → Addr → Usize → Usize → M σ (Option Addr))
    (fuel : Nat) (os : Option Addr) (bk : Buckets) (ptr : Option Addr) (size alignment : Usize) :
    M σ (Option Addr) := do
  if alignment ≤ DEFAULT_ALIGNMENT then
    return ← Orisnik.realloc fuel os bk ptr size
  let some p := ptr | return ← Orisnik.allocAligned fuel os bk size alignment
  if size == 0 then
    Orisnik.free fuel bk (some p)
    return none
  if (ofAddr p &&& (alignment - 1)) != 0 then
    let some newPtr ← Orisnik.allocAligned fuel os bk size alignment | return none
    let count ← Orisnik.size bk (some p)
    let count := if count ≤ size then count else size
    if !bk.inBucket p && (!isSmallAllocation size || alignment > MAX_SMALL_ALLOCATION) then
      withMem fun m => copyBytes m newPtr p count.toNat
    Orisnik.free fuel bk (some p)
    return some newPtr
  if bk.inBucket p then
    let size := clampSmallAllocation size
    if isSmallAllocation size && alignment ≤ MAX_SMALL_ALLOCATION then return bk.answer
    let some newPtr ← Oris.Mem.allocAligned fuel os size alignment | return none
    return some newPtr
  tree fuel os p size alignment

omit [LawfulWordMem σ] in
/-- With `Tree::realloc_aligned` put back, it is the router. -/
theorem reallocAlignedVia_self :
    reallocAlignedVia (σ := σ) Oris.Mem.reallocAligned = Orisnik.reallocAligned := rfl

omit [LawfulWordMem σ] in
/-- **The routing lemma** (decision 1). For an alignment that is a power of two and any pointer, the
router calls `Tree::realloc_aligned` only with a pointer that is not in a bucket and that the
alignment divides, for a size that is not 0 and an alignment above `DEFAULT_ALIGNMENT`: a function
that agrees with it on those gives the same router. -/
theorem reallocAligned_only {tree : Nat → Option Addr → Addr → Usize → Usize → M σ (Option Addr)}
    {fuel k : Nat} {os : Option Addr} {bk : Buckets} {ptr : Option Addr} {size align : Usize}
    (hk : align.toNat = 2 ^ k)
    (h : ∀ p, ptr = some p → bk.inBucket p = false → p % align.toNat = 0 → size ≠ 0 →
      ¬ align ≤ DEFAULT_ALIGNMENT →
      tree fuel os p size align = Oris.Mem.reallocAligned fuel os p size align) :
    reallocAlignedVia tree fuel os bk ptr size align =
      Orisnik.reallocAligned fuel os bk ptr size align := by
  rw [← reallocAlignedVia_self]
  unfold reallocAlignedVia
  cases ptr with
  | none => rfl
  | some p =>
    by_cases h8 : align ≤ DEFAULT_ALIGNMENT
    · simp only [h8, ite_true]
    by_cases h0 : (size == 0) = true
    · simp only [h0, ite_true]
    by_cases h1 : ((ofAddr p &&& (align - 1)) != 0) = true
    · simp only [h1, ite_true]
    · cases h2 : bk.inBucket p with
      | true => simp only [h2, ite_true]
      | false =>
        simp only [h p rfl h2 (Decidable.not_not.1 (mt (misaligned_iff hk).2 h1))
          (by simpa using h0) h8]

/-! ## The data arrives -/

omit [WordMem σ] [LawfulWordMem σ] in
/-- An answer good for some bytes is good for fewer. -/
theorem OsAnswer.mono {base n n' : Nat} {l : List (Nat × Nat)} (h : OsAnswer base n l)
    (hn : n' ≤ n) : OsAnswer base n' l :=
  ⟨h.page, by have := h.high; omega, fun x hx => (h.apart x hx).imp
    (fun e => by dsimp only at e ⊢; omega) id⟩

/-- **What the router's reallocation returned**, as `Moved`, with the data compared byte by byte:
the old block's first bytes, as many as it had and `size` asks for. -/
inductive MovedBytes (s : State σ) (as : List Arena) (s' : State σ) (as' : List Arena) (p : Addr)
    (size : Nat) (why : Prop) : Option Addr → Prop
  /-- A payload `q` of a used block of at least `size` bytes, as in `Moved.payload`. -/
  | payload {q : Addr} : Payload s'.m as' q size → q % 16 = 0 →
      (q = p ∨ ¬ (Real as (headerOf q) ∧ used s.m (headerOf q) = true)) →
      (q ≠ p → ¬ (Real as' (headerOf p) ∧ used s'.m (headerOf p) = true)) →
      (∀ i, i < (Mem.size s.m (headerOf p)).toNat → i < size →
        byteAt s'.m (q + i) = byteAt s.m (p + i)) →
      Evolves s as s' as' (some (headerOf p)) (some (headerOf q)) →
      MovedBytes s as s' as' p size why (some q)
  /-- `None`, for the reason `why`. As in `Moved.refused`, the arenas, the cache, the tree's nodes
  and the log are as before, and every used block keeps its data, `p`'s included. -/
  | refused : why → as' = as → s'.mr = s.mr → s'.indexed = s.indexed → s'.log = s.log →
      Evolves s as s' as' none none → MovedBytes s as s' as' p size why none

omit [LawfulWordMem σ] in
/-- Words that agree have bytes that agree. -/
theorem Moved.bytes {s s' : State σ} {as as' : List Arena} {p : Addr} {size : Nat} {why why' : Prop}
    {r : Option Addr} (h : Moved s as s' as' p size why r) (hp : p % 16 = 0) (hw : why → why') :
    MovedBytes s as s' as' p size why' r := by
  cases h with
  | refused h1 h2 h3 h4 h5 h6 => exact .refused (hw h1) h2 h3 h4 h5 h6
  | @payload q h1 h2 h3 h4 h5 h6 =>
    refine .payload h1 h2 h3 h4 (fun i hi hi' => ?_) h6
    have hq8 : q % 8 = 0 := by dsimp only [Addr] at *; omega
    have hp8 : p % 8 = 0 := by dsimp only [Addr] at *; omega
    rw [byteAt_add _ hq8, byteAt_add _ hp8, h5 _ (by omega) (by omega)]

/-- **`Orisnik::realloc_aligned` of a tree pointer, answered by the tree** (theorem 8). For any live
payload `p` of the tree, whether or not the alignment divides it, the call succeeds and keeps the
invariant. A pointer returned is a multiple of the alignment, if that is a power of two, and its
payload holds the old one's bytes, as far as the old block and the request go. `None` leaves the old
allocation and its data, and comes only if the size and the alignment are too large together, or if
the OS refused.

The size is not 0 (0 frees). `hd` says that the answer is the tree's: a pointer that the router's
test finds misaligned goes through `Orisnik::alloc_aligned`, which answers a small size from a
bucket, unless the alignment is above `MAX_SMALL_ALLOCATION`. For a power of two, the test is that
the alignment divides the pointer (`misaligned_iff`). -/
theorem Orisnik.reallocAligned_spec {s : State σ} {as : List Arena} {xs : List Addr}
    {fuel n : Nat} {os : Option Addr} {bk : Buckets} {p : Addr} {size0 align : Usize}
    (h : Inv s as xs []) (hp : Payload s.m as p n) (hbk : bk.inBucket p = false)
    (h0 : size0 ≠ 0)
    (hd : (ofAddr p &&& (align - 1)) = 0 ∨ isSmallAllocation size0 = false ∨
      MAX_SMALL_ALLOCATION < align)
    (ho : ∀ base sz, os = some base → normalizeSize size0 = some sz →
      sz.toNat + align.toNat ≤ MAX_ALLOCATION.toNat →
      OsAnswer base (growSize (sz + align)).toNat (as.map Arena.span))
    (hf : s.indexed.length + 3 ≤ fuel) :
    ∃ r s' as' xs', Orisnik.reallocAligned fuel os bk (some p) size0 align s = some (r, s') ∧
      Inv s' as' xs' [] ∧ s'.indexed.length ≤ s.indexed.length + 3 ∧
      (∀ q k, r = some q → align.toNat = 2 ^ k → q % align.toNat = 0) ∧
      MovedBytes s as s' as' p size0.toNat
        ((∀ sz, normalizeSize size0 = some sz →
          MAX_ALLOCATION.toNat < sz.toNat + align.toNat) ∨ os = none) r := by
  have hpb := hp.block
  rw [mem_eq] at hpb
  have hz := h.layout.real_size hp.real
  have hp16 := hp.mod16 h.layout
  have h0' : (size0 == 0) = false := by simpa using h0
  unfold Orisnik.reallocAligned
  by_cases h8' : align ≤ DEFAULT_ALIGNMENT
  · rw [ite_eq_left h8']
    have hle : align.toNat ≤ 8 := BitVec.le_def.1 h8'
    have hro : Orisnik.realloc (σ := σ) fuel os bk (some p) size0 =
        Oris.Mem.realloc fuel os p size0 := by
      unfold Orisnik.realloc
      simp only [h0', hbk, Bool.false_eq_true, ite_false]
    obtain ⟨r, s', as', xs', run, hI, hi, -, hM⟩ := realloc_spec (fuel := fuel) (os := os)
      (size0 := size0) h hp (fun base sz e1 e2 hmax => by
        obtain ⟨h16, -, -, -⟩ := normalized e2
        have hm := MAX_ALLOCATION_toNat
        have hsum : (sz + align).toNat = sz.toNat + align.toNat := by
          rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
        have hA := ho base sz e1 e2 (by omega)
        obtain ⟨-, g1, g2, g3⟩ := growSize_spec sz (by omega)
        obtain ⟨-, g4, g5, g6⟩ := growSize_spec (sz + align) (by omega)
        exact hA.mono (by omega)) (by omega)
    refine ⟨r, s', as', xs', by rw [hro]; exact run, hI, by omega,
      fun q k e hk => ?_,
      hM.bytes hp16 (Or.imp (fun e sz hs => by have := e sz hs; omega) And.left)⟩
    subst e
    have hk3 : k ≤ 3 := by
      have h8 : align.toNat ≤ 2 ^ 3 := BitVec.le_def.1 h8'
      rw [hk] at h8
      exact (Nat.pow_le_pow_iff_right (by decide)).1 h8
    have hdvd : align.toNat ∣ 16 := hk ▸ Nat.pow_dvd_pow 2 (Nat.le_trans hk3 (show 3 ≤ 4 by decide))
    cases hM with
    | payload _ h16 _ _ _ _ =>
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero h16))
  have ha0 : align ≠ 0 := fun e => h8' (by rw [e]; decide)
  rw [ite_eq_right h8']
  simp only [h0', Bool.false_eq_true, ite_false]
  by_cases hm : (ofAddr p &&& (align - 1)) = 0
  · rw [ite_eq_right (by rw [hm]; decide)]
    simp only [hbk, Bool.false_eq_true, ite_false]
    obtain ⟨r, s', as', xs', run, hI, hi, hal, -, hM⟩ :=
      Oris.Mem.reallocAligned_spec (os := os) (size0 := size0) h hp ha0 ho hf
    exact ⟨r, s', as', xs', run, hI, hi, fun q k e hk => hal q k e hk
        (Decidable.not_not.1 (mt (misaligned_iff hk).2 (by rw [hm]; decide))),
      hM.bytes hp16 (Or.imp id And.left)⟩
  · rw [ite_eq_left (bne_iff_ne.2 hm)]
    have hd := hd.resolve_left hm
    have hc : (!isSmallAllocation size0 || decide (align > MAX_SMALL_ALLOCATION)) = true := by
      rcases hd with e | e
      · rw [e]; rfl
      · rw [decide_eq_true e, Bool.or_true]
    have halloc : Orisnik.allocAligned (σ := σ) fuel os bk size0 align =
        Oris.Mem.allocAligned fuel os size0 align := by
      unfold Orisnik.allocAligned
      rw [ite_eq_right h8', ite_eq_left hc]
    rw [halloc]
    obtain ⟨r, s₁, as₁, xs₁, run1, hI1, hi1, hal, hR⟩ :=
      allocAligned_spec (fuel := fuel) (os := os) (size0 := size0) h ha0 ho
        (Nat.le_of_succ_le hf)
    rw [bind_run run1]
    cases hR with
    | refused why e1 e2 e3 e4 E1 =>
      exact ⟨none, s₁, as₁, xs₁, rfl, hI1, by omega, (fun _ _ e => by cases e),
        .refused (why.imp id And.left) e1 e2 e3 e4 E1⟩
    | @payload q hq hq16 hqs E1 =>
      have hpf : Payload s.m as p (Mem.size s.m (headerOf p)).toNat :=
        ⟨hp.block, hp.real, hp.used, Nat.le_refl _⟩
      obtain ⟨hp1, wp1⟩ := hpf.evolves E1 (by simp)
      have hpf1 : Payload s₁.m as₁ p (Mem.size s₁.m (headerOf p)).toNat :=
        ⟨hp1.block, hp1.real, hp1.used, Nat.le_refl _⟩
      have hap := hq.apart hI1.layout hpf1 fun e => hqs (by rw [e]; exact ⟨hp.real, hp.used⟩)
      have hqb := hq.block
      have hqz := hq.size
      have hpz := hp1.size
      rw [mem_eq] at hqb
      generalize hcnt : (if Mem.size s₁.m (headerOf p) ≤ size0 then Mem.size s₁.m (headerOf p)
        else size0) = count
      have hc1 : count.toNat ≤ size0.toNat ∧ count.toNat ≤ (Mem.size s₁.m (headerOf p)).toNat ∧
          ∀ i, i < size0.toNat → i < (Mem.size s₁.m (headerOf p)).toNat → i < count.toNat := by
        rw [← hcnt]; split
        · next e => exact ⟨BitVec.le_def.1 e, Nat.le_refl _, fun _ _ e => e⟩
        · next e =>
          have := mt BitVec.le_def.2 e
          exact ⟨Nat.le_refl _, by omega, fun _ e _ => e⟩
      obtain ⟨hI2, k2, E2⟩ := copyBytes_inv (dst := q) (src := p) (n := count.toNat) hI1 hq.real
        hq.used (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
      obtain ⟨s', as', xs', run2, hI', hi, hq3, wq3, hgone, E3⟩ :=
        freeMoved_spec (fuel := fuel) hp hq hqs E1 hI2 k2 E2 (by omega)
      refine ⟨some q, s', as', xs', ?_, hI', by omega, fun q' k e hk => hal q' k e hk,
        .payload hq3 hq16 (.inr hqs) (fun _ => hgone) (fun i h1 h2 => ?_) E3⟩
      · have hs : Orisnik.size bk (some p) s₁ = some (Mem.size s₁.m (headerOf p), s₁) := by
          unfold Orisnik.size
          simp only [hbk, Bool.false_eq_true, ite_false]; rfl
        have hfr : Orisnik.free (σ := σ) fuel bk (some p) = Oris.Mem.free fuel p := by
          unfold Orisnik.free
          simp only [hbk, Bool.false_eq_true, ite_false]
        dsimp only
        rw [bind_run hs, hcnt, hbk, hc, hfr]
        simp only [Bool.not_false, Bool.and_self, ite_true]
        rw [bind_run (withMem_run _ s₁)]
        exact (bind_run run2).trans rfl
      · have hq8 : q % 8 = 0 := by dsimp only [Addr] at *; omega
        have hp8 : p % 8 = 0 := by dsimp only [Addr] at *; omega
        have b1 : byteAt s'.m (q + i) = byteAt (copyBytes s₁.m q p count.toNat) (q + i) := by
          rw [byteAt_add _ hq8, byteAt_add _ hq8,
            wq3 _ (Nat.le_add_right _ _) (by dsimp only [Addr] at *; omega)]
        have b2 : byteAt s₁.m (p + i) = byteAt s.m (p + i) := by
          rw [byteAt_add _ hp8, byteAt_add _ hp8,
            wp1 _ (Nat.le_add_right _ _) (by dsimp only [Addr] at *; omega)]
        rw [b1, ← b2]
        exact copyBytes_rd s₁.m hq8 hp8 (by dsimp only [Addr] at *; omega)
          (hc1.2.2 i h2 (by omega))

/-! ## Each condition is needed

Runs of the model, computed by the kernel. The invariant, the live pointer and the OS's answer are
those of `reallocAligned_spec` and `allocAligned_spec`, which the router calls, with their theorems
in `Mem/Realloc.lean`, `Mem/Ops.lean` and `Mem/Run.lean`. -/

/-- Words for the three theorems below: 1 at 0, `2^32 + 2` at 8. -/
private noncomputable def cexBytes : Mem :=
  fun a => if a = 0 then 1 else if a = 8 then 4294967298 else 0

/-- **`copyBytes_rd` needs a destination at a word**: at 4 (and so in the word at 4, which the model
keeps apart from the word at 0), the byte copied is not read back. -/
theorem copyBytes_rd_needs_dst :
    ¬ 4 % 8 = 0 ∧ 8 % 8 = 0 ∧ (4 + 1 ≤ 8 ∨ 8 + 1 ≤ 4) ∧
      byteAt (copyBytes cexBytes 4 8 1) (4 + 0) ≠ byteAt cexBytes (8 + 0) :=
  ⟨by decide, by decide, by decide, by decide +kernel⟩

/-- **`copyBytes_rd` needs a source at a word**: the byte at 12 is in the word at 8. -/
theorem copyBytes_rd_needs_src :
    0 % 8 = 0 ∧ ¬ 12 % 8 = 0 ∧ (0 + 1 ≤ 12 ∨ 12 + 1 ≤ 0) ∧
      byteAt (copyBytes cexBytes 0 12 1) (0 + 0) ≠ byteAt cexBytes (12 + 0) :=
  ⟨by decide, by decide, by decide, by decide +kernel⟩

/-- **`copyBytes_rd` needs ranges that do not overlap**: 16 bytes from 0 to 8. -/
theorem copyBytes_rd_needs_apart :
    8 % 8 = 0 ∧ 0 % 8 = 0 ∧ ¬ (8 + 16 ≤ 0 ∨ 0 + 16 ≤ 8) ∧
      byteAt (copyBytes cexBytes 8 0 16) (8 + 8) ≠ byteAt cexBytes (0 + 8) :=
  ⟨by decide, by decide, by decide, by decide +kernel⟩

/-- **The routing lemma needs a power of two**: 12 does not divide 16, but `16 & 11` is 0, and the
router calls `Tree::realloc_aligned`. Here with a size above `MAX_ALLOCATION`, which it refuses. -/
theorem reallocAligned_only_needs_power :
    let tree : Nat → Option Addr → Addr → Usize → Usize → M Mem (Option Addr) :=
      fun _ _ _ _ _ _ => none
    let bk : Buckets := ⟨fun _ => false, none, 0⟩
    (¬ ∃ k, (12 : Usize).toNat = 2 ^ k) ∧ ¬ 16 % (12 : Usize).toNat = 0 ∧
      reallocAlignedVia tree 1 none bk (some 16) (BitVec.allOnes 64) 12 ≠
        Orisnik.reallocAligned 1 none bk (some 16) (BitVec.allOnes 64) 12 := by
  refine ⟨fun ⟨k, hk⟩ => ?_, by decide, fun e => ?_⟩
  · change 12 = 2 ^ k at hk
    by_cases h : k < 4
    · have : ∀ k < 4, 12 ≠ 2 ^ k := by decide
      exact this k h hk
    · have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_lt h)
      omega
  · have e := congrArg Option.isSome (congrFun e State.empty)
    exact absurd e (by decide +kernel)

/-- A pointer that is no payload, 8, is not what `MovedBytes` describes. -/
private theorem not_moved_eight {s s' : State Mem} {as as' : List Arena} {p : Addr} {size : Nat}
    {why : Prop} : ¬ MovedBytes s as s' as' p size why (some 8) := fun h => by
  cases h with
  | payload hq _ _ _ _ _ => exact absurd hq.block (by decide)

/-- **`Orisnik.reallocAligned_spec` needs a pointer of the tree**: for one in a bucket, the answer
is the bucket path's, here 8. -/
theorem Orisnik.reallocAligned_spec_needs_tree :
    let w := cexRun [.alloc (some 65536) 100]
    let bk : Buckets := ⟨fun _ => true, some 8, 0⟩
    Good w ∧ (65568, 100) ∈ w.live ∧ ¬ bk.inBucket 65568 = false ∧ (48 : Usize) ≠ 0 ∧
      (ofAddr 65568 &&& ((16 : Usize) - 1)) = 0 ∧
      ∃ r s', Orisnik.reallocAligned 10 none bk (some 65568) 48 16 w.s = some (r, s') ∧
        ∀ as as' why, ¬ MovedBytes w.s as s' as' 65568 48 why r :=
  ⟨cexOne_good, by rw [cexOne_live]; simp, by decide, by decide, by decide, _, _, rfl,
    fun _ _ _ => not_moved_eight⟩

/-- **`Orisnik.reallocAligned_spec` needs its `hd`**: a pointer that 64 does not divide, and a small
size. `Orisnik::alloc_aligned` answers from a bucket, here 8. -/
theorem Orisnik.reallocAligned_spec_needs_answer :
    let w := cexRun [.alloc (some 65536) 100]
    let bk : Buckets := ⟨fun _ => false, some 8, 0⟩
    Good w ∧ (65568, 100) ∈ w.live ∧ bk.inBucket 65568 = false ∧ (48 : Usize) ≠ 0 ∧
      ¬ ((ofAddr 65568 &&& ((64 : Usize) - 1)) = 0 ∨ isSmallAllocation 48 = false ∨
        MAX_SMALL_ALLOCATION < (64 : Usize)) ∧
      ∃ r s', Orisnik.reallocAligned 10 none bk (some 65568) 48 64 w.s = some (r, s') ∧
        ∀ as as' why, ¬ MovedBytes w.s as s' as' 65568 48 why r :=
  ⟨cexOne_good, by rw [cexOne_live]; simp, by decide, by decide, by decide, _, _, rfl,
    fun _ _ _ => not_moved_eight⟩

/-- **`Orisnik.reallocAligned_spec` needs a size that is not 0**: `realloc_aligned` to 0 frees the
block and returns `None`, and the cache is not as it was. -/
theorem Orisnik.reallocAligned_spec_needs_nonzero :
    let w := cexRun [.alloc (some 65536) 100]
    let bk : Buckets := ⟨fun _ => false, none, 0⟩
    Good w ∧ (65568, 100) ∈ w.live ∧ bk.inBucket 65568 = false ∧
      (ofAddr 65568 &&& ((16 : Usize) - 1)) = 0 ∧
      ∃ r s', Orisnik.reallocAligned 10 none bk (some 65568) 0 16 w.s = some (r, s') ∧
        ∀ as as' why, ¬ MovedBytes w.s as s' as' 65568 (0 : Usize).toNat why r := by
  refine ⟨cexOne_good, by rw [cexOne_live]; simp, by decide, by decide, _, _, rfl,
    fun _ _ _ h => ?_⟩
  have key : ∀ {s s' : State Mem} {as as' : List Arena} {p : Addr} {n : Nat} {why : Prop},
      MovedBytes s as s' as' p n why none → s'.mr = s.mr := fun h => by
    cases h with
    | refused _ _ h _ _ _ => exact h
  exact absurd (key h) (by decide +kernel)

/-- **The alignment clause of `Orisnik.reallocAligned_spec` needs a power of two**: 300 bytes
aligned to 48 come back at 65792, as in `reallocAligned_spec_needs_power`. -/
theorem Orisnik.reallocAligned_spec_needs_power :
    let w := cexRun [.alloc (some 65536) 100, .alloc none 16]
    let bk : Buckets := ⟨fun _ => false, none, 0⟩
    Good w ∧ (65568, 100) ∈ w.live ∧ bk.inBucket 65568 = false ∧
      (¬ ∃ k, (48 : Usize).toNat = 2 ^ k) ∧ (300 : Usize) ≠ 0 ∧ isSmallAllocation 300 = false ∧
      (Orisnik.reallocAligned 10 none bk (some 65568) 300 48 w.s).map Prod.fst =
        some (some 65792) ∧ ¬ 65792 % (48 : Usize).toNat = 0 :=
  ⟨cexTwo_good 16, by decide +kernel, by decide, not_power_48, by decide, by decide,
    by decide +kernel, by decide⟩

end Oris.Mem
