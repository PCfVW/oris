-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Edit
import Oris.Mem.Search

/-!
# The memory layer: `alloc`, `alloc_aligned` and `free`

Step 6a of the memory layer (`Lean/docs/memory-layer.md`, theorem 7 of §4, and §17), over any
memory with the two laws.

- **A live allocation** is the payload of a used block (`Payload`), and two of them never overlap
  (`Payload.apart`).
- **`alloc`** (`alloc_spec`) returns the payload of a block that was not used, large enough, or
  `None` for one of the two reasons `tree.rs` can have.
- **`alloc_aligned`** (`allocAligned_spec`) does the same with an aligned payload, for any power of
  two.
- **`free`** (`free_spec`) puts the block, with its free neighbours, in the cache.
- Each keeps the invariant and the data of every other live allocation (`Evolves`): the first
  half of theorem 8.

`carve` and `alignBlock` are proof devices: the parts of `alloc_aligned` cut out as functions, the
first shared with `alloc`. The model's functions are shown equal to them (`alloc_found`,
`alloc_grow`, `allocAligned_run`).
-/

namespace Oris.Mem

open Oris.Arith (Usize BLOCK_HEADER MAX_ALLOCATION MAX_ALLOCATION_toNat SPLIT_REMAINDER_MIN growSize
  normalizeSize normalizeSize_spec alignmentOffs alignmentOffs_spec alignmentOffs_mod16
  alignedShift_front alignmentOffs_lt alloc_aligned_guard alignedSplit_spec)
open Oris.RB.Heap (Addr null)

variable {σ : Type} [WordMem σ]

/-! ## Live payloads -/

/-- **The payload of a used block**: `p` is the payload of a real block, used, of at least `n`
bytes. What a pointer returned by `alloc` is until it is freed. -/
structure Payload (m : σ) (as : List Arena) (p : Addr) (n : Nat) : Prop where
  block : mem (headerOf p) = p
  real : Real as (headerOf p)
  used : used m (headerOf p) = true
  size : n ≤ (size m (headerOf p)).toNat

/-- A payload is at a multiple of 16. -/
theorem Payload.mod16 {m : σ} {as : List Arena} {p : Addr} {n : Nat} (hp : Payload m as p n)
    (hL : Layout m as) : p % 16 = 0 := by
  have h1 := hp.block
  have h2 := (hL.header_bounds hp.real.header).2.1
  rw [mem_eq] at h1
  dsimp only [Addr] at *; omega

/-- **Two payloads do not overlap.** -/
theorem Payload.apart {m : σ} {as : List Arena} (hL : Layout m as) {p q : Addr} {n k : Nat}
    (hp : Payload m as p n) (hq : Payload m as q k) (hne : p ≠ q) : p + n ≤ q ∨ q + k ≤ p := by
  have hb : headerOf p ≠ headerOf q := fun e => hne (by rw [← hp.block, e, hq.block])
  have h1 := hL.real_apart hp.real hq.real hb
  have h2 := hp.block
  have h3 := hq.block
  have h4 := hp.size
  have h5 := hq.size
  rw [mem_eq] at h2 h3
  dsimp only [Addr] at *; omega

/-- A payload whose block is not the exception stays one, and keeps its words. -/
theorem Payload.evolves {s s' : State σ} {as as' : List Arena} {out new : Option Addr} {p : Addr}
    {n : Nat} (hp : Payload s.m as p n) (hE : Evolves s as s' as' out new)
    (ho : out ≠ some (headerOf p)) :
    Payload s'.m as' p n ∧ ∀ w, p ≤ w → w < p + n → rd s'.m w = rd s.m w := by
  obtain ⟨h1, h2, h3, h4⟩ := hE.kept _ hp.real hp.used ho
  have h5 := hp.block
  have h6 := hp.size
  rw [mem_eq] at h5
  exact ⟨⟨hp.block, h1, h2, Nat.le_trans hp.size h3⟩, fun w h7 h8 =>
    h4 w (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)⟩

/-! ## Blocks in hand -/

/-- The order of the blocks in hand does not matter. -/
theorem Inv.perm {s : State σ} {as : List Arena} {xs hand hand' : List Addr}
    (h : Inv s as xs hand) (hp : hand'.Perm hand) : Inv s as xs hand' :=
  h.move (fun _ _ => ⟨rfl, rfl⟩) rfl h.tree h.list (hp.append_left _) h.large h.small
    fun b hb h1 h2 => (h.coalesced b hb h1 h2).imp hp.mem_iff.2 hp.mem_iff.2

/-- **A block may leave the hand** when each of its neighbours is used or stays in hand. -/
theorem Coalesced.shrink {m : σ} {as : List Arena} {c : Addr} {hand : List Addr} (h : Layout m as)
    (hc : Coalesced m as (c :: hand)) (hn : used m (next m c) = true ∨ next m c ∈ hand)
    (hp : used m (prev m c) = true ∨ prev m c ∈ hand) : Coalesced m as hand := by
  intro b hb h1 h2
  rcases hc b hb h1 h2 with e | e <;> rcases List.mem_cons.1 e with e | e
  · rw [e] at h2 ⊢
    rcases hn with hn | hn
    · rw [hn] at h2; cases h2
    · exact .inr hn
  · exact .inl e
  · obtain ⟨a, ha, hb⟩ := hb
    obtain ⟨l, r, e'⟩ := List.append_of_mem hb
    have ht := h.tiled a ha
    rw [e'] at ht
    obtain ⟨-, -, this, -⟩ := ht.around
    rw [e] at this
    rcases hp with hp | hp
    · rw [this, h1] at hp; cases hp
    · exact .inl (this ▸ hp)
  · exact .inr e

/-- **Both neighbours of a free block are used**, where no two neighbours are free. -/
theorem Coalesced.neighbours {m : σ} {as : List Arena} {b : Addr} (h : Layout m as)
    (hc : Coalesced m as []) (hb : Real as b) (hu : used m b = false) :
    used m (next m b) = true ∧ used m (prev m b) = true := by
  constructor
  · cases h2 : used m (next m b) with
    | true => rfl
    | false => simpa using hc b hb hu h2
  · cases h2 : used m (prev m b) with
    | true => rfl
    | false =>
      have hr := h.real_of_unused (h.prev_header hb) h2
      obtain ⟨a, ha, hb⟩ := hb
      obtain ⟨l, r, e⟩ := List.append_of_mem hb
      have ht := h.tiled a ha
      rw [e] at ht
      have := hc _ hr h2 (by rw [ht.around.2.1]; exact hu)
      simp at this

omit [WordMem σ] in
/-- What `attach` logs maps nothing. -/
theorem mapped_attached {log es : List Event} {bl : Option Addr}
    (h : ∀ e ∈ es, ∀ l, mappedStep l e = l) :
    mapped (log ++ es ++ [.mr bl]) = mapped log := by
  rw [mapped_snoc]
  show mapped (log ++ es) = _
  unfold mapped; rw [List.foldl_append]
  generalize log.foldl mappedStep [] = l
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, h e (by simp)]
    exact ih fun e' he' => h e' (List.mem_cons_of_mem _ he')

/-- The events of `attach` map and unmap nothing. -/
theorem Attached.quiet {s : State σ} {es : List Event} (h : Attached s es) :
    ∀ e ∈ es, ∀ l, mappedStep l e = l := by
  cases h <;> simp [mappedStep]

/-- The event of `detach` maps and unmaps nothing. -/
theorem Detached.quiet {s : State σ} {b : Addr} {e : Event} (h : Detached s b e)
    (l : List (Nat × Nat)) : mappedStep l e = l := by
  cases h <;> rfl

variable [LawfulWordMem σ]

/-! ## The end that `alloc` and `alloc_aligned` share -/

/-- The end of `alloc` and of `alloc_aligned`: split off a remainder of at least
`SPLIT_REMAINDER_MIN` and attach it, `set_used`, return the payload. A proof device: the Rust
repeats these lines in both. -/
def carve (fuel : Nat) (sz : Usize) (newBl : Addr) : M σ (Option Addr) := do
  if size (← getMem) newBl ≥ sz + SPLIT_REMAINDER_MIN then
    split newBl sz
    let rem := next (← getMem) newBl
    attach fuel (some rem)
  withMem fun m => setUsed m newBl
  return some (mem newBl)

omit [LawfulWordMem σ] in
/-- `carve` with a remainder. -/
theorem carve_split {s s₁ s₂ : State σ} {fuel : Nat} {sz : Usize} {b : Addr}
    (h : sz + SPLIT_REMAINDER_MIN ≤ size s.m b) (h1 : split b sz s = some ((), s₁))
    (h2 : attach fuel (some (next s₁.m b)) s₁ = some ((), s₂)) :
    carve fuel sz b s = some (some (mem b), { s₂ with m := setUsed s₂.m b }) := by
  unfold carve
  simp [h, h1, h2, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    getMem, withMem, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

omit [LawfulWordMem σ] in
/-- `carve` without one. -/
theorem carve_whole {s : State σ} {fuel : Nat} {sz : Usize} {b : Addr}
    (h : ¬ sz + SPLIT_REMAINDER_MIN ≤ size s.m b) :
    carve fuel sz b s = some (some (mem b), { s with m := setUsed s.m b }) := by
  unfold carve
  simp [h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    getMem, withMem, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet]

/-- **The shared end returns the block in hand**, used, with at least `sz` bytes, and leaves nothing
in hand. The header after the block must be used: the remainder is attached as it is, next to it.
The one before may be free: `alloc_aligned`'s gap. -/
theorem carve_spec {s : State σ} {as : List Arena} {xs : List Addr} {b : Addr} {fuel : Nat}
    {sz : Usize} (h : Inv s as xs [b]) (hn : used s.m (next s.m b) = true)
    (h16 : sz.toNat % 16 = 0) (h48 : 48 ≤ sz.toNat) (hsz : sz.toNat ≤ (size s.m b).toNat)
    (hf : s.indexed.length + 1 ≤ fuel) :
    ∃ s' as' xs', carve fuel sz b s = some (some (b + 16), s') ∧ Inv s' as' xs' [] ∧
      Payload s'.m as' (b + 16) sz.toNat ∧ s'.indexed.length ≤ s.indexed.length + 1 ∧
      Evolves s as s' as' none (some b) := by
  obtain ⟨hr, hub, -⟩ := (h.hand_iff b).1 (by simp)
  have hz := h.layout.real_size hr
  have hh : headerOf (b + 16) = b := headerOf_mem b
  have h56 : (sz + SPLIT_REMAINDER_MIN).toNat = sz.toNat + 56 := by
    rw [BitVec.toNat_add, show SPLIT_REMAINDER_MIN.toNat = 56 from rfl]
    dsimp only [Addr] at *; omega
  by_cases hsp : sz + SPLIT_REMAINDER_MIN ≤ size s.m b
  · have hle := BitVec.le_def.1 hsp
    rw [h56] at hle
    obtain ⟨⟨base, len, zs⟩, ha, hb⟩ := hr
    obtain ⟨L, R, rfl⟩ := List.append_of_mem ha
    obtain ⟨l, r, rfl⟩ := List.append_of_mem (show b ∈ zs from hb)
    obtain ⟨s₁, run1, hI1, ⟨z1, u1, n1, n1', u1', -⟩, -, i1, E1⟩ :=
      split_inv h (.inr (by simp)) h16 h48 hle
    have hL1 := hI1.layout
    have hbr1 := (hI1.free (b := b) (by simp [held])).1
    have hpc : prev s₁.m (b + 16 + sz.toNat) = b := by
      have := Tiled.around (b := b) (l := l) (r := (b + 16 + sz.toNat) :: r)
        (hL1.tiled ⟨base, len, _⟩ (by simp))
      obtain ⟨-, -, hpn, -⟩ := this
      rw [← n1]; exact hpn
    obtain ⟨s₂, xs₂, run2, hI2, -, i2, k2, p2, -, es, hes, hlog⟩ :=
      attach_spec (bl := some (b + 16 + sz.toNat)) (hand := [b]) hI1
        (hI1.coalesced.shrink hL1 (.inl (by rw [n1', u1', hn])) (.inr (by rw [hpc]; simp)))
        (by rw [i1]; exact hf)
    obtain ⟨hI3, E3⟩ := setUsed_inv hI2
    have E2 : Evolves s₁ _ s₂ _ none none := .of_keeps k2 p2
      (fun c hc => (hI1.free_stored hc).2) (by rw [hlog]; exact mapped_attached hes.quiet)
    refine ⟨_, _, xs₂, carve_split hsp run1 (by rw [n1]; exact run2), hI3, ?_, ?_,
      ((E1.of_unused hub).trans E2).after E3⟩
    · refine ⟨by rw [hh]; rfl, by rw [hh]; exact hbr1, by rw [hh]; exact used_setUsed_self _ _, ?_⟩
      rw [hh]; show _ ≤ (size (setUsed s₂.m b) b).toNat
      rw [size_setUsed, (k2.fields hbr1.header).size, z1]; exact Nat.le_refl _
    · show s₂.indexed.length ≤ _; rw [← i1]; exact i2
  · obtain ⟨hI, E⟩ := setUsed_inv h
    refine ⟨_, as, xs, carve_whole hsp, hI, ⟨by rw [hh]; rfl, by rw [hh]; exact hr,
      by rw [hh]; exact used_setUsed_self _ _, ?_⟩, Nat.le_succ _, E⟩
    rw [hh]; show _ ≤ (size (setUsed s.m b) b).toNat
    rw [size_setUsed]; exact hsz

/-! ## Theorem 7, `alloc` -/

/-- **What an allocation returned**, from `s` and its arenas `as` to `s'` and `as'`, for a request
of `size` bytes. -/
inductive Returned (s : State σ) (as : List Arena) (s' : State σ) (as' : List Arena)
    (size : Nat) (why : Prop) : Option Addr → Prop
  /-- A payload: a block's that was not used, now used, of at least `size` bytes, a multiple of 16.
  Every block used before keeps its data, and no other is used now. -/
  | payload {p : Addr} : Payload s'.m as' p size → p % 16 = 0 →
      ¬ (Real as (headerOf p) ∧ used s.m (headerOf p) = true) →
      Evolves s as s' as' none (some (headerOf p)) → Returned s as s' as' size why (some p)
  /-- `None`, for the reason `why`. The arenas, the cache, the tree's nodes and the log are as
  before, and every used block keeps its data. -/
  | refused : why → as' = as → s'.mr = s.mr → s'.indexed = s.indexed → s'.log = s.log →
      Evolves s as s' as' none none → Returned s as s' as' size why none

omit [LawfulWordMem σ] in
/-- What `carve` returned is what the operation did, whatever free block the steps before led to. -/
theorem Returned.of_carve {s s₁ s' : State σ} {as as₁ as' : List Arena} {size n : Nat}
    {why : Prop} {b : Addr} (E1 : Evolves s as s₁ as₁ none none)
    (hu : used s₁.m b = false) (hP : Payload s'.m as' (b + 16) n) (hle : size ≤ n)
    (ha : (b + 16) % 16 = 0)
    (E2 : Evolves s₁ as₁ s' as' none (some b)) :
    Returned s as s' as' size why (some (b + 16)) := by
  have hh : headerOf (b + 16) = b := headerOf_mem b
  refine .payload ⟨hP.block, hP.real, hP.used, Nat.le_trans hle hP.size⟩
    ha (fun ⟨h1, h2⟩ => ?_) (by rw [hh]; exact E1.after E2)
  rw [hh] at h1 h2
  rw [(E1.kept b h1 h2 (by simp)).2.1] at hu; cases hu

omit [LawfulWordMem σ] in
/-- `alloc` of a request above `MAX_ALLOCATION`. -/
theorem alloc_large {fuel : Nat} {os : Option Addr} {size0 : Usize} (h : normalizeSize size0 = none)
    (s : State σ) : alloc fuel os size0 s = some (none, s) := by
  unfold alloc; rw [h]; rfl

omit [LawfulWordMem σ] in
/-- `alloc` when `extract` finds a block. -/
theorem alloc_found {s s₁ : State σ} {fuel : Nat} {os : Option Addr} {size0 sz : Usize} {b : Addr}
    (h : normalizeSize size0 = some sz) (h1 : extract fuel sz s = some (some b, s₁)) :
    alloc fuel os size0 s = carve fuel sz b s₁ := by
  unfold alloc carve; rw [h]
  simp only [h1, bind, StateT.bind, pure, StateT.pure, Option.bind_some]

omit [LawfulWordMem σ] in
/-- `alloc` when it finds none: `grow`, and `None` if the OS refuses. -/
theorem alloc_grow {s s₁ s₂ : State σ} {fuel : Nat} {os : Option Addr} {size0 sz : Usize}
    {r : Option Addr} (h : normalizeSize size0 = some sz) (h1 : extract fuel sz s = some (none, s₁))
    (h2 : grow fuel os sz s₁ = some (r, s₂)) :
    alloc fuel os size0 s = match r with
      | none => some (none, s₂)
      | some b => carve fuel sz b s₂ := by
  unfold alloc carve; rw [h]
  cases r <;> simp only [h1, h2, bind, StateT.bind, pure, StateT.pure, Option.bind_some]

/-- A normalized size is a multiple of 16, at least 48, at least the request, and not much above
`MAX_ALLOCATION`. -/
theorem normalized {size0 sz : Usize} (h : normalizeSize size0 = some sz) :
    sz.toNat % 16 = 0 ∧ 48 ≤ sz.toNat ∧ size0.toNat ≤ sz.toNat ∧
      sz.toNat ≤ MAX_ALLOCATION.toNat + 16 := by
  by_cases hm : size0.toNat ≤ MAX_ALLOCATION.toNat
  · obtain ⟨n, e, h1, h2, h3, h4, h5⟩ := (normalizeSize_spec size0).1 hm
    rw [h] at e; cases e
    rw [MAX_ALLOCATION_toNat] at hm ⊢; omega
  · rw [(normalizeSize_spec size0).2 (by omega)] at h; cases h

omit [LawfulWordMem σ] in
/-- What a best-fit search that found `b` leaves to its caller: `b` alone in hand, its neighbours
used, and the used blocks' data kept. -/
theorem searched_found {fits : Addr → Prop} {s s' : State σ} {as : List Arena} {xs : List Addr}
    {b : Addr} (h : Inv s as xs []) (hS : Searched fits s s' as xs [] (some b))
    (hK : SearchKeeps s s' as xs) :
    (∃ xs', Inv s' as xs' [b]) ∧ used s'.m (next s'.m b) = true ∧
      used s'.m (prev s'.m b) = true ∧ fits b ∧ size s'.m b = size s.m b ∧
      used s.m b = false ∧ Evolves s as s' as none none := by
  cases hS with
  | found _ hfit hI hD hlog =>
    obtain ⟨hr, hu, -⟩ := (hI.hand_iff b).1 (by simp)
    have f := hK.headers.fields hr.header
    obtain ⟨h1, h2⟩ := (h.coalesced.congr h.layout hK.headers).neighbours hI.layout hr hu
    exact ⟨⟨_, hI⟩, h1, h2, hfit, f.size, f.used.symm.trans hu,
      .of_keeps hK.headers hK.payloads (fun c hc => (h.free_stored hc).2)
        (by rw [hlog, mapped_snoc, hD.quiet])⟩

omit [LawfulWordMem σ] in
/-- The same when it found none. -/
theorem searched_nothing {fits : Addr → Prop} {s s' : State σ} {as : List Arena} {xs : List Addr}
    (h : Inv s as xs []) (hS : Searched fits s s' as xs [] none) (hK : SearchKeeps s s' as xs) :
    (∀ c ∈ s.mr.toList ++ s.indexed.map headerOf, ¬ fits c) ∧ Inv s' as xs [] ∧
      (s'.mr = s.mr ∧ s'.indexed = s.indexed ∧ s'.log = s.log) ∧ Evolves s as s' as none none := by
  cases hS with
  | none h1 h2 hI e1 e2 e3 =>
    refine ⟨fun c hc => ?_, hI, ⟨e1, e2, e3⟩, .of_keeps hK.headers hK.payloads
      (fun c hc => (h.free_stored hc).2) (by rw [e3])⟩
    rcases List.mem_append.1 hc with hc | hc
    · exact h1 c (by simpa using hc)
    · exact h2 c hc

/-- **Theorem 7, `alloc`.** From the invariant with nothing in hand, `alloc(size)` succeeds and
keeps it. It returns the payload of a block that was not used, of at least `size` bytes (and so,
by `Payload.apart`, one that overlaps no live allocation), or `None`: only if `size` is above
`MAX_ALLOCATION`, or the OS refused and no block of the cache or the tree has the normalized size.
Every live allocation keeps its data (theorem 8). `os` is the OS's answer if asked, which must be
as `OsAnswer` says. The fuel is one more than the number of indexed nodes. -/
theorem alloc_spec {s : State σ} {as : List Arena} {xs : List Addr} {fuel : Nat}
    {os : Option Addr} {size0 : Usize} (h : Inv s as xs [])
    (ho : ∀ base sz, os = some base → normalizeSize size0 = some sz →
      OsAnswer base (growSize sz).toNat (as.map Arena.span))
    (hf : s.indexed.length + 1 ≤ fuel) :
    ∃ r s' as' xs', alloc fuel os size0 s = some (r, s') ∧ Inv s' as' xs' [] ∧
      s'.indexed.length ≤ s.indexed.length + 1 ∧
      Returned s as s' as' size0.toNat (MAX_ALLOCATION.toNat < size0.toNat ∨
        os = none ∧ ∀ sz, normalizeSize size0 = some sz →
          ∀ c ∈ s.mr.toList ++ s.indexed.map headerOf, ¬ sz ≤ size s.m c) r := by
  have hself : Evolves s as s as none none :=
    .of_keeps (ps := []) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ _ _ => rfl) (by simp) rfl
  cases hsz : normalizeSize size0 with
  | none =>
    refine ⟨none, s, as, xs, alloc_large hsz s, h, Nat.le_succ _, .refused (.inl ?_) rfl rfl rfl rfl
      hself⟩
    by_cases hm : size0.toNat ≤ MAX_ALLOCATION.toNat
    · obtain ⟨n, e, -⟩ := (normalizeSize_spec size0).1 hm
      rw [hsz] at e; cases e
    · omega
  | some sz =>
    obtain ⟨h16, h48, hle, hmax⟩ := normalized hsz
    obtain ⟨r, s₁, run1, hS, hK⟩ := extract_spec h sz hf
    cases r with
    | some b =>
      obtain ⟨⟨xs₁, hI⟩, hn, -, hfit, hz, hub, E1⟩ := searched_found h hS hK
      obtain ⟨hr1, hu1, -⟩ := (hI.hand_iff b).1 (by simp)
      have hb16 := (hI.layout.header_bounds hr1.header).2.1
      obtain ⟨s', as', xs', run2, hI', hP, hi, E2⟩ := carve_spec hI hn h16 h48
        (by rw [hz]; exact hfit) (Nat.le_trans (Nat.succ_le_succ hK.indexed) hf)
      exact ⟨_, s', as', xs', (alloc_found hsz run1).trans run2, hI',
        Nat.le_trans hi (Nat.succ_le_succ hK.indexed),
        .of_carve E1 hu1 hP hle (by have := hb16; dsimp only [Addr] at *; omega) E2⟩
    | none =>
      obtain ⟨hno, hI, ⟨e1, e2, e3⟩, E1⟩ := searched_nothing h hS hK
      cases os with
      | none =>
        exact ⟨none, s₁, as, xs, alloc_grow hsz run1 (grow_none _ _ _), hI,
          by rw [e2]; exact Nat.le_succ _,
          .refused (.inr ⟨rfl, fun sz' h' => by cases h'; exact hno⟩) rfl e1 e2 e3 E1⟩
      | some base =>
        obtain ⟨s₂, run2, hI2, hfit, -, hn, i2, E2⟩ :=
          grow_inv fuel hI hmax (ho base sz rfl hsz)
        obtain ⟨hr2, hu2, -⟩ := (hI2.hand_iff (base + 16)).1 (by simp)
        have hb16 := (hI2.layout.header_bounds hr2.header).2.1
        obtain ⟨s', as', xs', run3, hI', hP, hi, E3⟩ := carve_spec hI2 hn h16 h48 hfit
          (by rw [i2, e2]; exact hf)
        exact ⟨_, s', as', xs', (alloc_grow hsz run1 run2).trans run3, hI',
          by rw [i2, e2] at hi; exact hi,
          .of_carve (E1.trans E2) hu2 hP hle (by dsimp only [Addr] at *; omega) E3⟩

/-! ## Theorem 7, `alloc_aligned` -/

/-- The middle of `alloc_aligned`: move the block's start so that its payload is aligned, by
splitting the gap off and attaching it, or by a shift. A proof device, cut out of the function. -/
def alignBlock (fuel : Nat) (align : Usize) (newBl : Addr) : M σ Addr := do
  let offs := alignmentOffs (ofAddr (mem newBl)) align
  if offs ≥ SPLIT_REMAINDER_MIN then
    split newBl (offs - BLOCK_HEADER)
    attach fuel (some newBl)
    return next (← getMem) newBl
  else if offs > 0 then
    shift newBl offs
  else
    return newBl

omit [LawfulWordMem σ] in
/-- `alignBlock` when the gap is split off. -/
theorem alignBlock_split {s s₁ s₂ : State σ} {fuel : Nat} {align : Usize} {b : Addr}
    (h : SPLIT_REMAINDER_MIN ≤ alignmentOffs (ofAddr (mem b)) align)
    (h1 : split b (alignmentOffs (ofAddr (mem b)) align - BLOCK_HEADER) s = some ((), s₁))
    (h2 : attach fuel (some b) s₁ = some ((), s₂)) :
    alignBlock fuel align b s = some (next s₂.m b, s₂) := by
  unfold alignBlock
  simp [h, h1, h2, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    getMem]

omit [LawfulWordMem σ] in
/-- `alignBlock` when the block is shifted. -/
theorem alignBlock_shift {s : State σ} {fuel : Nat} {align : Usize} {b : Addr}
    (h : ¬ SPLIT_REMAINDER_MIN ≤ alignmentOffs (ofAddr (mem b)) align)
    (h0 : 0 < alignmentOffs (ofAddr (mem b)) align) :
    alignBlock fuel align b s = shift b (alignmentOffs (ofAddr (mem b)) align) s := by
  unfold alignBlock
  simp only [ge_iff_le, h, ite_false, gt_iff_lt, h0, ite_true]

omit [LawfulWordMem σ] in
/-- `alignBlock` when the payload is aligned already. -/
theorem alignBlock_same {s : State σ} {fuel : Nat} {align : Usize} {b : Addr}
    (h : ¬ SPLIT_REMAINDER_MIN ≤ alignmentOffs (ofAddr (mem b)) align)
    (h0 : ¬ 0 < alignmentOffs (ofAddr (mem b)) align) :
    alignBlock fuel align b s = some (b, s) := by
  unfold alignBlock
  simp only [ge_iff_le, h, ite_false, gt_iff_lt, h0]
  rfl

/-- **The aligned block**: for a block in hand, between two used headers, with `sz` bytes left past
its gap, the block in hand afterwards has at least `sz` bytes, a used header after it and, if the
alignment is a power of two, an aligned payload. It is the only block in hand: the gap is not. It
ends where `b` did, and no word of its payload has changed. -/
theorem alignBlock_spec {s : State σ} {as : List Arena} {xs : List Addr} {b : Addr} {fuel : Nat}
    {sz align : Usize} (h : Inv s as xs [b]) (hn : used s.m (next s.m b) = true)
    (hp : used s.m (prev s.m b) = true) (h48 : 48 ≤ sz.toNat)
    (hsz : sz.toNat + (alignmentOffs (ofAddr (mem b)) align).toNat ≤ (size s.m b).toNat)
    (hf : s.indexed.length + 1 ≤ fuel) :
    ∃ c s' as' xs', alignBlock fuel align b s = some (c, s') ∧ Inv s' as' xs' [c] ∧
      used s'.m (next s'.m c) = true ∧ sz.toNat ≤ (size s'.m c).toNat ∧
      (∀ k, align.toNat = 2 ^ k → (c + 16) % align.toNat = 0) ∧
      s'.indexed.length ≤ s.indexed.length + 1 ∧
      Evolves s as s' as' none none ∧
      b ≤ c ∧ next s'.m c = next s.m b ∧
      ∀ w, c + 16 ≤ w → w < next s.m b → rd s'.m w = rd s.m w := by
  obtain ⟨hr, hub, -⟩ := (h.hand_iff b).1 (by simp)
  have hz := h.layout.real_size hr
  have hb16 := h.layout.header_bounds hr.header
  have hm : (ofAddr (mem b)).toNat = b + 16 := toAddr_ofAddr (by
    rw [mem_eq]; dsimp only [Addr] at *; omega)
  have ho16 : (alignmentOffs (ofAddr (mem b)) align).toNat % 16 = 0 :=
    alignmentOffs_mod16 _ _ (by rw [hm]; dsimp only [Addr] at *; omega)
  have hfr := alignedShift_front (ofAddr (mem b)) align
  rw [hm] at hfr
  have hoal : ∀ k, align.toNat = 2 ^ k →
      (b + 16 + (alignmentOffs (ofAddr (mem b)) align).toNat) % align.toNat = 0 := by
    intro k hk
    have hk64 : k < 64 := by
      have := align.isLt
      rw [hk] at this
      exact (Nat.pow_lt_pow_iff_right (by decide)).1 this
    have hal : align = BitVec.ofNat 64 (2 ^ k) := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk64), hk])
    have := (alignmentOffs_spec (ofAddr (mem b)) k hk64).2
    rw [hm, ← hal, ← hk] at this; exact this
  have hsplit := fun s₁ s₂ => alignBlock_split (s₁ := s₁) (s₂ := s₂) (s := s) (fuel := fuel)
    (align := align) (b := b)
  have hshift := alignBlock_shift (s := s) (fuel := fuel) (align := align) (b := b)
  have hsame := alignBlock_same (s := s) (fuel := fuel) (align := align) (b := b)
  generalize alignmentOffs (ofAddr (mem b)) align = o at *
  obtain ⟨⟨base, len, zs⟩, ha, hb⟩ := id hr
  obtain ⟨L, R, rfl⟩ := List.append_of_mem ha
  obtain ⟨l, r, rfl⟩ := List.append_of_mem (show b ∈ zs from hb)
  by_cases h56 : SPLIT_REMAINDER_MIN ≤ o
  · have h56' : 56 ≤ o.toNat := BitVec.le_def.1 h56
    obtain ⟨g1, g2, g3, -, -⟩ := alignedSplit_spec _ sz.toNat o (by omega) hsz h56' ho16
    obtain ⟨s₁, run1, hI1, ⟨z1, u1, n1, n1', u1', pv, upv⟩, w1, i1, E1⟩ :=
      split_inv (n := o - BLOCK_HEADER) h (.inr (by simp)) (by omega) (by omega) (by omega)
    have e : b + 16 + (o - BLOCK_HEADER).toNat = b + o.toNat := by
      rw [g1]; dsimp only [Addr] at *; omega
    have hL1 := hI1.layout
    have hbr1 := (hI1.free (b := b) (by simp [held])).1
    have hcr1 := (hI1.free (b := b + 16 + (o - BLOCK_HEADER).toNat) (by simp [held])).1
    obtain ⟨s₂, xs₂, run2, hI2, -, i2, k2, p2, -, es, hes, hlog⟩ :=
      attach_spec (bl := some b) (hand := [b + 16 + (o - BLOCK_HEADER).toNat])
        (hI1.perm (List.Perm.swap _ _ _)) ((hI1.perm (List.Perm.swap _ _ _)).coalesced.shrink hL1
          (.inr (by rw [n1]; simp)) (.inl (by rw [pv, upv, hp]))) (by rw [i1]; exact hf)
    have E2 : Evolves s₁ _ s₂ _ none none := .of_keeps k2 p2
      (fun c hc => (hI1.free_stored hc).2) (by rw [hlog]; exact mapped_attached hes.quiet)
    have hcs := ((hI1.hand_iff (b + 16 + (o - BLOCK_HEADER).toNat)).1 (by simp)).2.2
    have fc := k2.fields hcr1.header
    have hz1 := next_eq s₁.m (b + 16 + (o - BLOCK_HEADER).toNat)
    have hz0 := next_eq s.m b
    refine ⟨b + 16 + (o - BLOCK_HEADER).toNat, s₂, _, xs₂, ?_, hI2, ?_, ?_, ?_, ?_,
      (E1.of_unused hub).trans E2, by rw [e]; exact Nat.le_add_right _ _, fc.next.trans n1',
      fun w h1 h2 => ?_⟩
    · rw [hsplit _ _ h56 run1 run2, (k2.fields hbr1.header).next, n1]
    · rw [fc.next, (k2.fields (hL1.next_header hcr1)).used, n1', u1', hn]
    · rw [fc.size]; rw [n1'] at hz1; dsimp only [Addr] at *; omega
    · rw [e, Nat.add_right_comm]; exact hoal
    · rw [← i1]; exact i2
    · rw [p2 _ hcr1 hcs w h1 (by rw [n1'] at hz1; dsimp only [Addr] at *; omega)]
      exact w1 w (by dsimp only [Addr] at *; omega) h2 (by dsimp only [Addr] at *; omega)
        (by dsimp only [Addr] at *; omega)
  by_cases h0 : 0 < o
  · have hnear : Near base b → Near base (b + o.toNat) := fun hnb => by
      have hpl := (h.layout.placed _ ha).2.1
      have h56' : o.toNat < 56 := BitVec.lt_def.1 (BitVec.not_le.1 h56)
      have h0' : 0 < o.toNat := BitVec.lt_def.1 h0
      unfold Near at hnb ⊢
      dsimp only [Addr] at *; omega
    obtain ⟨s', run, hI, ⟨z1, n1, u1⟩, w1, i1, E⟩ := shift_inv h (by simp) (.inl hp) ho16
      (by omega) hnear
    rw [List.erase_cons_head] at hI
    refine ⟨b + o.toNat, s', _, xs, (hshift h56 h0).trans run, hI, by rw [n1, u1, hn],
      by rw [z1]; omega, by rw [Nat.add_right_comm]; exact hoal, by rw [i1]; exact Nat.le_succ _, E,
      Nat.le_add_right _ _, n1, fun w h1 h2 => w1 w (by dsimp only [Addr] at *; omega) h2
        (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)⟩
  · have hoz : o.toNat = 0 := by
      have := h0; rw [BitVec.lt_def] at this; simpa using this
    rw [hoz] at hoal hsz
    exact ⟨b, s, _, xs, hsame h56 h0, h, hn, hsz, hoal, Nat.le_succ _,
      .of_keeps (ps := []) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ _ _ => rfl) (by simp) rfl,
      Nat.le_refl _, rfl, fun _ _ _ => rfl⟩

omit [LawfulWordMem σ] in
/-- `alloc_aligned` of a request that its guard refuses. -/
theorem allocAligned_large {fuel : Nat} {os : Option Addr} {size0 align : Usize}
    (h : ∀ sz, normalizeSize size0 = some sz →
      align > MAX_ALLOCATION ∨ sz > MAX_ALLOCATION - align) (s : State σ) :
    allocAligned fuel os size0 align s = some (none, s) := by
  unfold allocAligned
  cases hs : normalizeSize size0 with
  | none => rfl
  | some sz => simp only [h sz hs, ite_true]; rfl

omit [WordMem σ] [LawfulWordMem σ] in
/-- A step that succeeds hands its result and its state to the rest. -/
theorem bind_run {α β : Type} {x : M σ α} {f : α → M σ β} {s s₁ : State σ} {a : α}
    (h : x s = some (a, s₁)) : (x >>= f) s = f a s₁ := by
  show (x s).bind _ = _
  rw [h]; rfl

omit [LawfulWordMem σ] in
/-- **`alloc_aligned` past its guard**: with the block that `extract_aligned` found, or that `grow`
mapped, `alignBlock`, then the end it shares with `alloc`; or `None` if the OS refused. -/
theorem allocAligned_run {s s₁ : State σ} {fuel : Nat} {os : Option Addr}
    {size0 align sz : Usize} {r : Option Addr} (h : normalizeSize size0 = some sz)
    (hg : ¬ (align > MAX_ALLOCATION ∨ sz > MAX_ALLOCATION - align))
    (h1 : extractAligned fuel sz align s = some (r, s₁)) :
    allocAligned fuel os size0 align s = match r with
      | some b => (alignBlock fuel align b >>= carve fuel sz) s₁
      | none => (grow fuel os (sz + align) s₁).bind fun p => match p.1 with
        | none => some (none, p.2)
        | some b => (alignBlock fuel align b >>= carve fuel sz) p.2 := by
  have key : ∀ b : Addr, ∀ s' : State σ, (do
      let offs := alignmentOffs (ofAddr (mem b)) align
      let mut newBl := b
      if offs ≥ SPLIT_REMAINDER_MIN then
        split newBl (offs - BLOCK_HEADER)
        attach fuel (some newBl)
        newBl := next (← getMem) newBl
      else if offs > 0 then
        newBl ← shift newBl offs
      if size (← getMem) newBl ≥ sz + SPLIT_REMAINDER_MIN then
        split newBl sz
        let rem := next (← getMem) newBl
        attach fuel (some rem)
      withMem fun m => setUsed m newBl
      return some (mem newBl) : M σ (Option Addr)) s' =
      (alignBlock fuel align b >>= carve fuel sz) s' := by
    intro b s'
    unfold alignBlock carve
    dsimp only
    by_cases c1 : SPLIT_REMAINDER_MIN ≤ alignmentOffs (ofAddr (mem b)) align
    · simp only [ge_iff_le, c1, ite_true, bind_assoc, pure_bind]
    · by_cases c2 : 0 < alignmentOffs (ofAddr (mem b)) align
      · simp only [ge_iff_le, c1, ite_false, gt_iff_lt, c2, ite_true]
      · simp only [ge_iff_le, c1, ite_false, gt_iff_lt, c2, pure_bind]
  unfold allocAligned
  rw [h]
  simp only [hg, ite_false]
  rw [bind_run h1]
  cases r with
  | some b => exact key b s₁
  | none =>
    dsimp only
    cases hr : grow fuel os (sz + align) s₁ with
    | none => show (grow fuel os (sz + align) s₁).bind _ = _; rw [hr]; rfl
    | some p =>
      obtain ⟨r, s₂⟩ := p
      rw [bind_run hr]
      cases r with
      | none => rfl
      | some b => exact key b s₂

/-- **Theorem 7, `alloc_aligned`.** As `alloc_spec`, and the payload is a multiple of the alignment.
That clause takes a power of two, `alloc_aligned`'s contract, and needs it
(`allocAligned_spec_needs_power`); the rest holds for any alignment but 0
(`allocAligned_spec_needs_nonzero`). `None` comes only if the normalized size and the alignment add
up to more than `MAX_ALLOCATION` (or the request is above it), or if the OS refused and no block of
the cache or the tree has the normalized size left past its gap. The OS's answer is for the
normalized size plus the alignment. The fuel is two more than the number of indexed nodes: the gap
and the remainder may both be attached. -/
theorem allocAligned_spec {s : State σ} {as : List Arena} {xs : List Addr} {fuel : Nat}
    {os : Option Addr} {size0 align : Usize} (h : Inv s as xs []) (h0 : align ≠ 0)
    (ho : ∀ base sz, os = some base → normalizeSize size0 = some sz →
      sz.toNat + align.toNat ≤ MAX_ALLOCATION.toNat →
      OsAnswer base (growSize (sz + align)).toNat (as.map Arena.span))
    (hf : s.indexed.length + 2 ≤ fuel) :
    ∃ r s' as' xs', allocAligned fuel os size0 align s = some (r, s') ∧ Inv s' as' xs' [] ∧
      s'.indexed.length ≤ s.indexed.length + 2 ∧
      (∀ p k, r = some p → align.toNat = 2 ^ k → p % align.toNat = 0) ∧
      Returned s as s' as' size0.toNat
        ((∀ sz, normalizeSize size0 = some sz →
            MAX_ALLOCATION.toNat < sz.toNat + align.toNat) ∨
          os = none ∧ ∀ sz, normalizeSize size0 = some sz →
            ∀ c ∈ s.mr.toList ++ s.indexed.map headerOf,
              ¬ sz.toNat + (alignmentOffs (ofAddr (mem c)) align).toNat ≤
                (size s.m c).toNat) r := by
  have hself : Evolves s as s as none none :=
    .of_keeps (ps := []) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ _ _ => rfl) (by simp) rfl
  by_cases hg : ∀ sz, normalizeSize size0 = some sz →
      align > MAX_ALLOCATION ∨ sz > MAX_ALLOCATION - align
  · refine ⟨none, s, as, xs, allocAligned_large hg s, h, Nat.le_add_right _ _,
      (fun _ _ e => by cases e),
      .refused (.inl fun sz hs => ?_) rfl rfl rfl rfl hself⟩
    rcases Decidable.em (align > MAX_ALLOCATION) with h1 | h1
    · have := BitVec.lt_def.1 h1; omega
    · have h2 := BitVec.lt_def.1 ((hg sz hs).resolve_left h1)
      rw [gt_iff_lt, BitVec.lt_def] at h1
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by omega))] at h2; omega
  · obtain ⟨sz, hg⟩ := Classical.not_forall.1 hg
    obtain ⟨hs, hg⟩ := Classical.not_imp.1 hg
    obtain ⟨h16, h48, hle, -⟩ := normalized hs
    obtain ⟨-, hsum, hmax⟩ := alloc_aligned_guard sz align (fun e => hg (.inl e))
      (fun e => hg (.inr e))
    obtain ⟨r, s₁, run1, hS, hK⟩ := extractAligned_spec h h0 hmax (Nat.le_of_succ_le hf)
    have fin : ∀ {b : Addr} {s₁ : State σ} {as₁ : List Arena} {xs₁ : List Addr},
        Inv s₁ as₁ xs₁ [b] → used s₁.m (next s₁.m b) = true → used s₁.m (prev s₁.m b) = true →
        sz.toNat + (alignmentOffs (ofAddr (mem b)) align).toNat ≤ (size s₁.m b).toNat →
        s₁.indexed.length ≤ s.indexed.length → Evolves s as s₁ as₁ none none → ∀ why : Prop,
        ∃ r s' as' xs', (alignBlock fuel align b >>= carve fuel sz) s₁ = some (r, s') ∧
          Inv s' as' xs' [] ∧ s'.indexed.length ≤ s.indexed.length + 2 ∧
          (∀ p k, r = some p → align.toNat = 2 ^ k → p % align.toNat = 0) ∧
          Returned s as s' as' size0.toNat why r := by
      intro b s₁ as₁ xs₁ hI hn hp hfit hi E1 why
      obtain ⟨c, s₂, as₂, xs₂, run2, hI2, hn2, hz2, hal, hi2, E2, -⟩ :=
        alignBlock_spec (fuel := fuel) hI hn hp h48 hfit (by omega)
      obtain ⟨s', as', xs', run3, hI', hP, hi3, E3⟩ := carve_spec (fuel := fuel) hI2 hn2 h16 h48 hz2
        (by omega)
      obtain ⟨hr2, hu2, -⟩ := (hI2.hand_iff c).1 (by simp)
      have := hI2.layout.header_bounds hr2.header
      exact ⟨_, s', as', xs', (bind_run run2).trans run3, hI', by omega,
        fun p k e hk => by rw [← Option.some.inj e]; exact hal k hk,
        .of_carve (E1.trans E2) hu2 hP hle (by dsimp only [Addr] at *; omega) E3⟩
    rw [allocAligned_run hs hg run1]
    cases r with
    | some b =>
      obtain ⟨⟨xs₁, hI⟩, hn, hp, hfit, hz, -, E1⟩ := searched_found h hS hK
      exact fin hI hn hp (by rw [hz]; exact hfit) hK.indexed E1 _
    | none =>
      obtain ⟨hno, hI, ⟨e1, e2, e3⟩, E1⟩ := searched_nothing h hS hK
      cases os with
      | none =>
        exact ⟨none, s₁, as, xs, by rw [grow_none]; rfl, hI, by rw [e2]; exact Nat.le_add_right _ _,
          (fun _ _ e => by cases e),
          .refused (.inr ⟨rfl, fun sz' h' => by rw [hs] at h'; cases h'; exact hno⟩) rfl e1 e2 e3
            E1⟩
      | some base =>
        obtain ⟨s₂, run2, hI2, hfit, hp, hn, i2, E2⟩ :=
          grow_inv fuel hI (sz := sz + align) (by rw [hsum]; omega) (ho base sz rfl hs hmax)
        have := alignmentOffs_lt (ofAddr (mem (base + 16))) align h0
        rw [run2]
        exact fin hI2 hn hp (by omega) (by rw [i2, e2]; exact Nat.le_refl _) (E1.trans E2) _

/-! ## Theorem 7, `free` -/

/-- **`coalesce_block`, then `attach`**: a block alone in hand goes back to the stores. The cache
then holds a free block that covers it, and the used blocks are as they were, sizes included. The
fuel is one more than the number of indexed nodes. -/
theorem putBack_spec {s : State σ} {as : List Arena} {xs : List Addr} {fuel : Nat} {b : Addr}
    (h : Inv s as xs [b]) (hf : s.indexed.length + 1 ≤ fuel) :
    ∃ s' as' xs' c, (coalesceBlock fuel b >>= fun c => attach fuel (some c)) s = some ((), s') ∧
      Inv s' as' xs' [] ∧ (s'.mr = some c ∧ c ≤ b ∧ next s.m b ≤ next s'.m c) ∧
      s'.indexed.length ≤ s.indexed.length + 1 ∧
      (∀ x, Real as x → used s.m x = true → size s'.m x = size s.m x) ∧
      Evolves s as s' as' none none := by
  obtain ⟨hbr, -⟩ := h.free (b := b) (by simp [held])
  obtain ⟨s₁, xs₁, c, L, R, base, len, l, r, run1, e, hc, hnc, hI2, -, -, hco, hi1, hk1, hb1, e₁,
    e₂, hD1, hD2, hlog1⟩ := coalesceBlock_spec h (Nat.le_of_succ_le hf)
  obtain ⟨s₂, xs₂, run2, hI3, hmr, hi2, hkh, hkp, -, es, hes, hlog2⟩ :=
    attach_spec (bl := some c) (hand := []) hI2 hco (Nat.le_trans (Nat.succ_le_succ hi1) hf)
  have E2 : Evolves s as s₁ (L ++ ⟨base, len, l ++ c :: r⟩ :: R) none none := by
    refine ⟨fun x hx hu _ => ?_, fun x hx hu => .inr ?_, fun hm => ?_, fun hb => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hk1 x hx hu
      exact ⟨h1, h2, by rw [h3]; exact Nat.le_refl _, h4⟩
    · obtain ⟨h1, h2⟩ := hb1 x hx
      exact ⟨h1, h2 ▸ hu⟩
    · rw [e] at hm
      rw [span_edit, hm, hlog1]
      have q1 := fun h => (hD1 h).quiet
      have q2 := fun h => (hD2 h).quiet
      split <;> split <;> simp_all [mapped, mappedStep]
    · rw [e] at hb; exact fronts_edit (fun h => h.head (by
        cases l with
        | nil => rw [hc]; unfold prevFree; cases used s.m (prev s.m b) <;> rfl
        | cons x l => rfl)) hb
  have E3 : Evolves s₁ _ s₂ _ none none := .of_keeps hkh hkp
    (fun c hc => (hI2.free_stored hc).2) (by rw [hlog2]; exact mapped_attached hes.quiet)
  have hcr := ((hI2.hand_iff c).1 (by simp)).1
  have hz1 := next_eq s.m b
  refine ⟨s₂, _, xs₂, c, (bind_run run1).trans run2, hI3, ⟨hmr, ?_, ?_⟩,
    Nat.le_trans hi2 (Nat.succ_le_succ hi1), fun x hx hu => ?_, E2.trans E3⟩
  · rw [hc]; split
    · exact Nat.le_refl _
    · obtain ⟨a, ha, hba⟩ := hbr
      have := (h.layout.tiled a ha).prev_bound hba
      dsimp only [Addr] at *; omega
  · rw [(hkh.fields hcr.header).next, hnc]
    split
    · exact Nat.le_refl _
    · rw [next_eq _ (next s.m b)]; dsimp only [Addr] at *; omega
  · obtain ⟨h1, -, h3, -⟩ := hk1 x hx hu
    exact (hkh.fields h1.header).size.trans (BitVec.eq_of_toNat_eq (by rw [h3]))

/-- **Theorem 7, `free`.** From the invariant with nothing in hand, `free` of a live payload
succeeds and keeps it. The block, now unused or absorbed by the one before, is part of the free
block that the cache then holds. Every other live allocation keeps its data (theorem 8), and no
block became used. The fuel is one more than the number of indexed nodes. -/
theorem free_spec {s : State σ} {as : List Arena} {xs : List Addr} {fuel n : Nat} {p : Addr}
    (h : Inv s as xs []) (hp : Payload s.m as p n) (hf : s.indexed.length + 1 ≤ fuel) :
    ∃ s' as' xs' c, free fuel p s = some ((), s') ∧ Inv s' as' xs' [] ∧
      (s'.mr = some c ∧ c ≤ headerOf p ∧ next s.m (headerOf p) ≤ next s'.m c) ∧
      ¬ (Real as' (headerOf p) ∧ used s'.m (headerOf p) = true) ∧
      s'.indexed.length ≤ s.indexed.length + 1 ∧
      Evolves s as s' as' (some (headerOf p)) none := by
  obtain ⟨hI1, E1⟩ := setUnused_inv h hp.real hp.used
  obtain ⟨s', as', xs', c, run, hI, ⟨h1, h2, h3⟩, hi, -, E2⟩ := putBack_spec hI1 hf
  refine ⟨s', as', xs', c, ?_, hI, ⟨h1, h2, ?_⟩, fun ⟨h4, h5⟩ => ?_, hi, E1.trans E2⟩
  · unfold free
    rw [bind_run (show withMem _ s = some ((), _) from rfl)]; exact run
  · rw [← next_setUnused s.m (headerOf p) (headerOf p)]; exact h3
  · obtain ⟨-, h6⟩ := (E2.back _ h4 h5).resolve_left (by simp)
    change used (setUnused s.m (headerOf p)) (headerOf p) = true at h6
    rw [used_setUnused_self] at h6; cases h6

/-! ## Each condition is needed

Runs of the model, computed by the kernel. The conditions on the OS's answer and that `free`'s
pointer is live have theirs in `Mem/Run.lean` (`run_good_needs_answer`, `run_good_needs_live`). -/

/-- An allocation of the block 65552 of `cexUsed`, which was in use, is not one that `Returned`
describes. -/
private theorem not_returned_used {size : Nat} {why : Prop} {s' : State Mem} {as' : List Arena}
    (h : Returned cexUsed [⟨65536, 65536, [65552]⟩] s' as' size why (some 65568)) : False := by
  cases h with
  | payload _ _ h _ => exact h ⟨real_iff.2 (by decide +kernel), by decide +kernel⟩

/-- **`alloc_spec` needs the invariant**: with a block in use cached, `alloc` returns it again. -/
theorem alloc_spec_needs_inv :
    (¬ ∃ xs hand, Inv cexUsed [⟨65536, 65536, [65552]⟩] xs hand) ∧
      cexUsed.indexed.length + 1 ≤ 1 ∧
      ∃ r s', alloc 1 none 48 cexUsed = some (r, s') ∧
        ∀ as' why, ¬ Returned cexUsed [⟨65536, 65536, [65552]⟩] s' as' 48 why r :=
  ⟨cexUsed_not_inv, by decide +kernel, _, _, rfl, fun _ _ => not_returned_used⟩

/-- **`allocAligned_spec` needs the invariant**, as `alloc_spec_needs_inv`, with alignment 16. -/
theorem allocAligned_spec_needs_inv :
    (¬ ∃ xs hand, Inv cexUsed [⟨65536, 65536, [65552]⟩] xs hand) ∧ (16 : Usize) ≠ 0 ∧
      cexUsed.indexed.length + 2 ≤ 2 ∧
      ∃ r s', allocAligned 2 none 48 16 cexUsed = some (r, s') ∧
        ∀ as' why, ¬ Returned cexUsed [⟨65536, 65536, [65552]⟩] s' as' 48 why r :=
  ⟨cexUsed_not_inv, by decide, by decide +kernel, _, _, rfl, fun _ _ => not_returned_used⟩

/-- **`free_spec` needs the invariant**: with the block in use cached already, `free` puts it in the
tree and caches it again. -/
theorem free_spec_needs_inv :
    (¬ ∃ xs hand, Inv cexUsed [⟨65536, 65536, [65552]⟩] xs hand) ∧
      Payload cexUsed.m [⟨65536, 65536, [65552]⟩] 65568 48 ∧ cexUsed.indexed.length + 1 ≤ 1 ∧
      ∃ s', free 1 65568 cexUsed = some ((), s') ∧ ¬ ∃ as' xs', Inv s' as' xs' [] :=
  ⟨cexUsed_not_inv, ⟨rfl, real_iff.2 (by decide +kernel), by decide +kernel, by decide +kernel⟩,
    by decide +kernel, _, rfl, fun ⟨_, _, hI⟩ =>
      (hI.distinct.1 65552 (by decide +kernel)).1 (by decide +kernel)⟩

/-- On an empty tree, 65536 is an answer as `OsAnswer` asks for 100 bytes with a small alignment.
For the two theorems below. -/
private theorem first_answer {align : Usize} (h : growSize (112 + align) = 65536) (base : Addr)
    (sz : Usize) (e : some 65536 = some base) (hs : normalizeSize 100 = some sz) :
    OsAnswer base (growSize (sz + align)).toNat (([] : List Arena).map Arena.span) := by
  cases e
  rw [show normalizeSize 100 = some 112 by decide +kernel] at hs
  cases hs
  rw [h]
  exact ⟨by decide, by decide, by simp⟩

/-- 48 is no power of two. Also for `Mem/Run.lean`'s and `Mem/Router.lean`'s theorems. -/
theorem not_power_48 : ¬ ∃ k, (48 : Usize).toNat = 2 ^ k := fun ⟨k, hk⟩ => by
  change 48 = 2 ^ k at hk
  by_cases h : k < 6
  · have : ∀ k < 6, 48 ≠ 2 ^ k := by decide
    exact this k h hk
  · have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_lt h)
    omega

/-- **The alignment clause of `allocAligned_spec` needs a power of two.** From an empty tree, 100
bytes aligned to 48 come back at 65600, 32 past a multiple of 48. -/
theorem allocAligned_spec_needs_power :
    Inv (State.empty : State Mem) [] [] [] ∧ (48 : Usize) ≠ 0 ∧
      (∀ base sz, some 65536 = some base → normalizeSize 100 = some sz →
        sz.toNat + (48 : Usize).toNat ≤ MAX_ALLOCATION.toNat →
        OsAnswer base (growSize (sz + 48)).toNat (([] : List Arena).map Arena.span)) ∧
      (State.empty : State Mem).indexed.length + 2 ≤ 2 ∧ (¬ ∃ k, (48 : Usize).toNat = 2 ^ k) ∧
      ∃ s', allocAligned 2 (some 65536) 100 48 (State.empty : State Mem) = some (some 65600, s') ∧
        ¬ 65600 % (48 : Usize).toNat = 0 :=
  ⟨inv_empty, by decide, fun b sz e hs _ => first_answer (by decide +kernel) b sz e hs,
    Nat.le_refl _, not_power_48, _, rfl, by decide⟩

/-- **`allocAligned_spec` needs an alignment that is not 0.** From an empty tree, with alignment 0,
the gap wraps to `2^64 - 65568`, and the payload returned, at `2^64`, is no block's. -/
theorem allocAligned_spec_needs_nonzero :
    Inv (State.empty : State Mem) [] [] [] ∧
      (∀ base sz, some 65536 = some base → normalizeSize 100 = some sz →
        sz.toNat + (0 : Usize).toNat ≤ MAX_ALLOCATION.toNat →
        OsAnswer base (growSize (sz + 0)).toNat (([] : List Arena).map Arena.span)) ∧
      (State.empty : State Mem).indexed.length + 2 ≤ 2 ∧
      ∃ s', allocAligned 2 (some 65536) 100 0 (State.empty : State Mem) =
          some (some 18446744073709551616, s') ∧
        ¬ ∃ as' xs' why, Inv s' as' xs' [] ∧
          Returned (State.empty : State Mem) [] s' as' 100 why (some 18446744073709551616) := by
  refine ⟨inv_empty, fun b sz e hs _ => first_answer (by decide +kernel) b sz e hs,
    Nat.le_refl _, _, rfl, fun ⟨as', xs', why, hI, hR⟩ => ?_⟩
  cases hR with
  | payload hp _ _ _ =>
    have := (hI.layout.header_bounds hp.real.header).2.2
    exact absurd this (by decide)

end Oris.Mem
