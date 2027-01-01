-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Edit
import Oris.Mem.Search

/-!
# The memory layer: `alloc`

Step 6a of the memory layer (`Lean/docs/memory-layer.md`, theorem 7 of §4, and §17), over any
memory with the two laws.

- **A live allocation** is the payload of a used block (`Payload`), and two of them never overlap
  (`Payload.apart`).
- **`alloc`** (`alloc_spec`) returns the payload of a block that was not used, large enough, or
  `None` for one of the two reasons `tree.rs` can have.
- Each keeps the invariant and the data of every other live allocation (`Evolves`): the first
  half of theorem 8.

`carve` is a proof device: the end of `alloc` cut out as a function. The model's `alloc` is shown
equal to it (`alloc_found`, `alloc_grow`).
-/

namespace Oris.Mem

open Oris.Arith (Usize MAX_ALLOCATION MAX_ALLOCATION_toNat SPLIT_REMAINDER_MIN growSize
  normalizeSize normalizeSize_spec)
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

/-- **The shared end returns the block in hand**, used, with at least `sz` bytes, and puts what
remains in the cache. The header after the block must be used: the remainder is attached as it is,
next to it. The one before may be free: `alloc_aligned`'s gap. -/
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
      rw [← n1]; exact this.2.2.1
    obtain ⟨s₂, xs₂, run2, hI2, -, i2, k2, p2, es, hes, hlog⟩ :=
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

end Oris.Mem
