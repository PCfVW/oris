-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Ops

/-!
# The memory layer: every run of a program

Step 6a of the memory layer (`Lean/docs/memory-layer.md`, theorem 8 of §4, and §17), over any
memory with the two laws: the induction over every sequence of `alloc`, `alloc_aligned`, `free` and
writes of the program.

- **A run** (`run`) is a list of operations (`Op`) on a `World`: the model's state, and beside it
  two records of what the program knows, its live allocations and the words it wrote.
- **The contracts** (`Meets`): `free` of a live pointer, an alignment that is not 0, writes inside
  live allocations, and an OS that answers with fresh pages.
- **The headline theorem** (`run_good`): from an empty `Tree`, a run whose operations each meet
  their contract never gets stuck, and ends in a state where the invariant holds, the live
  allocations are used blocks' payloads, and every word the program wrote in them is still there
  (`Good`).
- **Live allocations do not overlap** (`Good.apart`), and **nothing leaks** (`Good.no_leak`): once
  everything is freed, each arena is one free block.

`realloc`, `realloc_aligned`, `resize` and `purge` are not yet operations of a run (steps 6b and 7).
-/

namespace Oris.Mem

open Oris.Arith (Usize MAX_ALLOCATION growSize normalizeSize)
open Oris.RB.Heap (Addr null)

variable {σ : Type} [WordMem σ]

/-! ## Runs -/

/-- One step of a program. `os` is what the OS answers if the operation asks for memory, `None` for
a refusal. If the operation asks for nothing, it is not read, and `None` describes the same run. -/
inductive Op where
  /-- `Tree::alloc(size)`. -/
  | alloc (os : Option Addr) (size : Usize)
  /-- `Tree::alloc_aligned(size, align)`. -/
  | allocAligned (os : Option Addr) (size align : Usize)
  /-- `Tree::free(ptr)`. -/
  | free (ptr : Addr)
  /-- The program writes the word `v` at `a`. -/
  | write (a : Addr) (v : Word)

/-- The model's state, and beside it what the program knows (ghost state: `tree.rs` keeps none of
it). -/
structure World (σ : Type) where
  /-- The model's state. -/
  s : State σ
  /-- The live allocations: each pointer returned and not yet freed, with the size asked for. -/
  live : List (Addr × Nat)
  /-- The last word the program wrote at an address since the allocation there was made; `none` if
  it has written nothing. Outside the live allocations it means nothing: `free` leaves it as it
  is. -/
  wrote : Addr → Option Word

/-- The start: `Tree::new()`, nothing allocated, nothing written. -/
def World.empty : World σ := ⟨State.empty, [], fun _ => none⟩

/-- What the program knows after an allocation of `size` bytes that left the state `s'`: with a
pointer, one more live allocation, in which it has written nothing. -/
def World.returned (w : World σ) (s' : State σ) (size : Usize) : Option Addr → World σ
  | none => { w with s := s' }
  | some p => ⟨s', (p, size.toNat) :: w.live,
      fun a => if p ≤ a ∧ a < p + size.toNat then none else w.wrote a⟩

/-- One operation: the model's, and what the program then knows. `none` only if the fuel runs
out. -/
def step (fuel : Nat) (w : World σ) : Op → Option (World σ)
  | .alloc os size => (alloc fuel os size w.s).map fun p => w.returned p.2 size p.1
  | .allocAligned os size align =>
    (allocAligned fuel os size align w.s).map fun p => w.returned p.2 size p.1
  | .free ptr => (free fuel ptr w.s).map fun p =>
    { w with s := p.2, live := w.live.filter fun x => x.1 != ptr }
  | .write a v => (write a v w.s).map fun p =>
    { w with s := p.2, wrote := fun x => if x = a then some v else w.wrote x }

/-- The operations one after another. -/
def run (fuel : Nat) : World σ → List Op → Option (World σ)
  | w, [] => some w
  | w, op :: ops => (step fuel w op).bind fun w' => run fuel w' ops

/-! ## The contracts -/

/-- **The contract of one operation**, in the world where it is called.
- `alloc`, `alloc_aligned`: an answer of the OS is as `OsAnswer` says, for the bytes `grow` asks
  for and the regions the log says are mapped, even where the operation does not ask (`os` can then
  be `None`). Any size will do.
- `alloc_aligned`: the alignment is not 0. The Rust's contract asks for a power of two, which only
  the alignment of the payload needs (`allocAligned_spec`).
- `free`: a live pointer.
- A write: inside a live allocation. Addresses are those of words: for an `a` that is not a multiple
  of 8 the model's write is not the machine's. -/
def Meets (w : World σ) : Op → Prop
  | .alloc os size => ∀ base sz, os = some base → normalizeSize size = some sz →
      OsAnswer base (growSize sz).toNat (mapped w.s.log)
  | .allocAligned os size align => align ≠ 0 ∧
      ∀ base sz, os = some base → normalizeSize size = some sz →
        sz.toNat + align.toNat ≤ MAX_ALLOCATION.toNat →
        OsAnswer base (growSize (sz + align)).toNat (mapped w.s.log)
  | .free ptr => ∃ n, (ptr, n) ∈ w.live
  | .write a _ => ∃ p n, (p, n) ∈ w.live ∧ p ≤ a ∧ a < p + n

/-- **Every operation of the run meets its contract** when its turn comes. -/
def Allowed (fuel : Nat) : World σ → List Op → Prop
  | _, [] => True
  | w, op :: ops => Meets w op ∧ ∀ w', step fuel w op = some w' → Allowed fuel w' ops

/-! ## What holds after every run -/

/-- `Good`, with its ghost state named: the arenas `as` and the list's elements `xs`. -/
structure GoodAt (w : World σ) (as : List Arena) (xs : List Addr) : Prop where
  /-- The invariant, with nothing in hand. -/
  inv : Inv w.s as xs []
  /-- The arenas are the regions that the log says are mapped. -/
  arenas : as.map Arena.span = mapped w.s.log
  /-- Each has a real block. -/
  blocks : ∀ a ∈ as, a.blocks ≠ []
  /-- A live allocation is the payload of a used block, of at least the size asked for. -/
  live : ∀ x ∈ w.live, Payload w.s.m as x.1 x.2
  /-- No pointer is live twice. -/
  once : (w.live.map Prod.fst).Nodup
  /-- **Nothing leaks**: a used block is a live allocation's. -/
  all : ∀ b, Real as b → used w.s.m b = true → mem b ∈ w.live.map Prod.fst
  /-- **The program's data is there**: in a live allocation, the last word written. -/
  data : ∀ x ∈ w.live, ∀ a, x.1 ≤ a → a < x.1 + x.2 → ∀ v, w.wrote a = some v → rd w.s.m a = v

/-- **What holds after every run** (`run_good`): `GoodAt`, for some arenas and some list. -/
def Good (w : World σ) : Prop := ∃ as xs, GoodAt w as xs

/-- **Live allocations do not overlap.** -/
theorem Good.apart {w : World σ} (h : Good w) {x y : Addr × Nat} (hx : x ∈ w.live)
    (hy : y ∈ w.live) (hne : x ≠ y) : x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1 := by
  obtain ⟨_, _, h⟩ := h
  refine (h.live x hx).apart h.inv.layout (h.live y hy) fun e => hne ?_
  have hp := List.pairwise_map.1 h.once
  generalize w.live = l at hx hy hp
  induction hp with
  | nil => cases hx
  | cons hz _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · rfl
    · exact absurd e (hz y hy')
    · exact absurd e.symm (hz x hx')
    · exact ih hx' hy'

/-- **Nothing leaks**: with no live allocation, each arena is one block, and it is free. -/
theorem Good.no_leak {w : World σ} (h : Good w) (h0 : w.live = []) :
    ∃ as xs, Inv w.s as xs [] ∧ as.map Arena.span = mapped w.s.log ∧
      ∀ a ∈ as, ∃ b, a.blocks = [b] ∧ used w.s.m b = false := by
  obtain ⟨as, xs, h⟩ := h
  have hf : ∀ b, Real as b → used w.s.m b = false := fun b hb => by
    cases hu : used w.s.m b with
    | false => rfl
    | true => have := h.all b hb hu; simp [h0] at this
  refine ⟨as, xs, h.inv, h.arenas, fun a ha => ?_⟩
  cases e : a.blocks with
  | nil => exact absurd e (h.blocks a ha)
  | cons x r =>
    cases r with
    | nil => exact ⟨x, rfl, hf x ⟨a, ha, by simp [e]⟩⟩
    | cons y r =>
      have ht := h.inv.layout.tiled a ha
      rw [e] at ht
      obtain ⟨-, -, -, B, hB⟩ := Tiled.around (l := []) ht
      have hn : next w.s.m x = y := (List.cons.inj hB).1.symm
      have := h.inv.coalesced x ⟨a, ha, by simp [e]⟩ (hf x ⟨a, ha, by simp [e]⟩)
        (by rw [hn]; exact hf y ⟨a, ha, by simp [e]⟩)
      simp at this

/-! ## The induction -/

/-- What the program knows after an allocation agrees with the state it left. -/
theorem GoodAt.returned {w : World σ} {as as' : List Arena} {xs xs' : List Addr} {s' : State σ}
    {size : Usize} {why : Prop} {r : Option Addr} (h : GoodAt w as xs)
    (hI : Inv s' as' xs' []) (hR : Returned w.s as s' as' size.toNat why r) :
    GoodAt (w.returned s' size r) as' xs' := by
  cases hR with
  | refused _ _ _ _ _ hE =>
    refine ⟨hI, hE.arenas h.arenas, hE.blocks h.blocks,
      fun x hx => ((h.live x hx).evolves hE (by simp)).1, h.once,
      fun b hb hu => ?_, fun x hx a h1 h2 v hv => ?_⟩
    · obtain ⟨h1, h2⟩ := (hE.back b hb hu).resolve_left (by simp)
      exact h.all b h1 h2
    · rw [← h.data x hx a h1 h2 v hv]
      exact ((h.live x hx).evolves hE (by simp)).2 a h1 h2
  | @payload p hp _ hnew hE =>
    have hne : ∀ x ∈ w.live, x.1 ≠ p := fun x hx e => hnew (by
      have := h.live x hx; rw [e] at this; exact ⟨this.real, this.used⟩)
    have hlive := fun x hx => (h.live x hx).evolves hE (by simp)
    refine ⟨hI, hE.arenas h.arenas, hE.blocks h.blocks, fun x hx => ?_, ?_,
      fun b hb hu => ?_, fun x hx a h1 h2 v hv => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact hp
      · exact (hlive x hx).1
    · refine List.nodup_cons.2 ⟨fun hm => ?_, h.once⟩
      obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
      exact hne x hx e
    · rcases hE.back b hb hu with e | ⟨h1, h2⟩
      · refine List.mem_cons.2 (.inl ?_)
        rw [← Option.some.inj e]; exact hp.block
      · exact List.mem_cons_of_mem _ (h.all b h1 h2)
    · change (if p ≤ a ∧ a < p + size.toNat then none else w.wrote a) = some v at hv
      split at hv
      · cases hv
      · next hout =>
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd ⟨h1, h2⟩ hout
        · rw [← h.data x hx a h1 h2 v hv]
          exact (hlive x hx).2 a h1 h2

variable [LawfulWordMem σ]

/-- **One operation that meets its contract** succeeds and keeps `Good`. It indexes at most two
more nodes (`alloc_aligned`'s gap and its remainder). -/
theorem step_good {w : World σ} {op : Op} {fuel : Nat} (h : Good w) (hm : Meets w op)
    (hf : w.s.indexed.length + 2 ≤ fuel) :
    ∃ w', step fuel w op = some w' ∧ Good w' ∧
      w'.s.indexed.length ≤ w.s.indexed.length + 2 := by
  obtain ⟨as, xs, h⟩ := h
  have len : ∀ (s' : State σ) (size : Usize) (r : Option Addr), (w.returned s' size r).s = s' :=
    fun _ _ r => by cases r <;> rfl
  cases op with
  | alloc os size =>
    obtain ⟨r, s', as', xs', e, hI, hi, hR⟩ := alloc_spec (fuel := fuel) h.inv
      (fun base sz h1 h2 => by rw [h.arenas]; exact hm base sz h1 h2) (Nat.le_of_succ_le hf)
    exact ⟨_, by simp only [step, e, Option.map_some], ⟨as', xs', h.returned hI hR⟩,
      by rw [len]; omega⟩
  | allocAligned os size align =>
    obtain ⟨h0, hm⟩ := hm
    obtain ⟨r, s', as', xs', e, hI, hi, -, hR⟩ := allocAligned_spec h.inv h0
      (fun base sz h1 h2 h3 => by rw [h.arenas]; exact hm base sz h1 h2 h3) hf
    exact ⟨_, by simp only [step, e, Option.map_some], ⟨as', xs', h.returned hI hR⟩,
      by rw [len]; omega⟩
  | free p =>
    obtain ⟨n, hn⟩ := hm
    have hp := h.live _ hn
    obtain ⟨s', as', xs', c, e, hI, -, hgone, hi, hE⟩ := free_spec h.inv hp (Nat.le_of_succ_le hf)
    have hsub : ∀ {x}, x ∈ w.live.filter (fun x => x.1 != p) ↔ x ∈ w.live ∧ x.1 ≠ p := by
      intro x; simp
    have hlive := fun x (hx : x ∈ w.live ∧ x.1 ≠ p) => (h.live x hx.1).evolves hE fun e => hx.2 (by
      rw [← (h.live x hx.1).block, ← Option.some.inj e]; exact hp.block)
    refine ⟨{ w with s := s', live := w.live.filter fun x => x.1 != p },
      by dsimp only at e; simp only [step, e, Option.map_some],
      ⟨as', xs', hI, hE.arenas h.arenas, hE.blocks h.blocks, fun x hx => (hlive x (hsub.1 hx)).1,
      h.once.sublist (List.filter_sublist.map _), fun b hb hu => ?_, fun x hx a h1 h2 v hv => ?_⟩,
      Nat.le_succ_of_le hi⟩
    · obtain ⟨h1, h2⟩ := (hE.back b hb hu).resolve_left (by simp)
      obtain ⟨x, hx, ex⟩ := List.mem_map.1 (h.all b h1 h2)
      refine List.mem_map.2 ⟨x, hsub.2 ⟨hx, fun e' => hgone ?_⟩, ex⟩
      have : headerOf p = b := by rw [← e', ex]; exact headerOf_mem b
      rw [this]; exact ⟨hb, hu⟩
    · rw [← h.data x (hsub.1 hx).1 a h1 h2 v hv]
      exact (hlive x (hsub.1 hx)).2 a h1 h2
  | write a v =>
    obtain ⟨p, n, hn, h1, h2⟩ := hm
    have hp := h.live _ hn
    have hb := hp.block
    have hz := hp.size
    rw [mem_eq] at hb
    dsimp only at hb hz
    obtain ⟨s', e, hI, hk, hv, hw, hi, hE⟩ := write_inv (a := a) (v := v) h.inv hp.real hp.used
      (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
    refine ⟨{ w with s := s', wrote := fun x => if x = a then some v else w.wrote x },
      by simp only [step, e, Option.map_some],
      ⟨as, xs, hI, hE.arenas h.arenas, h.blocks, fun x hx => ?_, h.once, fun b hb hu => ?_,
        fun x hx c h3 h4 u hu => ?_⟩,
      by show s'.indexed.length ≤ _; rw [hi]; exact Nat.le_add_right _ _⟩
    · have hx := h.live x hx
      have f := hk.fields hx.real.header
      exact ⟨hx.block, hx.real, f.used.trans hx.used, by
        show _ ≤ (size s'.m _).toNat; rw [f.size]; exact hx.size⟩
    · exact h.all b hb ((hk.fields hb.header).used ▸ hu)
    · change (if c = a then some v else w.wrote c) = some u at hu
      split at hu
      · next e => rw [e, ← Option.some.inj hu]; exact hv
      · next e => rw [← h.data x hx c h3 h4 u hu]; exact hw c e

/-- The empty `Tree` is `Good`. -/
theorem good_empty : Good (World.empty : World σ) :=
  ⟨[], [], inv_empty, rfl, by simp, by simp [World.empty], by simp [World.empty],
    fun b hb => by simp [Real] at hb, by simp [World.empty]⟩

/-- The induction, from any `Good` world. -/
theorem run_good_from {fuel : Nat} : ∀ (ops : List Op) {w : World σ}, Good w → Allowed fuel w ops →
    w.s.indexed.length + 2 * ops.length ≤ fuel → ∃ w', run fuel w ops = some w' ∧ Good w'
  | [], w, h, _, _ => ⟨w, rfl, h⟩
  | op :: ops, w, h, ha, hf => by
    rw [List.length_cons] at hf
    obtain ⟨w₁, e, h1, hi⟩ := step_good (fuel := fuel) h ha.1 (by omega)
    obtain ⟨w', e', h'⟩ := run_good_from ops h1 (ha.2 w₁ e) (by omega)
    exact ⟨w', by show (step fuel w op).bind _ = _; rw [e]; exact e', h'⟩

/-- **The headline theorem (theorem 8).** From an empty `Tree`, for any list of allocations, aligned
allocations, frees and writes of the program, each meeting its contract when its turn comes
(`Meets`): the run succeeds, and `Good` holds after it. The invariant holds, every live allocation
is a used block's payload of at least the size asked for, no two overlap (`Good.apart`), each word
the program wrote in them is the last one it wrote there, and every used block is a live
allocation's (`GoodAt.all`), so nothing leaks (`Good.no_leak`). What each operation returns, its
alignment and the reasons for `None`, is in `alloc_spec`, `allocAligned_spec` and `free_spec`. The
fuel, a device of the model, need only be twice the number of operations. -/
theorem run_good {fuel : Nat} {ops : List Op} (ha : Allowed fuel (World.empty : World σ) ops)
    (hf : 2 * ops.length ≤ fuel) :
    ∃ w, run fuel (World.empty : World σ) ops = some w ∧ Good w :=
  run_good_from ops good_empty ha (by simpa [World.empty, State.empty] using hf)

/-! ## Each contract is needed

For each, a run from the empty tree, computed by the kernel, whose operations all meet their
contract, and one more operation that does not, after which `Good` no longer holds. -/

/-- The world after the operations `ops` from an empty tree. For the theorems below. -/
private noncomputable def cexRun (ops : List Op) : World Mem :=
  (run 10 (World.empty : World Mem) ops).getD World.empty

/-- A run whose operations meet their contract leads to a `Good` world. -/
private theorem cexRun_good {ops : List Op} (ha : Allowed 10 (World.empty : World Mem) ops)
    (hf : 2 * ops.length ≤ 10) : Good (cexRun ops) := by
  obtain ⟨w, e, h⟩ := run_good ha hf
  unfold cexRun; rw [e]; exact h

/-- The first operation of each run below: an OS that answers 65536 to a request that fits in one
page. -/
private theorem meets_first {n : Usize} (h : (normalizeSize n).map growSize = some 65536) :
    Meets (World.empty : World Mem) (.alloc (some 65536) n) := fun base sz e hs => by
  cases e
  rw [hs] at h
  rw [Option.some.inj h]
  exact ⟨by decide, by decide, by intro x hx; cases hx⟩

/-- A step that does not run out of fuel, with its result as a term, so that only the kernel
computes it. -/
private theorem step_some {w : World Mem} {op : Op} (h : (step 10 w op).isSome = true) :
    step 10 w op = some ((step 10 w op).getD World.empty) := by
  obtain ⟨w', e⟩ := Option.isSome_iff_exists.1 h
  rw [e]; rfl

/-- What is live after a step, from the step's computation. -/
private theorem live_of_step {w w' : World Mem} {op : Op} {L : List (Addr × Nat)}
    (h : step 10 w op = some w') (e : (step 10 w op).map World.live = some L) : w'.live = L := by
  rw [h] at e; exact Option.some.inj e

/-- **The headline theorem needs `free`'s pointer live.** Freeing 65568 twice: the block is already
cached, and the second `free` puts it in the tree as well. -/
theorem run_good_needs_live :
    let w := cexRun [.alloc (some 65536) 100, .free 65568]
    Good w ∧ ¬ Meets w (.free 65568) ∧
      ∃ w', step 10 w (.free 65568) = some w' ∧ ¬ Good w' := by
  refine ⟨cexRun_good ⟨meets_first (by decide +kernel), fun w' h => ⟨⟨100, ?_⟩, fun _ _ => trivial⟩⟩
    (by decide), ?_, _, step_some (by decide +kernel), fun ⟨_, _, h⟩ => ?_⟩
  · rw [live_of_step h (L := [(65568, 100)]) (by decide +kernel)]; simp
  · rintro ⟨n, hn⟩
    rw [show (cexRun [.alloc (some 65536) 100, .free 65568]).live = [] by decide +kernel] at hn
    simp at hn
  · exact (h.inv.distinct.1 65552 (by decide +kernel)).1 (by decide +kernel)

/-- **The headline theorem needs the program's writes inside live allocations.** The program frees
1000 bytes at 65568, gets 16 bytes at the same address, and writes through the old pointer, 56
bytes in: the word is now the header of the free block after the new allocation. -/
theorem run_good_needs_inside :
    let w := cexRun [.alloc (some 65536) 1000, .free 65568, .alloc none 16]
    Good w ∧ ¬ Meets w (.write (65568 + 56) 1) ∧
      ∃ w', step 10 w (.write (65568 + 56) 1) = some w' ∧ ¬ Good w' := by
  refine ⟨cexRun_good ⟨meets_first (by decide +kernel), fun w' h => ⟨⟨1000, ?_⟩,
    fun _ _ => ⟨fun _ _ e => (by cases e), fun _ _ => trivial⟩⟩⟩ (by decide), ?_, _,
    step_some (by decide +kernel), fun ⟨_, _, h⟩ => ?_⟩
  · rw [live_of_step h (L := [(65568, 1000)]) (by decide +kernel)]; simp
  · rintro ⟨p, n, hn, h1, h2⟩
    rw [show (cexRun [.alloc (some 65536) 1000, .free 65568, .alloc none 16]).live = [(65568, 16)]
      by decide +kernel] at hn
    cases List.mem_singleton.1 hn
    exact absurd h2 (by decide)
  · have h1 := (h.inv.free (b := 65616) (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (by decide +kernel))))).2
    exact absurd h1 (by decide +kernel)

/-- **The headline theorem needs an alignment that is not 0**: `allocAligned_spec_needs_nonzero`'s
run. -/
theorem run_good_needs_nonzero :
    Good (World.empty : World Mem) ∧
      (∀ base sz, some 65536 = some base → normalizeSize 100 = some sz →
        sz.toNat + (0 : Usize).toNat ≤ MAX_ALLOCATION.toNat →
        OsAnswer base (growSize (sz + 0)).toNat (mapped (World.empty : World Mem).s.log)) ∧
      ¬ Meets (World.empty : World Mem) (.allocAligned (some 65536) 100 0) ∧
      ∃ w', step 10 (World.empty : World Mem) (.allocAligned (some 65536) 100 0) = some w' ∧
        ¬ Good w' := by
  refine ⟨good_empty, fun base sz e hs _ => ?_, fun h => h.1 rfl, _,
    step_some (by decide +kernel), fun ⟨_, _, h⟩ => ?_⟩
  · cases e
    rw [show normalizeSize 100 = some 112 by decide +kernel] at hs
    cases hs
    exact ⟨by decide, by decide +kernel, fun x hx => by cases hx⟩
  · have := h.live (18446744073709551616, 100) (by decide +kernel)
    exact absurd (h.inv.layout.header_bounds this.real.header).2.2 (by decide)

/-- **The headline theorem needs the OS's answers disjoint from what is mapped.** Answering 65536
twice, which would do if nothing were mapped: both allocations of 65000 bytes are at 65568. -/
theorem run_good_needs_answer :
    let w := cexRun [.alloc (some 65536) 65000]
    Good w ∧ OsAnswer 65536 (growSize 65008).toNat [] ∧ normalizeSize 65000 = some 65008 ∧
      ¬ Meets w (.alloc (some 65536) 65000) ∧
      ∃ w', step 10 w (.alloc (some 65536) 65000) = some w' ∧ ¬ Good w' := by
  refine ⟨cexRun_good ⟨meets_first (by decide +kernel), fun _ _ => trivial⟩ (by decide),
    ⟨by decide, by decide +kernel, by simp⟩, by decide +kernel, fun h => ?_, _,
    step_some (by decide +kernel), fun ⟨_, _, h⟩ => ?_⟩
  · have := (h 65536 65008 rfl (by decide +kernel)).apart (65536, 65536) (by decide +kernel)
    exact absurd this (by decide +kernel)
  · exact absurd h.once (by decide +kernel)

end Oris.Mem
