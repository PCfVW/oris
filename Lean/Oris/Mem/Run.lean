-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Realloc
import Oris.Mem.Purge

/-!
# The memory layer: every run of a program

Steps 6a to 7 of the memory layer (`Lean/docs/memory-layer.md`, theorems 8 and 9 of §4, §17 to
§19), over any memory with the two laws: the induction over every sequence of `alloc`,
`alloc_aligned`, `free`, `realloc`, `realloc_aligned`, `resize`, `purge`, writes of the program, and
writes of others outside what is mapped.

- **A run** (`run`) is a list of operations (`Op`) on a `World`: the model's state, and beside it
  two records of what the program knows, its live allocations and the words it wrote.
- **The contracts** (`Meets`): a live pointer for `free` and the three that change a size, an
  alignment that is not 0, writes of words inside live allocations, and an OS that answers with
  fresh pages. What is outside the mapped regions, the memory that `purge` gave back included, may
  change between any two operations (`Op.outside`): what is proven does not depend on it.
- **The headline theorem** (`run_good`): from an empty `Tree`, a run whose operations each meet
  their contract never gets stuck, and ends in a state where the invariant holds, the live
  allocations are used blocks' payloads, and every word the program wrote in them is still there
  (`Good`).
- **Live allocations do not overlap** (`Good.apart`), and **nothing leaks** (`Good.no_leak`): once
  everything is freed, each arena is one free block.
- **`purge` gives back what is idle** (`Good.purge`): after it, each mapped region holds a live
  allocation; and so, once everything is freed, nothing is mapped (`Good.purge_all`).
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
  /-- `Tree::realloc(ptr, size)`. -/
  | realloc (os : Option Addr) (ptr : Addr) (size : Usize)
  /-- `Tree::realloc_aligned(ptr, size, align)`. -/
  | reallocAligned (os : Option Addr) (ptr : Addr) (size align : Usize)
  /-- `Tree::resize(ptr, size)`. -/
  | resize (ptr : Addr) (size : Usize)
  /-- The program writes the word `v` at `a`. -/
  | write (a : Addr) (v : Word)
  /-- `Tree::purge()`. -/
  | purge
  /-- Anyone but `tree.rs`, the program included, writes the word `v` at `a`, outside every mapped
  region: in memory that was never Oris's, or that `purge` has given back. -/
  | outside (a : Addr) (v : Word)

/-- The model's state, and beside it what the program knows (ghost state: `tree.rs` keeps none of
it). -/
structure World (σ : Type) where
  /-- The model's state. -/
  s : State σ
  /-- The live allocations: each pointer returned and not yet freed, with the size last asked for,
  or the one that `resize` returned. -/
  live : List (Addr × Nat)
  /-- The last word the program wrote at an address since the allocation there was made, or before,
  if a reallocation has carried it there; `none` if there is none. Outside the live allocations it
  means nothing: `free` leaves it as it is. -/
  wrote : Addr → Option Word

/-- The start: `Tree::new()`, nothing allocated, nothing written. -/
def World.empty : World σ := ⟨State.empty, [], fun _ => none⟩

/-- What the program knows after an allocation of `size` bytes that left the state `s'`: with a
pointer, one more live allocation, in which it has written nothing. -/
def World.returned (w : World σ) (s' : State σ) (size : Usize) : Option Addr → World σ
  | none => { w with s := s' }
  | some p => ⟨s', (p, size.toNat) :: w.live,
      fun a => if p ≤ a ∧ a < p + size.toNat then none else w.wrote a⟩

/-- What the program knows after a reallocation of `p` to `size` bytes that left the state `s'`:
with a pointer `q`, the allocation is now at `q`, and so is what it had written in it, as far as the
old size and the new one go; past that, nothing. -/
def World.moved (w : World σ) (s' : State σ) (p : Addr) (size : Nat) : Option Addr → World σ
  | none => { w with s := s' }
  | some q => ⟨s', (q, size) :: w.live.filter fun x => x.1 != p,
      fun a => if q ≤ a ∧ a < q + size then
          if ∃ x ∈ w.live, x.1 = p ∧ a < q + x.2 then w.wrote (p + (a - q)) else none
        else w.wrote a⟩

/-- One operation: the model's, and what the program then knows. `none` only if the fuel runs
out. -/
def step (fuel : Nat) (w : World σ) : Op → Option (World σ)
  | .alloc os size => (alloc fuel os size w.s).map fun p => w.returned p.2 size p.1
  | .allocAligned os size align =>
    (allocAligned fuel os size align w.s).map fun p => w.returned p.2 size p.1
  | .free ptr => (free fuel ptr w.s).map fun p =>
    { w with s := p.2, live := w.live.filter fun x => x.1 != ptr }
  | .realloc os ptr size => (realloc fuel os ptr size w.s).map fun p =>
    w.moved p.2 ptr size.toNat p.1
  | .reallocAligned os ptr size align => (reallocAligned fuel os ptr size align w.s).map fun p =>
    w.moved p.2 ptr size.toNat p.1
  | .resize ptr size => (resize fuel ptr size w.s).map fun p => w.moved p.2 ptr p.1.toNat (some ptr)
  | .write a v => (write a v w.s).map fun p =>
    { w with s := p.2, wrote := fun x => if x = a then some v else w.wrote x }
  | .purge => (purge fuel w.s).map fun p => { w with s := p.2 }
  | .outside a v => (write a v w.s).map fun p => { w with s := p.2 }

/-- The operations one after another. -/
def run (fuel : Nat) : World σ → List Op → Option (World σ)
  | w, [] => some w
  | w, op :: ops => (step fuel w op).bind fun w' => run fuel w' ops

/-! ## The contracts -/

/-- **The contract of one operation**, in the world where it is called.
- The four that may allocate: an answer of the OS is as `OsAnswer` says, for the bytes `grow` asks
  for and the regions the log says are mapped, even where the operation does not ask (`os` can then
  be `None`). Any size will do.
- `alloc_aligned`, `realloc_aligned`: the alignment is not 0. The Rust's contract asks for a power
  of two, and `realloc_aligned`'s for a pointer that is a multiple of it, which only the alignment
  of the payload needs (`allocAligned_spec`, `reallocAligned_spec`).
- `free`, `realloc`, `realloc_aligned`, `resize`: a live pointer. Any size will do.
- A write: a word's address, a multiple of 8, inside a live allocation. At another address the
  model's write is not the machine's, and a reallocation, which copies words, would not carry it.
- `purge`: none.
- A write from outside: a word's address, past the sentinels, which the model puts below 64, and in
  no region that the log says is mapped. The proof does not use the multiple of 8: without it, a
  write 4 bytes before a region would reach into it on the machine, and not in the model. -/
def Meets (w : World σ) : Op → Prop
  | .alloc os size => ∀ base sz, os = some base → normalizeSize size = some sz →
      OsAnswer base (growSize sz).toNat (mapped w.s.log)
  | .allocAligned os size align => align ≠ 0 ∧
      ∀ base sz, os = some base → normalizeSize size = some sz →
        sz.toNat + align.toNat ≤ MAX_ALLOCATION.toNat →
        OsAnswer base (growSize (sz + align)).toNat (mapped w.s.log)
  | .free ptr => ∃ n, (ptr, n) ∈ w.live
  | .realloc os ptr size => (∃ n, (ptr, n) ∈ w.live) ∧
      ∀ base sz, os = some base → normalizeSize size = some sz →
        OsAnswer base (growSize sz).toNat (mapped w.s.log)
  | .reallocAligned os ptr size align => (∃ n, (ptr, n) ∈ w.live) ∧ align ≠ 0 ∧
      ∀ base sz, os = some base → normalizeSize size = some sz →
        sz.toNat + align.toNat ≤ MAX_ALLOCATION.toNat →
        OsAnswer base (growSize (sz + align)).toNat (mapped w.s.log)
  | .resize ptr _ => ∃ n, (ptr, n) ∈ w.live
  | .write a _ => a % 8 = 0 ∧ ∃ p n, (p, n) ∈ w.live ∧ p ≤ a ∧ a < p + n
  | .purge => True
  | .outside a _ => a % 8 = 0 ∧ 64 ≤ a ∧ ∀ r ∈ mapped w.s.log, a < r.1 ∨ r.1 + r.2 ≤ a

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
  /-- Each has a real block, the first one 16 or 48 bytes after its base. -/
  fronts : ∀ a ∈ as, a.Fronted
  /-- A live allocation is the payload of a used block, of at least the size asked for. -/
  live : ∀ x ∈ w.live, Payload w.s.m as x.1 x.2
  /-- No pointer is live twice. -/
  once : (w.live.map Prod.fst).Nodup
  /-- **Nothing leaks**: a used block is a live allocation's. -/
  all : ∀ b, Real as b → used w.s.m b = true → mem b ∈ w.live.map Prod.fst
  /-- **The program's data is there**: in a live allocation, the last word written. -/
  data : ∀ x ∈ w.live, ∀ a, x.1 ≤ a → a < x.1 + x.2 → ∀ v, w.wrote a = some v → rd w.s.m a = v
  /-- What it wrote, it wrote at addresses of words. -/
  words : ∀ a v, w.wrote a = some v → a % 8 = 0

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

/-- **An arena is idle or holds a live allocation**: nothing leaks, and no two free blocks are
neighbours. -/
theorem GoodAt.idle_or_live {w : World σ} {as : List Arena} {xs : List Addr} (h : GoodAt w as xs)
    {a : Arena} (ha : a ∈ as) :
    Idle w.s.m a ∨ ∃ x ∈ w.live, a.base ≤ x.1 ∧ x.1 + x.2 ≤ a.base + a.len := by
  by_cases hu : ∃ b ∈ a.blocks, used w.s.m b = true
  · obtain ⟨b, hb, hu⟩ := hu
    obtain ⟨x, hx, e⟩ := List.mem_map.1 (h.all b ⟨a, ha, hb⟩ hu)
    have hp := h.live x hx
    have hxb : headerOf x.1 = b := by rw [e]; exact headerOf_mem b
    have h1 := hp.size
    have h2 := (h.inv.layout.tiled a ha).next_bound hb
    have h3 := (h.inv.layout.tiled a ha).bounds b (by simp [hb])
    rw [hxb] at h1
    rw [next_eq] at h2
    rw [mem_eq] at e
    exact .inr ⟨x, hx, by dsimp only [Addr] at *; omega, by dsimp only [Addr] at *; omega⟩
  · have hf : ∀ b ∈ a.blocks, used w.s.m b = false := fun b hb => by
      cases e : used w.s.m b with
      | false => rfl
      | true => exact absurd ⟨b, hb, e⟩ hu
    left
    cases e : a.blocks with
    | nil => obtain ⟨b, hb, -⟩ := h.fronts a ha; rw [e] at hb; cases hb
    | cons x r =>
      cases r with
      | nil => exact ⟨x, e, hf x (by simp [e])⟩
      | cons y r =>
        have ht := h.inv.layout.tiled a ha
        rw [e] at ht
        obtain ⟨-, -, -, B, hB⟩ := Tiled.around (l := []) ht
        have hn : next w.s.m x = y := (List.cons.inj hB).1.symm
        have := h.inv.coalesced x ⟨a, ha, by simp [e]⟩ (hf x (by simp [e]))
          (by rw [hn]; exact hf y (by simp [e]))
        simp at this

/-- **Nothing leaks**: with no live allocation, each arena is one block, and it is free. -/
theorem Good.no_leak {w : World σ} (h : Good w) (h0 : w.live = []) :
    ∃ as xs, Inv w.s as xs [] ∧ as.map Arena.span = mapped w.s.log ∧ ∀ a ∈ as, Idle w.s.m a := by
  obtain ⟨as, xs, h⟩ := h
  refine ⟨as, xs, h.inv, h.arenas, fun a ha => (h.idle_or_live ha).resolve_right ?_⟩
  rintro ⟨x, hx, -⟩
  rw [h0] at hx; cases hx

/-! ## The induction -/

/-- An operation that keeps every allocation and makes none keeps `GoodAt`. -/
theorem GoodAt.evolved {w : World σ} {as as' : List Arena} {xs xs' : List Addr} {s' : State σ}
    (h : GoodAt w as xs) (hI : Inv s' as' xs' []) (hE : Evolves w.s as s' as' none none) :
    GoodAt { w with s := s' } as' xs' := by
  refine ⟨hI, hE.arenas h.arenas, hE.fronts h.fronts,
    fun x hx => ((h.live x hx).evolves hE (by simp)).1, h.once,
    fun b hb hu => ?_, fun x hx a h1 h2 v hv => ?_, h.words⟩
  · obtain ⟨h1, h2⟩ := (hE.back b hb hu).resolve_left (by simp)
    exact h.all b h1 h2
  · rw [← h.data x hx a h1 h2 v hv]
    exact ((h.live x hx).evolves hE (by simp)).2 a h1 h2

/-- What the program knows after an allocation agrees with the state it left. -/
theorem GoodAt.returned {w : World σ} {as as' : List Arena} {xs xs' : List Addr} {s' : State σ}
    {size : Usize} {why : Prop} {r : Option Addr} (h : GoodAt w as xs)
    (hI : Inv s' as' xs' []) (hR : Returned w.s as s' as' size.toNat why r) :
    GoodAt (w.returned s' size r) as' xs' := by
  cases hR with
  | refused _ _ _ _ _ hE => exact h.evolved hI hE
  | @payload p hp _ hnew hE =>
    have hne : ∀ x ∈ w.live, x.1 ≠ p := fun x hx e => hnew (by
      have := h.live x hx; rw [e] at this; exact ⟨this.real, this.used⟩)
    have hlive := fun x hx => (h.live x hx).evolves hE (by simp)
    refine ⟨hI, hE.arenas h.arenas, hE.fronts h.fronts, fun x hx => ?_, ?_,
      fun b hb hu => ?_, fun x hx a h1 h2 v hv => ?_, fun a v hv => ?_⟩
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
    · change (if p ≤ a ∧ a < p + size.toNat then none else w.wrote a) = some v at hv
      split at hv
      · cases hv
      · exact h.words a v hv

/-- What the program knows after a reallocation agrees with the state it left: its data has moved
with the allocation. -/
theorem GoodAt.moved {w : World σ} {as as' : List Arena} {xs xs' : List Addr} {s' : State σ}
    {p : Addr} {n size : Nat} {why : Prop} {r : Option Addr} (h : GoodAt w as xs)
    (hn : (p, n) ∈ w.live) (hI : Inv s' as' xs' []) (hM : Moved w.s as s' as' p size why r) :
    GoodAt (w.moved s' p size r) as' xs' := by
  have hpp := h.live _ hn
  have hp16 := hpp.mod16 h.inv.layout
  dsimp only at hp16
  cases hM with
  | refused _ _ _ _ _ hE =>
    refine ⟨hI, hE.arenas h.arenas, hE.fronts h.fronts,
      fun x hx => ((h.live x hx).evolves hE (by simp)).1, h.once,
      fun b hb hu => ?_, fun x hx a h1 h2 v hv => ?_, h.words⟩
    · obtain ⟨h1, h2⟩ := (hE.back b hb hu).resolve_left (by simp)
      exact h.all b h1 h2
    · rw [← h.data x hx a h1 h2 v hv]
      exact ((h.live x hx).evolves hE (by simp)).2 a h1 h2
  | @payload q hq hq16 hnew hgone hdata hE =>
    have hsub : ∀ {x}, x ∈ w.live.filter (fun x => x.1 != p) ↔ x ∈ w.live ∧ x.1 ≠ p := by
      intro x; simp
    have hlive := fun x (hx : x ∈ w.live ∧ x.1 ≠ p) => (h.live x hx.1).evolves hE fun e => hx.2 (by
      rw [← (h.live x hx.1).block, ← Option.some.inj e]; exact hpp.block)
    have hne : ∀ x, x ∈ w.live ∧ x.1 ≠ p → x.1 ≠ q := fun x hx e => by
      rcases hnew with e' | e'
      · exact hx.2 (e.trans e')
      · have := h.live x hx.1
        rw [e] at this; exact e' ⟨this.real, this.used⟩
    have hwr : ∀ a v, (w.moved s' p size (some q)).wrote a = some v →
        (q ≤ a ∧ a < q + size ∧ (∃ x ∈ w.live, x.1 = p ∧ a < q + x.2) ∧
          w.wrote (p + (a - q)) = some v) ∨ (¬ (q ≤ a ∧ a < q + size) ∧ w.wrote a = some v) := by
      intro a v hv
      change (if q ≤ a ∧ a < q + size then
          if ∃ x ∈ w.live, x.1 = p ∧ a < q + x.2 then w.wrote (p + (a - q)) else none
        else w.wrote a) = some v at hv
      split at hv
      · next c1 =>
        split at hv
        · next c2 => exact .inl ⟨c1.1, c1.2, c2, hv⟩
        · cases hv
      · next c1 => exact .inr ⟨c1, hv⟩
    have hal : ∀ a v, q ≤ a → w.wrote (p + (a - q)) = some v → a % 8 = 0 := fun a v h1 hv => by
      have := h.words _ v hv
      dsimp only [Addr] at *; omega
    refine ⟨hI, hE.arenas h.arenas, hE.fronts h.fronts, fun x hx => ?_, ?_,
      fun b hb hu => ?_, fun x hx a h1 h2 v hv => ?_, fun a v hv => ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact hq
      · exact (hlive x (hsub.1 hx)).1
    · refine List.nodup_cons.2 ⟨fun hm => ?_, h.once.sublist (List.filter_sublist.map _)⟩
      obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
      exact hne x (hsub.1 hx) e
    · rcases hE.back b hb hu with e | ⟨h1, h2⟩
      · refine List.mem_cons.2 (.inl ?_)
        rw [← Option.some.inj e]; exact hq.block
      · obtain ⟨x, hx, ex⟩ := List.mem_map.1 (h.all b h1 h2)
        by_cases hxp : x.1 = p
        · refine List.mem_cons.2 (.inl ?_)
          have hbp : headerOf p = b := by rw [← hxp, ex]; exact headerOf_mem b
          by_cases hqp : q = p
          · rw [hqp, ← hxp, ex]
          · exact absurd (by rw [hbp]; exact ⟨hb, hu⟩) (hgone hqp)
        · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨x, hsub.2 ⟨hx, hxp⟩, ex⟩)
    · rcases List.mem_cons.1 hx with rfl | hx
      · dsimp only at h1 h2
        rcases hwr a v hv with ⟨-, -, ⟨y, hy, hyp, h3⟩, hv'⟩ | ⟨hout, -⟩
        · have h8 := hal a v h1 hv'
          have hyz := (h.live y hy).size
          rw [hyp] at hyz
          have e1 : a = q + 8 * ((a - q) / 8) := by dsimp only [Addr] at *; omega
          have e2 : p + (a - q) = p + 8 * ((a - q) / 8) := by dsimp only [Addr] at *; omega
          rw [← h.data y hy (p + (a - q)) (by rw [hyp]; exact Nat.le_add_right _ _)
            (by rw [hyp]; dsimp only [Addr] at *; omega) v hv', e2]
          exact (congrArg (rd s'.m) e1).trans (hdata _ (by dsimp only [Addr] at *; omega)
            (by dsimp only [Addr] at *; omega))
        · exact absurd ⟨h1, h2⟩ hout
      · have hx := hsub.1 hx
        have hap := (hlive x hx).1.apart hI.layout hq (hne x hx)
        rcases hwr a v hv with ⟨h3, h4, -, -⟩ | ⟨-, hv'⟩
        · dsimp only [Addr] at *; omega
        · rw [← h.data x hx.1 a h1 h2 v hv']
          exact (hlive x hx).2 a h1 h2
    · rcases hwr a v hv with ⟨h3, -, -, hv'⟩ | ⟨-, hv'⟩
      · exact hal a v h3 hv'
      · exact h.words a v hv'

variable [LawfulWordMem σ]

/-- `resize`, as a reallocation to the size it returns that stays where it is. -/
theorem resize_moved {s : State σ} {as : List Arena} {xs : List Addr} {fuel n : Nat} {p : Addr}
    {size0 : Usize} (h : Inv s as xs []) (hp : Payload s.m as p n)
    (hf : s.indexed.length + 1 ≤ fuel) :
    ∃ z s' as' xs', resize fuel p size0 s = some (z, s') ∧ Inv s' as' xs' [] ∧
      s'.indexed.length ≤ s.indexed.length + 1 ∧
      Moved s as s' as' p z.toNat False (some p) := by
  obtain ⟨z, s', as', xs', e, hI, hi, -, hP, -, hw, hE⟩ := resize_spec (size0 := size0) h hp hf
  exact ⟨z, s', as', xs', e, hI, hi, .payload hP (hp.mod16 h.layout) (.inl rfl)
    (fun e => absurd rfl e) (fun i h1 h2 => hw _ (Nat.le_add_right _ _)
      (Nat.add_lt_add_left h1 _) (Nat.add_lt_add_left h2 _))
    ⟨hE.kept, fun b hb hu => .inr ((hE.back b hb hu).resolve_left (by simp)), hE.arenas,
      hE.fronts⟩⟩

/-- **One operation that meets its contract** succeeds and keeps `Good`. It indexes at most three
more nodes (`realloc_aligned`'s new gap, its remainder and the old block). -/
theorem step_good {w : World σ} {op : Op} {fuel : Nat} (h : Good w) (hm : Meets w op)
    (hf : w.s.indexed.length + 3 ≤ fuel) :
    ∃ w', step fuel w op = some w' ∧ Good w' ∧
      w'.s.indexed.length ≤ w.s.indexed.length + 3 := by
  obtain ⟨as, xs, h⟩ := h
  have len : ∀ (s' : State σ) (size : Usize) (r : Option Addr), (w.returned s' size r).s = s' :=
    fun _ _ r => by cases r <;> rfl
  have len' : ∀ (s' : State σ) (p : Addr) (size : Nat) (r : Option Addr),
      (w.moved s' p size r).s = s' := fun _ _ _ r => by cases r <;> rfl
  cases op with
  | alloc os size =>
    obtain ⟨r, s', as', xs', e, hI, hi, hR⟩ := alloc_spec (fuel := fuel) h.inv
      (fun base sz h1 h2 => by rw [h.arenas]; exact hm base sz h1 h2) (by omega)
    exact ⟨_, by simp only [step, e, Option.map_some], ⟨as', xs', h.returned hI hR⟩,
      by rw [len]; omega⟩
  | allocAligned os size align =>
    obtain ⟨h0, hm⟩ := hm
    obtain ⟨r, s', as', xs', e, hI, hi, -, hR⟩ := allocAligned_spec (fuel := fuel) h.inv h0
      (fun base sz h1 h2 h3 => by rw [h.arenas]; exact hm base sz h1 h2 h3) (by omega)
    exact ⟨_, by simp only [step, e, Option.map_some], ⟨as', xs', h.returned hI hR⟩,
      by rw [len]; omega⟩
  | free p =>
    obtain ⟨n, hn⟩ := hm
    have hp := h.live _ hn
    obtain ⟨s', as', xs', c, e, hI, -, hgone, hi, hE⟩ := free_spec (fuel := fuel) h.inv hp
      (by omega)
    have hsub : ∀ {x}, x ∈ w.live.filter (fun x => x.1 != p) ↔ x ∈ w.live ∧ x.1 ≠ p := by
      intro x; simp
    have hlive := fun x (hx : x ∈ w.live ∧ x.1 ≠ p) => (h.live x hx.1).evolves hE fun e => hx.2 (by
      rw [← (h.live x hx.1).block, ← Option.some.inj e]; exact hp.block)
    refine ⟨{ w with s := s', live := w.live.filter fun x => x.1 != p },
      by dsimp only at e; simp only [step, e, Option.map_some],
      ⟨as', xs', hI, hE.arenas h.arenas, hE.fronts h.fronts, fun x hx => (hlive x (hsub.1 hx)).1,
      h.once.sublist (List.filter_sublist.map _), fun b hb hu => ?_, fun x hx a h1 h2 v hv => ?_,
      h.words⟩, by show s'.indexed.length ≤ _; omega⟩
    · obtain ⟨h1, h2⟩ := (hE.back b hb hu).resolve_left (by simp)
      obtain ⟨x, hx, ex⟩ := List.mem_map.1 (h.all b h1 h2)
      refine List.mem_map.2 ⟨x, hsub.2 ⟨hx, fun e' => hgone ?_⟩, ex⟩
      have : headerOf p = b := by rw [← e', ex]; exact headerOf_mem b
      rw [this]; exact ⟨hb, hu⟩
    · rw [← h.data x (hsub.1 hx).1 a h1 h2 v hv]
      exact (hlive x (hsub.1 hx)).2 a h1 h2
  | realloc os p size =>
    obtain ⟨⟨n, hn⟩, hm⟩ := hm
    obtain ⟨r, s', as', xs', e, hI, hi, -, hM⟩ := realloc_spec (fuel := fuel) h.inv (h.live _ hn)
      (fun base sz h1 h2 _ => by rw [h.arenas]; exact hm base sz h1 h2) (by omega)
    dsimp only at e
    exact ⟨_, by simp only [step, e, Option.map_some], ⟨as', xs', h.moved hn hI hM⟩,
      by rw [len']; omega⟩
  | reallocAligned os p size align =>
    obtain ⟨⟨n, hn⟩, h0, hm⟩ := hm
    obtain ⟨r, s', as', xs', e, hI, hi, -, -, hM⟩ := reallocAligned_spec (fuel := fuel) h.inv
      (h.live _ hn) h0 (fun base sz h1 h2 h3 => by rw [h.arenas]; exact hm base sz h1 h2 h3)
      (by omega)
    dsimp only at e
    exact ⟨_, by simp only [step, e, Option.map_some], ⟨as', xs', h.moved hn hI hM⟩,
      by rw [len']; omega⟩
  | resize p size =>
    obtain ⟨n, hn⟩ := hm
    have hp := h.live _ hn
    obtain ⟨z, s', as', xs', e, hI, hi, hM⟩ := resize_moved (fuel := fuel) (size0 := size) h.inv hp
      (by omega)
    dsimp only at e
    exact ⟨_, by simp only [step, e, Option.map_some], ⟨as', xs', h.moved hn hI hM⟩,
      by rw [len']; omega⟩
  | write a v =>
    obtain ⟨ha8, p, n, hn, h1, h2⟩ := hm
    have hp := h.live _ hn
    have hb := hp.block
    have hz := hp.size
    rw [mem_eq] at hb
    dsimp only at hb hz
    obtain ⟨s', e, hI, hk, hv, hw, hi, hE⟩ := write_inv (a := a) (v := v) h.inv hp.real hp.used
      (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
    refine ⟨{ w with s := s', wrote := fun x => if x = a then some v else w.wrote x },
      by simp only [step, e, Option.map_some],
      ⟨as, xs, hI, hE.arenas h.arenas, h.fronts, fun x hx => ?_, h.once, fun b hb hu => ?_,
        fun x hx c h3 h4 u hu => ?_, fun c u hu => ?_⟩,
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
    · change (if c = a then some v else w.wrote c) = some u at hu
      split at hu
      · next e => rw [e]; exact ha8
      · exact h.words c u hu
  | purge =>
    obtain ⟨s', as', xs', e, hI, -, hi, hP⟩ := purge_spec (fuel := fuel) h.inv (by omega)
    exact ⟨_, by simp only [step, e, Option.map_some], ⟨as', xs', h.evolved hI hP.evolves⟩,
      by show s'.indexed.length ≤ _; omega⟩
  | outside a v =>
    obtain ⟨-, h64, hm⟩ := hm
    obtain ⟨hI, hE⟩ := h.inv.elsewhere (m' := wr w.s.m a v)
      (fun x hx => rd_wr_of_ne (by dsimp only [Addr] at *; omega)) fun b hb x h1 h2 =>
        rd_wr_of_ne fun e => by
          have := hm b.span (by rw [← h.arenas]; exact List.mem_map_of_mem hb)
          unfold Arena.span at this
          dsimp only [Addr] at *; omega
    exact ⟨_, rfl, ⟨as, xs, h.evolved hI hE⟩, Nat.le_add_right _ _⟩

/-- **`purge` gives back what is idle**: after it, each region still mapped holds a live allocation,
and the live allocations are the same. -/
theorem Good.purge {w : World σ} {fuel : Nat} (h : Good w) (hf : w.s.indexed.length + 2 ≤ fuel) :
    ∃ w', step fuel w .purge = some w' ∧ Good w' ∧ w'.live = w.live ∧
      ∀ r ∈ mapped w'.s.log, ∃ x ∈ w.live, r.1 ≤ x.1 ∧ x.1 + x.2 ≤ r.1 + r.2 := by
  obtain ⟨as, xs, h⟩ := h
  obtain ⟨s', as', xs', e, hI, -, -, hP⟩ := purge_spec (fuel := fuel) h.inv hf
  have h' := h.evolved hI hP.evolves
  refine ⟨_, by simp only [step, e, Option.map_some], ⟨as', xs', h'⟩, rfl, fun r hr => ?_⟩
  rw [← h'.arenas] at hr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
  exact (h'.idle_or_live ha).resolve_left (hP.complete h.fronts a ha)

/-- **Once everything is freed, `purge` gives everything back**: nothing is mapped, and
`allocated_bytes` is 0. -/
theorem Good.purge_all {w : World σ} {fuel : Nat} (h : Good w) (h0 : w.live = [])
    (hf : w.s.indexed.length + 2 ≤ fuel) :
    ∃ w', step fuel w .purge = some w' ∧ Good w' ∧ mapped w'.s.log = [] ∧
      w'.s.allocated = 0 := by
  obtain ⟨w', e, ⟨as, xs, h'⟩, -, hr⟩ := h.purge hf
  have hm : mapped w'.s.log = [] := List.eq_nil_iff_forall_not_mem.2 fun r hm => by
    obtain ⟨x, hx, -⟩ := hr r hm
    rw [h0] at hx; cases hx
  have hc := h'.inv.counted
  unfold Counted at hc
  rw [h'.arenas, hm] at hc
  exact ⟨w', e, ⟨as, xs, h'⟩, hm, BitVec.eq_of_toNat_eq hc⟩

/-- The empty `Tree` is `Good`. -/
theorem good_empty : Good (World.empty : World σ) :=
  ⟨[], [], inv_empty, rfl, by simp, by simp [World.empty], by simp [World.empty],
    fun b hb => by simp [Real] at hb, by simp [World.empty], by simp [World.empty]⟩

/-- The induction, from any `Good` world. -/
theorem run_good_from {fuel : Nat} : ∀ (ops : List Op) {w : World σ}, Good w → Allowed fuel w ops →
    w.s.indexed.length + 3 * ops.length ≤ fuel → ∃ w', run fuel w ops = some w' ∧ Good w'
  | [], w, h, _, _ => ⟨w, rfl, h⟩
  | op :: ops, w, h, ha, hf => by
    rw [List.length_cons] at hf
    obtain ⟨w₁, e, h1, hi⟩ := step_good (fuel := fuel) h ha.1 (by omega)
    obtain ⟨w', e', h'⟩ := run_good_from ops h1 (ha.2 w₁ e) (by omega)
    exact ⟨w', by show (step fuel w op).bind _ = _; rw [e]; exact e', h'⟩

/-- **The headline theorem (theorem 8).** From an empty `Tree`, for any list of allocations, frees,
reallocations, aligned or not, resizes, purges, writes of the program and writes of others outside
what is mapped, each meeting its contract when its turn comes (`Meets`): the run succeeds, and
`Good` holds after it. The invariant holds, every live allocation is a used block's payload of at
least the size asked for, no two overlap (`Good.apart`), each word the program wrote in them is the
last one it wrote there, wherever reallocations have moved it, and every used block is a live
allocation's (`GoodAt.all`), so nothing leaks (`Good.no_leak`). What each operation returns, its
alignment and the reasons for `None`, is in `alloc_spec`, `allocAligned_spec`, `free_spec`,
`realloc_spec`, `reallocAligned_spec`, `resize_spec` and `purge_spec`. The fuel, a device of the
model, need only be three times the number of operations. -/
theorem run_good {fuel : Nat} {ops : List Op} (ha : Allowed fuel (World.empty : World σ) ops)
    (hf : 3 * ops.length ≤ fuel) :
    ∃ w, run fuel (World.empty : World σ) ops = some w ∧ Good w :=
  run_good_from ops good_empty ha (by simpa [World.empty, State.empty] using hf)

/-! ## Each contract is needed

For each, a run from the empty tree, computed by the kernel, whose operations all meet their
contract, and one more operation that does not, after which `Good` no longer holds. -/

/-- The world after the operations `ops` from an empty tree. For the theorems below, and
`Mem/Router.lean`'s. -/
noncomputable def cexRun (ops : List Op) : World Mem :=
  (run 10 (World.empty : World Mem) ops).getD World.empty

/-- A run whose operations meet their contract leads to a `Good` world. -/
theorem cexRun_good {ops : List Op} (ha : Allowed 10 (World.empty : World Mem) ops)
    (hf : 3 * ops.length ≤ 10) : Good (cexRun ops) := by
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
    Good w ∧ (65568 + 56) % 8 = 0 ∧ ¬ Meets w (.write (65568 + 56) 1) ∧
      ∃ w', step 10 w (.write (65568 + 56) 1) = some w' ∧ ¬ Good w' := by
  refine ⟨cexRun_good ⟨meets_first (by decide +kernel), fun w' h => ⟨⟨1000, ?_⟩,
    fun _ _ => ⟨fun _ _ e => (by cases e), fun _ _ => trivial⟩⟩⟩ (by decide), by decide, ?_, _,
    step_some (by decide +kernel), fun ⟨_, _, h⟩ => ?_⟩
  · rw [live_of_step h (L := [(65568, 1000)]) (by decide +kernel)]; simp
  · rintro ⟨-, p, n, hn, h1, h2⟩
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

/-- **The headline theorem needs the OS's answer to `alloc_aligned` disjoint from what is mapped**,
as `run_good_needs_answer`. -/
theorem run_good_needs_answer_allocAligned :
    let w := cexRun [.alloc (some 65536) 65000]
    Good w ∧ (16 : Usize) ≠ 0 ∧ OsAnswer 65536 (growSize (65008 + 16)).toNat [] ∧
      normalizeSize 65000 = some 65008 ∧ ¬ Meets w (.allocAligned (some 65536) 65000 16) ∧
      ∃ w', step 10 w (.allocAligned (some 65536) 65000 16) = some w' ∧ ¬ Good w' := by
  refine ⟨cexRun_good ⟨meets_first (by decide +kernel), fun _ _ => trivial⟩ (by decide),
    by decide, ⟨by decide, by decide +kernel, by simp⟩, by decide +kernel, fun h => ?_, _,
    step_some (by decide +kernel), fun ⟨_, _, h⟩ => ?_⟩
  · have := (h.2 65536 65008 rfl (by decide +kernel) (by decide +kernel)).apart (65536, 65536)
      (by decide +kernel)
    exact absurd this (by decide +kernel)
  · exact absurd h.once (by decide +kernel)

/-- **The headline theorem needs writes from outside to stay out of the mapped regions.** One that
clears the size word of the block of a live allocation: the block is free, and its size is 0. -/
theorem run_good_needs_unmapped :
    let w := cexRun [.alloc (some 65536) 100]
    Good w ∧ 65560 % 8 = 0 ∧ 64 ≤ 65560 ∧ ¬ Meets w (.outside 65560 0) ∧
      ∃ w', step 10 w (.outside 65560 0) = some w' ∧ ¬ Good w' := by
  refine ⟨cexRun_good ⟨meets_first (by decide +kernel), fun _ _ => trivial⟩ (by decide),
    by decide, by decide, fun h => ?_, _, step_some (by decide +kernel), fun ⟨_, _, h⟩ => ?_⟩
  · exact absurd (h.2.2 (65536, 65536) (by decide +kernel)) (by decide)
  · exact absurd (h.live (65568, 100) (by decide +kernel)).used (by decide +kernel)

/-- **The headline theorem needs writes from outside to stay off the sentinels**, which are
`tree.rs`'s own words, in no mapped region. One that changes the list's `prev`: the list would end
with a node at 72. -/
theorem run_good_needs_past_sentinels :
    let w := cexRun [.alloc (some 65536) 100]
    Good w ∧ 8 % 8 = 0 ∧ (∀ r ∈ mapped w.s.log, 8 < r.1 ∨ r.1 + r.2 ≤ 8) ∧
      ¬ Meets w (.outside 8 72) ∧
      ∃ w', step 10 w (.outside 8 72) = some w' ∧ ¬ Good w' := by
  refine ⟨cexRun_good ⟨meets_first (by decide +kernel), fun _ _ => trivial⟩ (by decide),
    by decide, by decide +kernel, fun h => absurd h.2.1 (by decide), _,
    step_some (by decide +kernel), fun ⟨_, _, h⟩ => ?_⟩
  have hm := h.inv.list.last_mem (by decide +kernel) (by decide +kernel)
  exact absurd (h.inv.list.arena _ hm).1 (by decide +kernel)

/-! ### `realloc`, `realloc_aligned` and `resize` -/

/-- The state of the theorems below: one live allocation of 100 bytes, at 65568. -/
theorem cexOne_good : Good (cexRun [.alloc (some 65536) 100]) :=
  cexRun_good ⟨meets_first (by decide +kernel), fun _ _ => trivial⟩ (by decide)

/-- `cexOne_good`'s allocation. -/
theorem cexOne_live : (cexRun [.alloc (some 65536) 100]).live = [(65568, 100)] := by decide +kernel

/-- Two allocations, of 100 bytes at 65568 and of `n` bytes after it. -/
theorem cexTwo_good (n : Usize) : Good (cexRun [.alloc (some 65536) 100, .alloc none n]) :=
  cexRun_good ⟨meets_first (by decide +kernel), fun _ _ => ⟨fun _ _ e => (by cases e),
    fun _ _ => trivial⟩⟩ (by simp)

/-- One allocation, freed. -/
private theorem cexFreed_good : Good (cexRun [.alloc (some 65536) 100, .free 65568]) :=
  cexRun_good ⟨meets_first (by decide +kernel), fun w' h => ⟨⟨100, by
    rw [live_of_step h (L := [(65568, 100)]) (by decide +kernel)]; simp⟩, fun _ _ => trivial⟩⟩
    (by decide)

/-- Nothing is live in `cexFreed_good`'s world. -/
private theorem cexFreed_live {p : Addr} :
    ¬ ∃ n, (p, n) ∈ (cexRun [.alloc (some 65536) 100, .free 65568]).live := fun ⟨n, hn⟩ => by
  rw [show (cexRun [.alloc (some 65536) 100, .free 65568]).live = [] by decide +kernel] at hn
  simp at hn

/-- **The headline theorem needs `realloc`'s pointer live.** Shrinking a freed allocation "returns"
it, and its block stays free. -/
theorem run_good_needs_live_realloc :
    let w := cexRun [.alloc (some 65536) 100, .free 65568]
    Good w ∧ ¬ Meets w (.realloc none 65568 48) ∧
      ∃ w', step 10 w (.realloc none 65568 48) = some w' ∧ ¬ Good w' := by
  refine ⟨cexFreed_good, fun h => cexFreed_live h.1, _, step_some (by decide +kernel),
    fun ⟨_, _, h⟩ => ?_⟩
  have := (h.live (65568, 48) (by decide +kernel)).used
  exact absurd this (by decide +kernel)

/-- **The headline theorem needs `realloc_aligned`'s pointer live**, as
`run_good_needs_live_realloc`. -/
theorem run_good_needs_live_reallocAligned :
    let w := cexRun [.alloc (some 65536) 100, .free 65568]
    Good w ∧ ¬ Meets w (.reallocAligned none 65568 48 16) ∧ (16 : Usize) ≠ 0 ∧
      ∃ w', step 10 w (.reallocAligned none 65568 48 16) = some w' ∧ ¬ Good w' := by
  refine ⟨cexFreed_good, fun h => cexFreed_live h.1, by decide, _, step_some (by decide +kernel),
    fun ⟨_, _, h⟩ => ?_⟩
  have := (h.live (65568, 48) (by decide +kernel)).used
  exact absurd this (by decide +kernel)

/-- **The headline theorem needs `resize`'s pointer live**, as `run_good_needs_live_realloc`. -/
theorem run_good_needs_live_resize :
    let w := cexRun [.alloc (some 65536) 100, .free 65568]
    Good w ∧ ¬ Meets w (.resize 65568 48) ∧
      ∃ w', step 10 w (.resize 65568 48) = some w' ∧ ¬ Good w' := by
  refine ⟨cexFreed_good, cexFreed_live, _, step_some (by decide +kernel), fun ⟨_, _, h⟩ => ?_⟩
  have := (h.live (65568, (size (cexRun [.alloc (some 65536) 100, .free 65568]).s.m 65552).toNat)
    (by decide +kernel)).used
  exact absurd this (by decide +kernel)

/-- **The headline theorem needs writes at addresses of words.** The program writes 7 at 65572, 4
bytes into its allocation, where the model keeps it apart from the words at 65568 and 65576. Moving
the allocation copies those two, and the 7 is not at its new place. -/
theorem run_good_needs_word :
    let w := cexRun [.alloc (some 65536) 100, .alloc none 100]
    Good w ∧ (∃ p n, (p, n) ∈ w.live ∧ p ≤ 65572 ∧ 65572 < p + n) ∧ ¬ Meets w (.write 65572 7) ∧
      ∃ w₁ w₂, step 10 w (.write 65572 7) = some w₁ ∧
        step 10 w₁ (.realloc none 65568 1000) = some w₂ ∧ (65824, 1000) ∈ w₂.live ∧
        w₂.wrote 65828 = some 7 ∧ rd w₂.s.m 65828 ≠ 7 := by
  refine ⟨cexTwo_good 100, ⟨65568, 100, by decide +kernel, by decide, by decide⟩,
    fun h => absurd h.1 (by decide), _, _, step_some (by decide +kernel),
    step_some (by decide +kernel), by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The headline theorem needs `realloc_aligned`'s alignment not 0**: the fallback is
`alloc_aligned`, and returns the address `2^64`, as in `allocAligned_spec_needs_nonzero`. -/
theorem run_good_needs_nonzero_reallocAligned :
    let w := cexRun [.alloc (some 65536) 100, .alloc none 100]
    Good w ∧ (65568, 100) ∈ w.live ∧
      (∀ base sz, some 131072 = some base → normalizeSize 1000 = some sz →
        sz.toNat + (0 : Usize).toNat ≤ MAX_ALLOCATION.toNat →
        OsAnswer base (growSize (sz + 0)).toNat (mapped w.s.log)) ∧
      ¬ Meets w (.reallocAligned (some 131072) 65568 1000 0) ∧
      ∃ w', step 10 w (.reallocAligned (some 131072) 65568 1000 0) = some w' ∧ ¬ Good w' := by
  refine ⟨cexTwo_good 100, by decide +kernel, fun base sz e hs _ => ?_, fun h => h.2.1 rfl, _,
    step_some (by decide +kernel), fun ⟨_, _, h⟩ => ?_⟩
  · cases e
    rw [show normalizeSize 1000 = some 1008 by decide +kernel] at hs
    cases hs
    exact ⟨by decide, by decide +kernel, by decide +kernel⟩
  · have := h.live (18446744073709551616, 1000) (by decide +kernel)
    exact absurd (h.inv.layout.header_bounds this.real.header).2.2 (by decide)

/-- **The headline theorem needs the OS's answer to `realloc` disjoint from what is mapped.** The OS
answers 65536 again, and the new allocation lands on the old one, which `realloc` then frees. -/
theorem run_good_needs_answer_realloc :
    let w := cexRun [.alloc (some 65536) 100]
    Good w ∧ (65568, 100) ∈ w.live ∧
      OsAnswer 65536 (growSize 66000).toNat [] ∧ normalizeSize 66000 = some 66000 ∧
      ¬ Meets w (.realloc (some 65536) 65568 66000) ∧
      ∃ w', step 10 w (.realloc (some 65536) 65568 66000) = some w' ∧ ¬ Good w' := by
  refine ⟨cexOne_good, by decide +kernel, ⟨by decide, by decide +kernel, by simp⟩,
    by decide +kernel, fun h => ?_, _, step_some (by decide +kernel), fun ⟨_, _, h⟩ => ?_⟩
  · have := (h.2 65536 66000 rfl (by decide +kernel)).apart (65536, 65536) (by decide +kernel)
    exact absurd this (by decide +kernel)
  · have := (h.live (65568, 66000) (by decide +kernel)).used
    exact absurd this (by decide +kernel)

/-- **The headline theorem needs the OS's answer to `realloc_aligned` disjoint from what is
mapped**, as `run_good_needs_answer_realloc`. -/
theorem run_good_needs_answer_reallocAligned :
    let w := cexRun [.alloc (some 65536) 100]
    Good w ∧ (65568, 100) ∈ w.live ∧ (16 : Usize) ≠ 0 ∧
      OsAnswer 65536 (growSize (66000 + 16)).toNat [] ∧ normalizeSize 66000 = some 66000 ∧
      ¬ Meets w (.reallocAligned (some 65536) 65568 66000 16) ∧
      ∃ w', step 10 w (.reallocAligned (some 65536) 65568 66000 16) = some w' ∧ ¬ Good w' := by
  refine ⟨cexOne_good, by decide +kernel, by decide, ⟨by decide, by decide +kernel, by simp⟩,
    by decide +kernel, fun h => ?_, _, step_some (by decide +kernel), fun ⟨_, _, h⟩ => ?_⟩
  · have := (h.2.2 65536 66000 rfl (by decide +kernel) (by decide +kernel)).apart (65536, 65536)
      (by decide +kernel)
    exact absurd this (by decide +kernel)
  · have := (h.live (65568, 66000) (by decide +kernel)).used
    exact absurd this (by decide +kernel)

/-- **`reallocAligned_spec`'s clause on the pointer that stays needs the guard to pass**: the block
has the bytes, and an alignment of `2^64 - 1` gets `None`. -/
theorem reallocAligned_spec_needs_room :
    let w := cexRun [.alloc (some 65536) 100]
    Good w ∧ Meets w (.reallocAligned none 65568 48 (BitVec.allOnes 64)) ∧
      normalizeSize 48 = some 48 ∧
      ¬ (48 : Usize).toNat + (BitVec.allOnes 64).toNat ≤ MAX_ALLOCATION.toNat ∧
      (48 : Usize).toNat ≤ withNext w.s.m (headerOf 65568) ∧
      (reallocAligned 10 none 65568 48 (BitVec.allOnes 64) w.s).map Prod.fst = some none :=
  ⟨cexOne_good, ⟨⟨100, by rw [cexOne_live]; simp⟩, by decide, fun _ _ e => by cases e⟩,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The alignment clause of `reallocAligned_spec` needs an aligned pointer**: shrinking returns
the pointer as it is, here 32 past a multiple of 64. The router never makes this call
(`reallocAligned_only`). -/
theorem reallocAligned_spec_needs_aligned :
    let w := cexRun [.alloc (some 65536) 100]
    Good w ∧ Meets w (.reallocAligned none 65568 48 64) ∧ (64 : Usize).toNat = 2 ^ 6 ∧
      ¬ 65568 % (64 : Usize).toNat = 0 ∧
      (reallocAligned 10 none 65568 48 64 w.s).map Prod.fst = some (some 65568) :=
  ⟨cexOne_good, ⟨⟨100, by rw [cexOne_live]; simp⟩, by decide, fun _ _ e => by cases e⟩, by decide,
    by decide, by decide +kernel⟩

/-- **The alignment clause of `reallocAligned_spec` needs a power of two**: 300 bytes aligned to 48
come back at 65792, 32 past a multiple of 48, though the pointer passed is one. -/
theorem reallocAligned_spec_needs_power :
    let w := cexRun [.alloc (some 65536) 100, .alloc none 16]
    Good w ∧ Meets w (.reallocAligned none 65568 300 48) ∧ (¬ ∃ k, (48 : Usize).toNat = 2 ^ k) ∧
      65568 % (48 : Usize).toNat = 0 ∧
      (reallocAligned 10 none 65568 300 48 w.s).map Prod.fst = some (some 65792) ∧
      ¬ 65792 % (48 : Usize).toNat = 0 :=
  ⟨cexTwo_good 16, ⟨⟨100, by decide +kernel⟩, by decide, fun _ _ e => by cases e⟩, not_power_48,
    by decide, by decide +kernel, by decide⟩

end Oris.Mem
