-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Rd
import Oris.RB.Heap.Chains
import Oris.Mem.Tree

/-!
# The tiling of an arena

Step 3b of the memory layer, for one arena (`Lean/docs/memory-layer.md`, §4 theorem 2, §12 and
§13). An arena, `base` to `base + len`, is tiled by block headers: `add_block`
(`Rust/src/tree.rs`) lays out a front fence at `base`, a back fence 16 bytes before the end, and
one real block between them, and every block primitive keeps the headers linked, each block
running from its header to the next one (`BlockHeader::next`), whose `prev` points back. This
file states that layout as a relation on the memory and the list of the arena's real blocks, and
proves that the primitives keep it (theorem 2); `Mem/Layout.lean` lifts that to every arena at
once.

- **The relation.** `HdrLinked m l`: along `l`, each header's `next` is the one after it, whose
  `prev` points back. `Tiled m base len xs`: the headers `base :: xs ++ [endFence base len]`
  linked; the arena's base a multiple of 16 and its end below `2^63` (`docs/memory-layer.md`
  §2, decision 6); the front fence used, with a null `prev` and a size that is a multiple of 16
  (`shift_block` grows it); the back fence used, with size 0; every real block at least 48
  bytes (a normalized size) and a multiple of 16.
- **What a tiling gives**: every header a multiple of 16 (`Tiled.aligned`), the headers in
  increasing order, at least 16 bytes apart (`Tiled.sorted`), inside the arena
  (`Tiled.bounds`); a memory that agrees on the arena's bytes tiles it the same way
  (`Tiled.frame`); arenas at different bases share no header (`Tiled.base_eq_of_header`).
- **The list is determined by the memory.** `walk` follows `next` from the front fence to the
  back one (a proof device, not a transcription); a tiling's list is that walk
  (`Tiled.walk_eq`), so it is unique (`Tiled.unique`) and "some list tiles the arena" is
  decidable, which the `_needs_` theorems use to show that none does.
- **Theorem 2, first part**: `link_after` adds a block (`linkAfter_tiled`), `unlink` removes
  one (`unlink_tiled`, its predecessor grown: `unlink_pred`), and `set_used` and `set_unused`
  keep the list (`setUsed_tiled`, `setUnused_tiled`).
- **Theorem 2, the tree's primitives**: `split_block` cuts a block (`splitBlock_tiled`) and
  `shift_block` moves one up (`shiftBlock_tiled`), with what they leave in the blocks they
  touch (`splitBlock_reads`, `shiftBlock_reads`); the model's functions, and the event wrappers
  `split`, `shift` and `merge`, run to those memories (`splitBlock_run` and the others).
- **Theorem 2, `add_block`** (step 3b-ii): `addBlock_spec`, a fresh arena laid out with one real
  block, over any prior contents.
- **The primitives write only in their arena**: `setUsed_outside`, `setUnused_outside`,
  `unlink_outside`, `linkAfter_outside`, `splitBlock_outside`, `shiftBlock_outside` and, for
  `add_block`, `addBlock_spec`, so every other arena stays tiled (`Mem/Layout.lean`).
- **Each condition is needed**, shown on a concrete arena that no list tiles afterwards:
  `splitBlock_tiled_needs_room`, `_needs_min`, `_needs_multiple`, `_needs_tiled`;
  `shiftBlock_tiled_needs_room`, `_needs_multiple`; `unlink_tiled_needs_member` (a merge
  repeated on a stale header); `linkAfter_tiled_needs_multiple`, `_needs_room`, `_needs_real`,
  `_needs_link`; `setUsed_tiled_needs_member`, `setUnused_tiled_needs_member`;
  `addBlock_spec_needs_min`, `_needs_multiple`.
-/

namespace Oris.Mem

open Oris.RB.Heap (Addr null exists_concat_of_ne_nil)
open Oris.Arith (Usize BLOCK_HEADER)

variable {σ : Type} [WordMem σ]

/-! ## The relation -/

/-- **An arena's back fence**: the header 16 bytes before its end. -/
def endFence (base len : Addr) : Addr := base + len - 16

/-- **Headers along a list of addresses**: each one's `next` (`BlockHeader::next`) is the one
after it, whose `prev` points back. -/
def HdrLinked (m : σ) : List Addr → Prop
  | x :: y :: rest => next m x = y ∧ prev m y = x ∧ HdrLinked m (y :: rest)
  | _ => True

/-- `HdrLinked` is decidable, link by link. -/
instance decHdrLinked (m : σ) : (l : List Addr) → Decidable (HdrLinked m l)
  | [] => isTrue (by simp [HdrLinked])
  | [_] => isTrue (by simp [HdrLinked])
  | x :: y :: rest =>
    have := decHdrLinked m (y :: rest)
    inferInstanceAs (Decidable (next m x = y ∧ prev m y = x ∧ HdrLinked m (y :: rest)))

/-- **An arena tiled by blocks**: `base` to `base + len`, whose real blocks are `xs`, in
address order, between the front fence at `base` and the back fence at `endFence base len`, as
`add_block` lays them out and the block primitives keep them. -/
structure Tiled (m : σ) (base len : Addr) (xs : List Addr) : Prop where
  /-- The headers, fences included, are linked in order. -/
  chain : HdrLinked m (base :: xs ++ [endFence base len])
  /-- The arena starts at a multiple of 16 and ends below `2^63`. -/
  extent : base % 16 = 0 ∧ base + len < 2^63
  /-- The front fence: no predecessor, used, a size that is a multiple of 16. -/
  front : prev m base = null ∧ used m base = true ∧ (size m base).toNat % 16 = 0
  /-- The back fence: used, size 0. -/
  back : used m (endFence base len) = true ∧ size m (endFence base len) = 0
  /-- Every real block holds at least 48 bytes, a multiple of 16. -/
  real : ∀ x ∈ xs, 48 ≤ (size m x).toNat ∧ (size m x).toNat % 16 = 0

/-- `Tiled` is decidable, field by field, which the `_needs_` theorems use. -/
instance (m : σ) (base len : Addr) (xs : List Addr) : Decidable (Tiled m base len xs) :=
  decidable_of_iff (HdrLinked m (base :: xs ++ [endFence base len]) ∧
      (base % 16 = 0 ∧ base + len < 2^63) ∧
      (prev m base = null ∧ used m base = true ∧ (size m base).toNat % 16 = 0) ∧
      (used m (endFence base len) = true ∧ size m (endFence base len) = 0) ∧
      ∀ x ∈ xs, 48 ≤ (size m x).toNat ∧ (size m x).toNat % 16 = 0)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-! ## Linked headers -/

/-- Headers linked along `x :: y :: l`: `x` and `y` linked, then along `y :: l`. -/
theorem hdrLinked_cons_cons {m : σ} {x y : Addr} {l : List Addr} :
    HdrLinked m (x :: y :: l) ↔ next m x = y ∧ prev m y = x ∧ HdrLinked m (y :: l) := by
  simp [HdrLinked]

/-- **Headers split at a shared address**: along `l₁ ++ x :: l₂` exactly when along
`l₁ ++ [x]` and along `x :: l₂`. -/
theorem hdrLinked_append_iff {m : σ} : ∀ (l₁ : List Addr) (x : Addr) (l₂ : List Addr),
    HdrLinked m (l₁ ++ x :: l₂) ↔ HdrLinked m (l₁ ++ [x]) ∧ HdrLinked m (x :: l₂)
  | [], x, l₂ => by simp [HdrLinked]
  | [a], x, l₂ => by
    simp only [List.cons_append, List.nil_append, hdrLinked_cons_cons]
    simp only [HdrLinked, and_true]
    exact and_assoc.symm
  | a :: b :: l₁, x, l₂ => by
    simp only [List.cons_append, hdrLinked_cons_cons]
    rw [← List.cons_append, hdrLinked_append_iff (b :: l₁) x l₂, ← List.cons_append]
    exact and_assoc.symm.trans (and_assoc.symm.trans (and_congr_left' and_assoc))

/-- **Linked headers depend on the fields they read**: along `l`, the `next` of every header
but the last and the `prev` of every header but the first. -/
theorem HdrLinked.congr {m m' : σ} : ∀ {l : List Addr}, HdrLinked m l →
    (∀ x ∈ l.dropLast, next m' x = next m x) →
    (∀ y ∈ l.tail, prev m' y = prev m y) → HdrLinked m' l
  | [], _, _, _ => by simp [HdrLinked]
  | [_], _, _, _ => by simp [HdrLinked]
  | x :: y :: l, hl, hn, hp => by
    obtain ⟨e₁, e₂, hl⟩ := hdrLinked_cons_cons.1 hl
    refine hdrLinked_cons_cons.2 ⟨(hn x (by simp)).trans e₁, (hp y (by simp)).trans e₂, ?_⟩
    refine HdrLinked.congr hl (fun z hz => hn z ?_) (fun z hz => hp z ?_)
    · rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hz
    · exact List.mem_of_mem_tail hz

/-- A header's `next` is at least 16 bytes on: its header and its size. -/
theorem HdrLinked.step {m : σ} {x y : Addr} {l : List Addr} (h : HdrLinked m (x :: y :: l)) :
    x + 16 ≤ y := by
  have e := (hdrLinked_cons_cons.1 h).1
  rw [next_eq] at e
  dsimp only [Addr] at *; omega

/-- **Linked headers increase**, each at least 16 bytes after every one before it. -/
theorem HdrLinked.pairwise {m : σ} : ∀ {l : List Addr}, HdrLinked m l →
    l.Pairwise (fun a b => a + 16 ≤ b)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: l, h => by
    have hxy := h.step
    have ih := HdrLinked.pairwise (hdrLinked_cons_cons.1 h).2.2
    refine List.Pairwise.cons (fun z hz => ?_) ih
    rcases List.mem_cons.1 hz with ez | hz
    · rw [ez]; exact hxy
    · have := List.rel_of_pairwise_cons ih hz
      dsimp only [Addr] at *; omega

/-- **Linked headers span 16 bytes each**: from `x`, through `l`, to `z`. -/
theorem HdrLinked.span {m : σ} {z : Addr} : ∀ {x : Addr} {l : List Addr},
    HdrLinked m (x :: l ++ [z]) → x + 16 * (l.length + 1) ≤ z
  | x, [], h => by simpa using h.step
  | x, y :: l, h => by
    rw [List.cons_append, List.cons_append] at h
    have hxy := h.step
    have ih := HdrLinked.span (x := y) (l := l) (hdrLinked_cons_cons.1 h).2.2
    simp only [List.length_cons]
    dsimp only [Addr] at *; omega

/-- **Linked headers at multiples of 16**: from a first one at a multiple of 16, each size a
multiple of 16. -/
theorem HdrLinked.aligned {m : σ} : ∀ {x : Addr} {l : List Addr}, HdrLinked m (x :: l) →
    x % 16 = 0 → (∀ y ∈ x :: l, (size m y).toNat % 16 = 0) → ∀ y ∈ x :: l, y % 16 = 0
  | x, [], _, hx, _, y, hy => by rw [List.mem_singleton.1 hy]; exact hx
  | x, z :: l, h, hx, hs, y, hy => by
    obtain ⟨e, -, h'⟩ := hdrLinked_cons_cons.1 h
    have hz : z % 16 = 0 := by
      have := hs x List.mem_cons_self
      rw [← e, next_eq]; dsimp only [Addr] at *; omega
    rcases List.mem_cons.1 hy with ey | hy
    · rw [ey]; exact hx
    · exact HdrLinked.aligned h' hz (fun w hw => hs w (List.mem_cons_of_mem _ hw)) y hy

/-! ## What a tiling gives -/

namespace Tiled

variable {m : σ} {base len : Addr} {xs : List Addr}

/-- Every header of a tiled arena, fences included, has a size that is a multiple of 16. -/
theorem sizes (h : Tiled m base len xs) :
    ∀ y ∈ base :: xs ++ [endFence base len], (size m y).toNat % 16 = 0 := by
  intro y hy
  rw [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton] at hy
  rcases hy with ey | hy | ey
  · rw [ey]; exact h.front.2.2
  · exact (h.real y hy).2
  · rw [ey, h.back.2]; rfl

/-- **Every header of a tiled arena is at a multiple of 16.** -/
theorem aligned (h : Tiled m base len xs) :
    ∀ y ∈ base :: xs ++ [endFence base len], y % 16 = 0 := by
  have hc := h.chain
  have hs := h.sizes
  rw [List.cons_append] at hc hs ⊢
  exact hc.aligned h.extent.1 hs

/-- **The headers of a tiled arena increase**, each at least 16 bytes after every one before
it. -/
theorem sorted (h : Tiled m base len xs) :
    (base :: xs ++ [endFence base len]).Pairwise (fun a b => a + 16 ≤ b) :=
  h.chain.pairwise

/-- **Every header of a tiled arena lies inside it**: from the front fence to the back fence,
which starts 16 bytes before the end. -/
theorem bounds (h : Tiled m base len xs) :
    ∀ y ∈ base :: xs ++ [endFence base len], base ≤ y ∧ y + 16 ≤ base + len := by
  have hs := h.chain.span
  have hext := h.extent
  have hp := h.sorted
  rw [List.cons_append, List.pairwise_cons] at hp
  have hpe := List.pairwise_append.1 hp.2
  unfold endFence at *
  intro y hy
  rw [List.cons_append, List.mem_cons] at hy
  rcases hy with ey | hy
  · rw [ey]; dsimp only [Addr] at *; omega
  · have h1 := hp.1 y hy
    rcases List.mem_append.1 hy with hy | hy
    · have h2 := hpe.2.2 y hy _ List.mem_cons_self
      dsimp only [Addr] at *; omega
    · rw [List.mem_singleton.1 hy]; dsimp only [Addr] at *; omega

/-- **A tiling depends only on the arena's bytes**: a memory that agrees with `m` on every word
from `base` to `base + len` tiles the arena the same way. -/
theorem frame {m' : σ} (h : Tiled m base len xs)
    (hm : ∀ a, base ≤ a → a < base + len → rd m' a = rd m a) : Tiled m' base len xs := by
  have hb := h.bounds
  have w0 : ∀ y ∈ base :: xs ++ [endFence base len], rd m' y = rd m y := fun y hy => by
    have := hb y hy; exact hm y (by dsimp only [Addr] at *; omega)
      (by dsimp only [Addr] at *; omega)
  have w8 : ∀ y ∈ base :: xs ++ [endFence base len], rd m' (sfAddr y) = rd m (sfAddr y) :=
    fun y hy => by
      have := hb y hy
      exact hm _ (by dsimp only [Addr, sfAddr] at *; omega)
        (by dsimp only [Addr, sfAddr] at *; omega)
  have hpv : ∀ y ∈ base :: xs ++ [endFence base len], prev m' y = prev m y := fun y hy => by
    unfold prev; rw [w0 y hy]
  have hsz : ∀ y ∈ base :: xs ++ [endFence base len], size m' y = size m y := fun y hy => by
    unfold size; rw [w8 y hy]
  have hus : ∀ y ∈ base :: xs ++ [endFence base len], used m' y = used m y := fun y hy => by
    unfold used; rw [w8 y hy]
  have mb : base ∈ base :: xs ++ [endFence base len] := by simp
  have me : endFence base len ∈ base :: xs ++ [endFence base len] := by simp
  refine ⟨h.chain.congr (fun x hx => ?_) (fun y hy => hpv y (List.mem_of_mem_tail hy)),
    h.extent, ?_, ?_, fun x hx => ?_⟩
  · unfold next; rw [hsz x (List.dropLast_subset _ hx)]
  · rw [hpv base mb, hus base mb, hsz base mb]; exact h.front
  · rw [hus _ me, hsz _ me]; exact h.back
  · rw [hsz x (by simp [hx])]; exact h.real x hx

/-- Every real block comes 16 bytes or more after the front fence and before the back fence. -/
theorem lt_end {x : Addr} (h : Tiled m base len xs)
    (hx : x ∈ xs) : base + 16 ≤ x ∧ x + 16 ≤ endFence base len := by
  have hs := h.sorted
  refine ⟨(List.pairwise_cons.1 hs).1 x (by simp [hx]), ?_⟩
  rw [List.pairwise_append] at hs
  exact hs.2.2 x (List.mem_cons_of_mem _ hx) _ List.mem_cons_self

end Tiled

/-! ## Cutting the chain

An operation on a tiled arena changes the links around one place in its chain. These lemmas cut
the chain there: `HdrLinked.splice` re-links it between two headers from what the new memory
reads around them and what it leaves alone elsewhere. -/

/-- A pairwise relation on a list, around one of its elements. -/
theorem pairwise_mid {R : Addr → Addr → Prop} {A M : List Addr} {p : Addr}
    (h : (A ++ p :: M).Pairwise R) : (∀ z ∈ A, R z p) ∧ ∀ y ∈ M, R p y := by
  rw [List.pairwise_append] at h
  exact ⟨fun z hz => h.2.2 z hz p List.mem_cons_self,
    fun y hy => List.rel_of_pairwise_cons h.2.1 hy⟩

/-- **Linked headers, re-linked between two of them**: from `p` to `q`, `M` replaced by `M'`,
where the new memory links `p :: M' ++ [q]` and keeps the `next` of every header before `p` and
from `q` on, and the `prev` of every header up to `p` and after `q`. -/
theorem HdrLinked.splice {m m' : σ} {A M M' B : List Addr} {p q : Addr}
    (h : HdrLinked m (A ++ p :: (M ++ q :: B)))
    (hmid : HdrLinked m' (p :: (M' ++ [q])))
    (hn : ∀ z ∈ A ++ q :: B, next m' z = next m z)
    (hp : ∀ y ∈ A ++ p :: B, prev m' y = prev m y) :
    HdrLinked m' (A ++ p :: (M' ++ q :: B)) := by
  obtain ⟨h1, h2⟩ := (hdrLinked_append_iff A p (M ++ q :: B)).1 h
  rw [← List.cons_append] at h2
  have h3 := ((hdrLinked_append_iff (p :: M) q B).1 h2).2
  refine (hdrLinked_append_iff A p (M' ++ q :: B)).2 ⟨?_, ?_⟩
  · refine h1.congr (fun z hz => hn z ?_) (fun y hy => hp y ?_)
    · rw [List.dropLast_concat] at hz; exact List.mem_append_left _ hz
    · rcases A with _ | ⟨a, A⟩
      · simp at hy
      · simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | hy
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ hy)
        · rw [hy]; simp
  · rw [← List.cons_append]
    refine (hdrLinked_append_iff (p :: M') q B).2 ⟨by rw [List.cons_append]; exact hmid, ?_⟩
    refine h3.congr (fun z hz => hn z ?_) (fun y hy => hp y ?_)
    · exact List.mem_append_right _ (List.dropLast_subset _ hz)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)

/-- The chain of an arena whose list is `l ++ t :: r`, around `t`. -/
theorem chain_around {base t e : Addr} {l r A B : List Addr} {p q : Addr}
    (hA : base :: l = A ++ [p]) (hB : r ++ [e] = q :: B) :
    base :: (l ++ t :: r) ++ [e] = A ++ p :: (t :: q :: B) := by
  have : base :: (l ++ t :: r) ++ [e] = (base :: l) ++ t :: (r ++ [e]) := by simp
  rw [this, hA, hB]; simp

/-- The chain of an arena whose list is `l ++ r`, around the gap between them. -/
theorem chain_gap {base e : Addr} {l r A B : List Addr} {p q : Addr}
    (hA : base :: l = A ++ [p]) (hB : r ++ [e] = q :: B) :
    base :: (l ++ r) ++ [e] = A ++ p :: (q :: B) := by
  have : base :: (l ++ r) ++ [e] = (base :: l) ++ (r ++ [e]) := by simp
  rw [this, hA, hB]; simp

/-- A list ending with `e` has a first element. -/
theorem exists_head_cons (r : List Addr) (e : Addr) : ∃ q B, r ++ [e] = q :: B := by
  cases r with
  | nil => exact ⟨e, [], rfl⟩
  | cons a r => exact ⟨a, r ++ [e], rfl⟩

/-- A real block's `next`, a header of the arena, lies inside it. -/
theorem Tiled.next_bound {σ : Type} [WordMem σ] {m : σ} {base len x : Addr} {xs : List Addr}
    (h : Tiled m base len xs) (hx : x ∈ xs) : next m x + 16 ≤ base + len := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hx
  obtain ⟨A, p, hA⟩ := exists_concat_of_ne_nil (List.cons_ne_nil base l)
  obtain ⟨q, B, hB⟩ := exists_head_cons r (endFence base len)
  have hc := chain_around (t := x) hA hB
  have hch := h.chain
  have hbd := h.bounds
  rw [hc] at hch hbd
  obtain ⟨-, -, hch3⟩ := hdrLinked_cons_cons.1 ((hdrLinked_append_iff A p _).1 hch).2
  rw [(hdrLinked_cons_cons.1 hch3).1]
  exact (hbd q (by simp)).2

/-- Every header of a tiled arena but the front fence has its `prev` at a header before it. -/
theorem Tiled.prev_header {σ : Type} [WordMem σ] {m : σ} {base len x : Addr} {xs : List Addr}
    (h : Tiled m base len xs) (hx : x ∈ base :: xs ++ [endFence base len]) (hne : x ≠ base) :
    prev m x ∈ base :: xs ++ [endFence base len] ∧ prev m x < x := by
  obtain ⟨l, r, e⟩ := List.append_of_mem hx
  cases l with
  | nil =>
    rw [List.cons_append, List.nil_append, List.cons.injEq] at e
    exact absurd e.1.symm hne
  | cons c l =>
    obtain ⟨A, p, hA⟩ := exists_concat_of_ne_nil (List.cons_ne_nil c l)
    have hc := h.chain
    have hs := h.sorted
    rw [e, hA, List.append_assoc, List.singleton_append] at hc hs ⊢
    obtain ⟨-, pp, -⟩ := hdrLinked_cons_cons.1 ((hdrLinked_append_iff A p _).1 hc).2
    have := (pairwise_mid hs).2 x List.mem_cons_self
    rw [pp]
    exact ⟨by simp, by dsimp only [Addr] at *; omega⟩

/-- **Two tiled arenas that share a header have the same base**, for bases other than null:
`prev` leads back from the shared header to both front fences, and a front fence's `prev` is
null. So an operation that writes only words of its arena's own headers, such as `merge`, writes
no header of an arena at another base, even one that overlapped it. -/
theorem Tiled.base_eq_of_header {σ : Type} [WordMem σ] {m : σ} {base base' len len' : Addr}
    {xs ys : List Addr} (h : Tiled m base len xs) (h' : Tiled m base' len' ys)
    (hb : base ≠ null) (hb' : base' ≠ null) (x : Addr)
    (hx : x ∈ base :: xs ++ [endFence base len])
    (hx' : x ∈ base' :: ys ++ [endFence base' len']) : base = base' := by
  have fence : ∀ {b l : Addr} {zs : List Addr}, Tiled m b l zs → b ≠ null →
      x ∈ b :: zs ++ [endFence b l] → prev m x = null → x = b := by
    intro b l zs ht hn hz hp
    refine Classical.byContradiction fun hne => ?_
    have := (ht.bounds _ (ht.prev_header hz hne).1).1
    rw [hp] at this
    unfold null at *; dsimp only [Addr] at *; omega
  by_cases e : x = base
  · rw [← e]; exact fence h' hb' hx' (by rw [e]; exact h.front.1)
  · by_cases e' : x = base'
    · exact absurd (fence h hb hx (by rw [e']; exact h'.front.1)) e
    · have p := h.prev_header hx e
      exact h.base_eq_of_header h' hb hb' _ p.1 (h'.prev_header hx' e').1
termination_by x
decreasing_by exact p.2

/-! ## The list is determined by the memory -/

/-- **The headers met along `next`** from `x` before `stop`, for at most `fuel` steps. A proof
device, which no Rust function runs: it shows that the memory determines a tiling's list. -/
def walk (m : σ) (stop : Addr) : Nat → Addr → List Addr
  | 0, _ => []
  | f + 1, x => if next m x = stop then [] else next m x :: walk m stop f (next m x)

/-- **The walk along linked headers** from `x` to `e` meets the headers between them, given
more steps than there are. -/
theorem walk_of_hdrLinked {m : σ} {e : Addr} : ∀ {ys : List Addr} {x : Addr} {f : Nat},
    HdrLinked m (x :: ys ++ [e]) → ys.length < f → walk m e f x = ys
  | [], _, f + 1, h, _ => by
    have e₁ := (hdrLinked_cons_cons.1 h).1
    simp only [walk, e₁, ↓reduceIte]
  | y :: ys, x, f + 1, h, hf => by
    have h' := h
    rw [List.cons_append, List.cons_append] at h'
    obtain ⟨e₁, -, h''⟩ := hdrLinked_cons_cons.1 h'
    have hy : y ≠ e := by
      have := HdrLinked.span (x := y) (l := ys) (by rw [List.cons_append]; exact h'')
      dsimp only [Addr] at *; omega
    rw [← List.cons_append] at h''
    simp only [walk, e₁, hy, ↓reduceIte, walk_of_hdrLinked h'' (by simp at hf; omega)]

/-- **A tiling's list is the walk** from the front fence to the back fence. -/
theorem Tiled.walk_eq {m : σ} {base len : Addr} {xs : List Addr} (h : Tiled m base len xs) :
    walk m (endFence base len) len base = xs := by
  have hs := h.chain.span
  unfold endFence at hs
  exact walk_of_hdrLinked h.chain (by dsimp only [Addr] at *; omega)

/-- **A tiling's list is unique.** -/
theorem Tiled.unique {m : σ} {base len : Addr} {xs ys : List Addr} (h : Tiled m base len xs)
    (h' : Tiled m base len ys) : xs = ys :=
  h.walk_eq.symm.trans h'.walk_eq

/-- Some list tiles the arena exactly when the walk does. -/
theorem exists_tiled_iff {m : σ} {base len : Addr} :
    (∃ xs, Tiled m base len xs) ↔ Tiled m base len (walk m (endFence base len) len base) :=
  ⟨fun ⟨_, h⟩ => h.walk_eq ▸ h, fun h => ⟨_, h⟩⟩

instance (m : σ) (base len : Addr) : Decidable (∃ xs, Tiled m base len xs) :=
  decidable_of_iff _ exists_tiled_iff.symm


/-! ## Theorem 2: `link_after`, `unlink` and the flag writes

Each keeps an arena tiled, as an edit of its list (`docs/memory-layer.md` §4, theorem 2). The
proofs read the headers around the edit (`linkAfter_reads`, the `set_next` lemmas of
`Mem/Rd.lean`) and leave every other header alone by the write sets (`linkAfter_frame`,
`unlink_frame`): the headers are at multiples of 16 and in increasing order (`Tiled.aligned`,
`Tiled.sorted`), so no other header's words are written. -/

section Theorem2

variable [LawfulWordMem σ]

/-- **`set_used` keeps an arena tiled**, its list unchanged, for a real block. -/
theorem setUsed_tiled {m : σ} {base len x : Addr} {xs : List Addr} (h : Tiled m base len xs)
    (hx : x ∈ xs) : Tiled (setUsed m x) base len xs := by
  have hal := h.aligned
  have hxa : x % 16 = 0 := hal x (by simp [hx])
  have hbx := h.lt_end hx
  have hba := h.extent.1
  have kp : ∀ y, y % 16 = 0 → prev (setUsed m x) y = prev m y := fun y hy =>
    prev_setUsed (by dsimp only [Addr] at *; omega)
  refine ⟨h.chain.congr (fun z _ => next_setUsed m x z)
    (fun y hy => kp y (hal y (List.mem_of_mem_tail hy))), h.extent, ?_, ?_, ?_⟩
  · rw [kp base hba, used_setUsed_ne (by dsimp only [Addr] at *; omega), size_setUsed]
    exact h.front
  · rw [used_setUsed_ne (by dsimp only [Addr] at *; omega), size_setUsed]; exact h.back
  · intro y hy; rw [size_setUsed]; exact h.real y hy

/-- **`set_unused` keeps an arena tiled**, its list unchanged, for a real block. -/
theorem setUnused_tiled {m : σ} {base len x : Addr} {xs : List Addr} (h : Tiled m base len xs)
    (hx : x ∈ xs) : Tiled (setUnused m x) base len xs := by
  have hal := h.aligned
  have hxa : x % 16 = 0 := hal x (by simp [hx])
  have hbx := h.lt_end hx
  have hba := h.extent.1
  have kp : ∀ y, y % 16 = 0 → prev (setUnused m x) y = prev m y := fun y hy =>
    prev_setUnused (by dsimp only [Addr] at *; omega)
  refine ⟨h.chain.congr (fun z _ => next_setUnused m x z)
    (fun y hy => kp y (hal y (List.mem_of_mem_tail hy))), h.extent, ?_, ?_, ?_⟩
  · rw [kp base hba, used_setUnused_ne (by dsimp only [Addr] at *; omega), size_setUnused]
    exact h.front
  · rw [used_setUnused_ne (by dsimp only [Addr] at *; omega), size_setUnused]; exact h.back
  · intro y hy; rw [size_setUnused]; exact h.real y hy

/-- **`BlockHeader::unlink` removes a block from a tiled arena** (`Tree::merge`): `t`'s bytes
join its predecessor's payload, and the list loses `t`. No other condition: every block of the
list has a predecessor, a real block or the front fence. -/
theorem unlink_tiled {m : σ} {base len t : Addr} {l r : List Addr}
    (h : Tiled m base len (l ++ t :: r)) : Tiled (unlink m t) base len (l ++ r) := by
  obtain ⟨A, p, hA⟩ := exists_concat_of_ne_nil (List.cons_ne_nil base l)
  obtain ⟨q, B, hB⟩ := exists_head_cons r (endFence base len)
  have hc := chain_around (t := t) hA hB
  have hc' := chain_gap hA hB
  have hch := h.chain
  have hal := h.aligned
  have hbd := h.bounds
  have hso := h.sorted
  have hext := h.extent
  rw [hc] at hch hal hbd hso
  -- the links around t
  have hch2 := ((hdrLinked_append_iff A p _).1 hch).2
  obtain ⟨npt, ptp, hch3⟩ := hdrLinked_cons_cons.1 hch2
  obtain ⟨ntq, pqt, -⟩ := hdrLinked_cons_cons.1 hch3
  -- the order and alignment of the headers
  obtain ⟨hAp, hpR⟩ := pairwise_mid hso
  have hso' : ((A ++ [p, t]) ++ q :: B).Pairwise (fun a b => a + 16 ≤ b) := by simpa using hso
  obtain ⟨hLq, hqB⟩ := pairwise_mid hso'
  have mem : ∀ y, y ∈ A ∨ y = p ∨ y = t ∨ y = q ∨ y ∈ B →
      y ∈ A ++ p :: t :: q :: B := by
    intro y hy; simp only [List.mem_append, List.mem_cons]; exact hy
  have hpt := hpR t (by simp)
  have htq := hLq t (by simp)
  have hpa := hal p (mem p (by simp))
  have hqa := hal q (mem q (by simp))
  have hqb := hbd q (mem q (by simp))
  have hb0 : base ∈ A ++ [p] := by rw [← hA]; exact List.mem_cons_self
  have hbase : base = p ∨ base + 16 ≤ p := by
    rcases List.mem_append.1 hb0 with hb | hb
    · exact .inr (hAp base hb)
    · exact .inl (List.mem_singleton.1 hb)
  have he0 : endFence base len ∈ q :: B := by rw [← hB]; simp
  have hend : endFence base len = q ∨ q + 16 ≤ endFence base len := by
    rcases List.mem_cons.1 he0 with he | he
    · exact .inl he
    · exact .inr (hqB _ he)
  have hea := hal (endFence base len) (mem _ (by
    rcases List.mem_cons.1 he0 with he | he <;> simp [he]))
  have hba := hext.1
  unfold unlink
  rw [ntq, ptp]
  -- what the two writes leave
  have rp : next (setNext (setPrev m q p) p q) p = q :=
    next_setNext_self _ _ (by dsimp only [Addr] at *; omega)
      (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
  have rq : prev (setNext (setPrev m q p) p q) q = p := by
    rw [prev_setNext (by dsimp only [Addr] at *; omega),
      prev_setPrev_self _ _ (by dsimp only [Addr] at *; omega)]
  have sp : (size (setNext (setPrev m q p) p q) p).toNat = q - (p + 16) :=
    toNat_size_setNext_self _ _ (by dsimp only [Addr] at *; omega)
      (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
  have up : used (setNext (setPrev m q p) p q) p = used m p := by
    rw [used_setNext_self _ _ (by dsimp only [Addr] at *; omega)
      (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega),
      used_setPrev (by dsimp only [Addr] at *; omega)]
  have kn : ∀ y, y % 16 = 0 → y ≠ p →
      next (setNext (setPrev m q p) p q) y = next m y ∧
      size (setNext (setPrev m q p) p q) y = size m y ∧
      used (setNext (setPrev m q p) p q) y = used m y := by
    intro y hy hne
    rw [next_setNext_ne hne, next_setPrev (by dsimp only [Addr] at *; omega),
      size_setNext_ne hne, size_setPrev (by dsimp only [Addr] at *; omega),
      used_setNext_ne hne, used_setPrev (by dsimp only [Addr] at *; omega)]
    exact ⟨rfl, rfl, rfl⟩
  have kp : ∀ y, y % 16 = 0 → y ≠ q → prev (setNext (setPrev m q p) p q) y = prev m y := by
    intro y hy hne
    rw [prev_setNext (by dsimp only [Addr] at *; omega), prev_setPrev_ne hne]
  refine ⟨?_, hext, ?_, ?_, ?_⟩
  · rw [hc']
    refine HdrLinked.splice (M := [t]) (M' := []) hch
      (hdrLinked_cons_cons.2 ⟨rp, rq, trivial⟩) (fun z hz => ?_) (fun y hy => ?_)
    · have hza : z % 16 = 0 := hal z (by
        rcases List.mem_append.1 hz with hz | hz
        · exact List.mem_append_left _ hz
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
      refine (kn z hza ?_).1
      rcases List.mem_append.1 hz with hz | hz
      · have := hAp z hz; dsimp only [Addr] at *; omega
      · rcases List.mem_cons.1 hz with hz | hz
        · rw [hz]; dsimp only [Addr] at *; omega
        · have := hqB z hz; dsimp only [Addr] at *; omega
    · have hya : y % 16 = 0 := hal y (by
        rcases List.mem_append.1 hy with hy | hy
        · exact List.mem_append_left _ hy
        · rcases List.mem_cons.1 hy with hy | hy
          · rw [hy]; simp
          · simp [hy])
      refine kp y hya ?_
      rcases List.mem_append.1 hy with hy | hy
      · have := hAp y hy; dsimp only [Addr] at *; omega
      · rcases List.mem_cons.1 hy with hy | hy
        · rw [hy]; dsimp only [Addr] at *; omega
        · have := hqB y hy; dsimp only [Addr] at *; omega
  · refine ⟨?_, ?_, ?_⟩
    · rw [kp base hba (by dsimp only [Addr] at *; omega)]; exact h.front.1
    · rcases hbase with hb | hb
      · rw [hb, up, ← hb]; exact h.front.2.1
      · rw [(kn base hba (by dsimp only [Addr] at *; omega)).2.2]; exact h.front.2.1
    · rcases hbase with hb | hb
      · rw [hb, sp]; dsimp only [Addr] at *; omega
      · rw [(kn base hba (by dsimp only [Addr] at *; omega)).2.1]; exact h.front.2.2
  · have hep : endFence base len ≠ p := by dsimp only [Addr] at *; omega
    rw [(kn _ hea hep).2.2, (kn _ hea hep).2.1]; exact h.back
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · have hxr := h.real x (List.mem_append_left _ hx)
      by_cases hxp : x = p
      · rw [hxp] at hxr ⊢
        rw [sp]
        have e := npt; rw [next_eq] at e
        dsimp only [Addr] at *; omega
      · have hxa : x % 16 = 0 := hal x (by
          have : x ∈ A ++ [p] := by rw [← hA]; exact List.mem_cons_of_mem _ hx
          rcases List.mem_append.1 this with h' | h'
          · exact List.mem_append_left _ h'
          · simp at h'; exact absurd h' hxp)
        rw [(kn x hxa hxp).2.1]; exact hxr
    · have hxr := h.real x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
      have hxq : x ∈ q :: B := by rw [← hB]; exact List.mem_append_left _ hx
      have hxa : x % 16 = 0 := hal x (by
        rcases List.mem_cons.1 hxq with h' | h'
        · rw [h']; simp
        · simp [h'])
      have hxp : x ≠ p := by
        rcases List.mem_cons.1 hxq with h' | h'
        · rw [h']; dsimp only [Addr] at *; omega
        · have := hqB x h'; dsimp only [Addr] at *; omega
      rw [(kn x hxa hxp).2.1]; exact hxr

/-- **`unlink`'s predecessor grows by the removed block**, header included, and keeps its
flag. -/
theorem unlink_pred {m : σ} {base len t p : Addr} {l r A : List Addr}
    (h : Tiled m base len (l ++ t :: r)) (hA : base :: l = A ++ [p]) :
    (size (unlink m t) p).toNat = (size m p).toNat + 16 + (size m t).toNat ∧
    used (unlink m t) p = used m p := by
  obtain ⟨q, B, hB⟩ := exists_head_cons r (endFence base len)
  have hc := chain_around (t := t) hA hB
  have hch := h.chain
  have hal := h.aligned
  have hbd := h.bounds
  have hext := h.extent
  rw [hc] at hch hal hbd
  obtain ⟨npt, ptp, hch3⟩ := hdrLinked_cons_cons.1 ((hdrLinked_append_iff A p _).1 hch).2
  obtain ⟨ntq, -, -⟩ := hdrLinked_cons_cons.1 hch3
  have hpa := hal p (by simp)
  have hqa := hal q (by simp)
  have hqb := hbd q (by simp)
  have e1 := npt
  have e2 := ntq
  rw [next_eq] at e1 e2
  unfold unlink
  rw [ntq, ptp]
  refine ⟨?_, ?_⟩
  · rw [toNat_size_setNext_self _ _ (by dsimp only [Addr] at *; omega)
      (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)]
    dsimp only [Addr] at *; omega
  · rw [used_setNext_self _ _ (by dsimp only [Addr] at *; omega)
      (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega),
      used_setPrev (by dsimp only [Addr] at *; omega)]

/-- **`BlockHeader::link_after(nw, link)` adds a block to a tiled arena** (the Rust's `this`
is `nw` here): `nw` goes between `link`, the last header of `base :: l`, and the next one. For
`nw` at a multiple of 16, leaving `link` its header and, if `link` is a real block, 48 bytes,
and leaving `nw` 48 bytes before the next header. `nw`'s flag is whatever its word held. -/
theorem linkAfter_tiled {m : σ} {base len nw link : Addr} {l r A : List Addr}
    (h : Tiled m base len (l ++ r)) (hA : base :: l = A ++ [link])
    (ht : nw % 16 = 0) (hl : link + 16 ≤ nw) (hreal : link = base ∨ link + 64 ≤ nw)
    (hn : nw + 64 ≤ next m link) :
    Tiled (linkAfter m nw link) base len (l ++ nw :: r) := by
  obtain ⟨q, B, hB⟩ := exists_head_cons r (endFence base len)
  have hc := chain_gap hA hB
  have hc' := chain_around (t := nw) hA hB
  have hb1 := List.pairwise_cons.1 h.sorted
  have hch := h.chain
  have hal := h.aligned
  have hbd := h.bounds
  have hso := h.sorted
  have hext := h.extent
  rw [hc] at hch hal hbd hso
  obtain ⟨nlq, plq, -⟩ := hdrLinked_cons_cons.1 ((hdrLinked_append_iff A link _).1 hch).2
  obtain ⟨hAl, hlR⟩ := pairwise_mid hso
  have hso' : ((A ++ [link]) ++ q :: B).Pairwise (fun a b => a + 16 ≤ b) := by simpa using hso
  obtain ⟨-, hqB⟩ := pairwise_mid hso'
  have mem : ∀ y, y ∈ A ∨ y = link ∨ y = q ∨ y ∈ B → y ∈ A ++ link :: q :: B := by
    intro y hy; simp only [List.mem_append, List.mem_cons]; exact hy
  have hla := hal link (mem link (by simp))
  have hqa := hal q (mem q (by simp))
  have hqb := hbd q (mem q (by simp))
  rw [nlq] at hn
  have hlq := hlR q List.mem_cons_self
  -- what link_after leaves
  have hn' : nw + 16 ≤ next m link := by rw [nlq]; dsimp only [Addr] at *; omega
  have hl4 : (nw - (link + 16)) % 4 = 0 := by dsimp only [Addr] at *; omega
  have hn4 : (next m link - (nw + 16)) % 4 = 0 := by rw [nlq]; dsimp only [Addr] at *; omega
  have hlt : next m link < 2^64 := by rw [nlq]; dsimp only [Addr] at *; omega
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, -, -⟩ := linkAfter_reads m nw link hl hn' hl4 hn4 hlt
  rw [nlq] at r2 r3
  have fr := fun a => linkAfter_frame m nw link hl hn' hn4 hlt (a := a)
  rw [nlq] at fr
  have k8 : ∀ y, y % 16 = 0 → y ≠ nw → y ≠ link →
      size (linkAfter m nw link) y = size m y ∧ used (linkAfter m nw link) y = used m y ∧
      next (linkAfter m nw link) y = next m y := fun y hy h1 h2 =>
    hdr_of_rd.2 (fr (y + 8) (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
      (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega))
  have k0 : ∀ y, y % 16 = 0 → y ≠ nw → y ≠ q →
      prev (linkAfter m nw link) y = prev m y := fun y hy h1 h2 =>
    hdr_of_rd.1 (fr y h1 (by dsimp only [Addr] at *; omega) h2 (by dsimp only [Addr] at *; omega))
  have sl : (size (linkAfter m nw link) link).toNat = nw - (link + 16) := by
    have a1 := r4; rw [next_eq] at a1; dsimp only [Addr] at *; omega
  have st : (size (linkAfter m nw link) nw).toNat = q - (nw + 16) := by
    have a2 := r2; rw [next_eq] at a2; dsimp only [Addr] at *; omega
  have hb0 : base ∈ A ++ [link] := by rw [← hA]; exact List.mem_cons_self
  have hbase : base = link ∨ base + 16 ≤ link := by
    rcases List.mem_append.1 hb0 with hb | hb
    · exact .inr (hAl base hb)
    · exact .inl (List.mem_singleton.1 hb)
  have he0 : endFence base len ∈ q :: B := by rw [← hB]; simp
  have hend : endFence base len = q ∨ q + 16 ≤ endFence base len := by
    rcases List.mem_cons.1 he0 with he | he
    · exact .inl he
    · exact .inr (hqB _ he)
  have hea := hal (endFence base len) (mem _ (by
    rcases List.mem_cons.1 he0 with he | he <;> simp [he]))
  have hba := hext.1
  refine ⟨?_, hext, ?_, ?_, ?_⟩
  · rw [hc']
    refine HdrLinked.splice (M := []) (M' := [nw]) hch
      (hdrLinked_cons_cons.2 ⟨r4, r1, hdrLinked_cons_cons.2 ⟨r2, r3, trivial⟩⟩)
      (fun z hz => ?_) (fun y hy => ?_)
    · rcases List.mem_append.1 hz with hz | hz
      · have a3 := hAl z hz; have a4 := hal z (List.mem_append_left _ hz)
        exact (k8 z a4 (by dsimp only [Addr] at *; omega)
          (by dsimp only [Addr] at *; omega)).2.2
      · have hza : z % 16 = 0 := hal z (by
          rcases List.mem_cons.1 hz with hz | hz
          · rw [hz]; simp
          · simp [hz])
        have : q ≤ z := by
          rcases List.mem_cons.1 hz with hz | hz
          · rw [hz]; dsimp only [Addr] at *; omega
          · have a5 := hqB z hz; dsimp only [Addr] at *; omega
        exact (k8 z hza (by dsimp only [Addr] at *; omega)
          (by dsimp only [Addr] at *; omega)).2.2
    · rcases List.mem_append.1 hy with hy | hy
      · have a6 := hAl y hy; have a7 := hal y (List.mem_append_left _ hy)
        exact k0 y a7 (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
      · rcases List.mem_cons.1 hy with hy | hy
        · rw [hy]; exact r7
        · have a8 := hqB y hy; have a9 := hal y (by simp [hy])
          exact k0 y a9 (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
  · refine ⟨?_, ?_, ?_⟩
    · rw [k0 base hba (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)]
      exact h.front.1
    · rcases hbase with hb | hb
      · rw [hb, r6, ← hb]; exact h.front.2.1
      · rw [(k8 base hba (by dsimp only [Addr] at *; omega)
          (by dsimp only [Addr] at *; omega)).2.1]; exact h.front.2.1
    · rcases hbase with hb | hb
      · rw [hb, sl]; dsimp only [Addr] at *; omega
      · rw [(k8 base hba (by dsimp only [Addr] at *; omega)
          (by dsimp only [Addr] at *; omega)).1]; exact h.front.2.2
  · have k := k8 _ hea (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
    rw [k.1, k.2.1]; exact h.back
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · have hxr := h.real x (List.mem_append_left _ hx)
      have hbx := hb1.1 x (by simp [hx])
      by_cases hxl : x = link
      · rw [hxl] at hxr hbx ⊢
        rw [sl]
        rcases hreal with hr | hr
        · rw [hr] at hbx; dsimp only [Addr] at *; omega
        · dsimp only [Addr] at *; omega
      · have hx' : x ∈ A := by
          have hxA : x ∈ A ++ [link] := by rw [← hA]; exact List.mem_cons_of_mem _ hx
          rcases List.mem_append.1 hxA with h' | h'
          · exact h'
          · exact absurd (List.mem_singleton.1 h') hxl
        have a10 := hAl x hx'; have a11 := hal x (List.mem_append_left _ hx')
        rw [(k8 x a11 (by dsimp only [Addr] at *; omega) hxl).1]; exact hxr
    · rcases List.mem_cons.1 hx with hx | hx
      · rw [hx, st]; dsimp only [Addr] at *; omega
      · have hxr := h.real x (List.mem_append_right _ hx)
        have hxq : x ∈ q :: B := by rw [← hB]; exact List.mem_append_left _ hx
        have hxa : x % 16 = 0 := hal x (by
          rcases List.mem_cons.1 hxq with h' | h'
          · rw [h']; simp
          · simp [h'])
        have : q ≤ x := by
          rcases List.mem_cons.1 hxq with h' | h'
          · rw [h']; dsimp only [Addr] at *; omega
          · have a12 := hqB x h'; dsimp only [Addr] at *; omega
        rw [(k8 x hxa (by dsimp only [Addr] at *; omega)
          (by dsimp only [Addr] at *; omega)).1]; exact hxr

/-! ## Theorem 2: `split_block` and `shift_block`

Each is `link_after` and `set_unused`, `shift_block` after an `unlink`, so the theorems above
compose. -/

/-- `split_block`'s offset `size + size_of::<BlockHeader>()` does not wrap, for a size 16
bytes below `2^64` or more. -/
theorem toNat_add_header {n : Usize} (h : n.toNat + 16 < 2^64) :
    (n + BLOCK_HEADER).toNat = n.toNat + 16 := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt h

/-- **`split_block(b, n)` cuts a block of a tiled arena in two**: `b` keeps `n` bytes, and a
block at `b + 16 + n` (the Rust's `split_point`) takes the rest, after `b` in the list. For `n`
a multiple of 16 and 56 bytes or more below `b`'s size, which is `split_block`'s contract
(`SPLIT_REMAINDER_MIN`), and at least 48 bytes, which the contract does not ask but every call
site passes: a normalized size or a padding block's `alignment_offs - 16`. -/
theorem splitBlock_tiled {m : σ} {base len b : Addr} {l r : List Addr} {n : Usize}
    (h : Tiled m base len (l ++ b :: r)) (h16 : n.toNat % 16 = 0) (h48 : 48 ≤ n.toNat)
    (hsz : n.toNat + 56 ≤ (size m b).toNat) :
    Tiled (setUnused (linkAfter m (b + (n + BLOCK_HEADER).toNat) b) (b + (n + BLOCK_HEADER).toNat))
      base len (l ++ b :: (b + 16 + n.toNat) :: r) := by
  have hbm : b ∈ base :: (l ++ b :: r) ++ [endFence base len] := by simp
  have hba := h.aligned b hbm
  have hbr := h.real b (by simp)
  have hbd := h.bounds b hbm
  have hext := h.extent
  have hnw : b + (n + BLOCK_HEADER).toNat = b + 16 + n.toNat := by
    rw [toNat_add_header (by have := (size m b).isLt; dsimp only [Addr] at *; omega)]
    dsimp only [Addr]; omega
  rw [hnw]
  have h' : Tiled m base len ((l ++ [b]) ++ r) := by simpa using h
  have hl := linkAfter_tiled (nw := b + 16 + n.toNat) (link := b) h' (A := base :: l) (by simp)
    (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
    (.inr (by dsimp only [Addr] at *; omega))
    (by rw [next_eq]; dsimp only [Addr] at *; omega)
  have hu := setUnused_tiled hl (x := b + 16 + n.toNat) (by simp)
  simpa using hu

/-- **What `split_block` leaves in the two blocks**: `b` holds `n` bytes and keeps its flag,
the new block holds the rest and is unused. -/
theorem splitBlock_reads {m : σ} {base len b : Addr} {l r : List Addr} {n : Usize}
    (h : Tiled m base len (l ++ b :: r)) (h16 : n.toNat % 16 = 0) (h48 : 48 ≤ n.toNat)
    (hsz : n.toNat + 56 ≤ (size m b).toNat) :
    let m' := setUnused (linkAfter m (b + (n + BLOCK_HEADER).toNat) b)
      (b + (n + BLOCK_HEADER).toNat)
    (size m' b).toNat = n.toNat ∧ used m' b = used m b ∧
    (size m' (b + 16 + n.toNat)).toNat = (size m b).toNat - n.toNat - 16 ∧
    used m' (b + 16 + n.toNat) = false := by
  intro m'
  have hbm : b ∈ base :: (l ++ b :: r) ++ [endFence base len] := by simp
  have hba := h.aligned b hbm
  have hbr := h.real b (by simp)
  have hbd := h.bounds b hbm
  have hext := h.extent
  have hnw : b + (n + BLOCK_HEADER).toNat = b + 16 + n.toNat := by
    rw [toNat_add_header (by have := (size m b).isLt; dsimp only [Addr] at *; omega)]
    dsimp only [Addr]; omega
  have hnb := h.next_bound (x := b) (by simp)
  rw [next_eq] at hnb
  simp only [m', hnw]
  obtain ⟨-, r2, -, r4, -, r6, -, -, -⟩ := linkAfter_reads m (b + 16 + n.toNat) b
    (by dsimp only [Addr] at *; omega) (by rw [next_eq]; dsimp only [Addr] at *; omega)
    (by dsimp only [Addr] at *; omega) (by rw [next_eq]; dsimp only [Addr] at *; omega)
    (by rw [next_eq]; dsimp only [Addr] at *; omega)
  rw [next_eq, next_eq] at r2
  rw [next_eq] at r4
  rw [size_setUnused, size_setUnused, used_setUnused_ne (by dsimp only [Addr] at *; omega),
    used_setUnused_self, r6]
  refine ⟨by dsimp only [Addr] at *; omega, rfl, by dsimp only [Addr] at *; omega, rfl⟩

/-- **`shift_block(b, offs)` moves a block's header up in a tiled arena**: its first `offs`
bytes join the block before it (a real block or the front fence), and the list has `b + offs`
in `b`'s place. For `offs` a multiple of 16 that leaves the moved block 48 bytes (both call
sites' conditions). `offs = 0` is allowed: the Rust's `debug_assert!(offs > 0)` is not
needed, a shift by 0 links the block back in place. -/
theorem shiftBlock_tiled {m : σ} {base len b : Addr} {l r : List Addr} {offs : Usize}
    (h : Tiled m base len (l ++ b :: r)) (h16 : offs.toNat % 16 = 0)
    (ho : offs.toNat + 48 ≤ (size m b).toNat) :
    Tiled (setUnused (linkAfter (unlink m b) (b + offs.toNat) (prev m b)) (b + offs.toNat))
      base len (l ++ (b + offs.toNat) :: r) := by
  obtain ⟨A, p, hA⟩ := exists_concat_of_ne_nil (List.cons_ne_nil base l)
  obtain ⟨q, B, hB⟩ := exists_head_cons r (endFence base len)
  have hc := chain_around (t := b) hA hB
  have hch := h.chain
  have hal := h.aligned
  rw [hc] at hch hal
  obtain ⟨npb, pbp, -⟩ := hdrLinked_cons_cons.1 ((hdrLinked_append_iff A p _).1 hch).2
  have hpa := hal p (by simp)
  have hba := hal b (by simp)
  have hbr := (h.real b (by simp)).2
  have e1 := npb
  rw [next_eq] at e1
  obtain ⟨sp, -⟩ := unlink_pred h hA
  have hn1 : next (unlink m b) p = b + 16 + (size m b).toNat := by
    rw [next_eq, sp]; dsimp only [Addr] at *; omega
  have hreal : p = base ∨ p + 64 ≤ b + offs.toNat := by
    have hp : p ∈ base :: l := by rw [hA]; simp
    rcases List.mem_cons.1 hp with hp | hp
    · exact .inl hp
    · have := (h.real p (List.mem_append_left _ hp)).1
      exact .inr (by dsimp only [Addr] at *; omega)
  rw [pbp]
  have hl := linkAfter_tiled (nw := b + offs.toNat) (link := p) (unlink_tiled h) hA
    (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega) hreal
    (by rw [hn1]; dsimp only [Addr] at *; omega)
  exact setUnused_tiled hl (x := b + offs.toNat) (by simp)

/-- **What `shift_block` leaves in the two blocks**: the block before (`prev m b`) grows by
`offs` and keeps its flag, the moved block loses `offs` bytes and is unused. -/
theorem shiftBlock_reads {m : σ} {base len b : Addr} {l r : List Addr} {offs : Usize}
    (h : Tiled m base len (l ++ b :: r)) (h16 : offs.toNat % 16 = 0)
    (ho : offs.toNat + 48 ≤ (size m b).toNat) :
    let m' := setUnused (linkAfter (unlink m b) (b + offs.toNat) (prev m b)) (b + offs.toNat)
    (size m' (prev m b)).toNat = (size m (prev m b)).toNat + offs.toNat ∧
    used m' (prev m b) = used m (prev m b) ∧
    (size m' (b + offs.toNat)).toNat = (size m b).toNat - offs.toNat ∧
    used m' (b + offs.toNat) = false := by
  intro m'
  obtain ⟨A, p, hA⟩ := exists_concat_of_ne_nil (List.cons_ne_nil base l)
  obtain ⟨q, B, hB⟩ := exists_head_cons r (endFence base len)
  have hc := chain_around (t := b) hA hB
  have hch := h.chain
  have hal := h.aligned
  have hbd := h.bounds
  rw [hc] at hch hal hbd
  obtain ⟨npb, pbp, -⟩ := hdrLinked_cons_cons.1 ((hdrLinked_append_iff A p _).1 hch).2
  have hpa := hal p (by simp)
  have hba := hal b (by simp)
  have hbb := hbd b (by simp)
  have hbr := (h.real b (by simp)).2
  have hext := h.extent
  have hnb := h.next_bound (x := b) (by simp)
  rw [next_eq] at hnb
  have e1 := npb
  rw [next_eq] at e1
  obtain ⟨sp, up⟩ := unlink_pred h hA
  have hn1 : next (unlink m b) p = b + 16 + (size m b).toNat := by
    rw [next_eq, sp]; dsimp only [Addr] at *; omega
  simp only [m', pbp]
  obtain ⟨-, r2, -, r4, -, r6, -, -, -⟩ := linkAfter_reads (unlink m b) (b + offs.toNat) p
    (by dsimp only [Addr] at *; omega) (by rw [hn1]; dsimp only [Addr] at *; omega)
    (by dsimp only [Addr] at *; omega) (by rw [hn1]; dsimp only [Addr] at *; omega)
    (by rw [hn1]; dsimp only [Addr] at *; omega)
  rw [hn1, next_eq] at r2
  rw [next_eq] at r4
  rw [size_setUnused, size_setUnused, used_setUnused_ne (by dsimp only [Addr] at *; omega),
    used_setUnused_self, r6, up]
  refine ⟨by dsimp only [Addr] at *; omega, rfl, by dsimp only [Addr] at *; omega, rfl⟩

/-! ## The primitives write only in their arena

`Tiled.frame` carries a tiling to a memory that agrees on its bytes; these are that hypothesis
for every other arena. Each holds under the conditions of its `_tiled` theorem (`split_block`'s
without its minimum size), for every word outside `base` to `base + len`. -/

/-- A real block's `prev`, a header of the arena, comes before it. -/
theorem Tiled.prev_bound {σ : Type} [WordMem σ] {m : σ} {base len x : Addr} {xs : List Addr}
    (h : Tiled m base len xs) (hx : x ∈ xs) : base ≤ prev m x ∧ prev m x + 16 ≤ x := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hx
  obtain ⟨A, p, hA⟩ := exists_concat_of_ne_nil (List.cons_ne_nil base l)
  obtain ⟨q, B, hB⟩ := exists_head_cons r (endFence base len)
  have hc := chain_around (t := x) hA hB
  have hch := h.chain
  have hbd := h.bounds
  have hso := h.sorted
  rw [hc] at hch hbd hso
  obtain ⟨-, pxp, -⟩ := hdrLinked_cons_cons.1 ((hdrLinked_append_iff A p _).1 hch).2
  rw [pxp]
  exact ⟨(hbd p (by simp)).1, (pairwise_mid hso).2 x (by simp)⟩

/-- `set_used` on a real block writes no word outside the arena. -/
theorem setUsed_outside {m : σ} {base len x : Addr} {xs : List Addr} (h : Tiled m base len xs)
    (hx : x ∈ xs) {a : Addr} (ha : a < base ∨ base + len ≤ a) :
    rd (setUsed m x) a = rd m a := by
  have hb := h.bounds x (by simp [hx])
  unfold setUsed sfAddr
  exact rd_wr_of_ne (by dsimp only [Addr] at *; omega)

/-- `set_unused` on a real block writes no word outside the arena. -/
theorem setUnused_outside {m : σ} {base len x : Addr} {xs : List Addr}
    (h : Tiled m base len xs) (hx : x ∈ xs) {a : Addr} (ha : a < base ∨ base + len ≤ a) :
    rd (setUnused m x) a = rd m a := by
  have hb := h.bounds x (by simp [hx])
  unfold setUnused sfAddr
  exact rd_wr_of_ne (by dsimp only [Addr] at *; omega)

/-- **`unlink` of a real block writes no word outside the arena** (`Tree::merge`). -/
theorem unlink_outside {m : σ} {base len t : Addr} {xs : List Addr} (h : Tiled m base len xs)
    (ht : t ∈ xs) {a : Addr} (ha : a < base ∨ base + len ≤ a) :
    rd (unlink m t) a = rd m a := by
  have hb := h.bounds t (by simp [ht])
  have hn := h.next_bound ht
  have hp := h.prev_bound ht
  rw [next_eq] at hn
  exact unlink_frame m t (by rw [next_eq]; dsimp only [Addr] at *; omega)
    (by dsimp only [Addr] at *; omega)

/-- `link_after`, after the last header of `base :: l`, writes no word outside the arena. -/
theorem linkAfter_outside {m : σ} {base len nw link : Addr} {l r A : List Addr}
    (h : Tiled m base len (l ++ r)) (hA : base :: l = A ++ [link])
    (ht : nw % 16 = 0) (hl : link + 16 ≤ nw) (hn : nw + 16 ≤ next m link)
    {a : Addr} (ha : a < base ∨ base + len ≤ a) :
    rd (linkAfter m nw link) a = rd m a := by
  obtain ⟨q, B, hB⟩ := exists_head_cons r (endFence base len)
  have hc := chain_gap hA hB
  have hch := h.chain
  have hal := h.aligned
  have hbd := h.bounds
  have hext := h.extent
  rw [hc] at hch hal hbd
  obtain ⟨nlq, -, -⟩ := hdrLinked_cons_cons.1 ((hdrLinked_append_iff A link _).1 hch).2
  have hqa := hal q (by simp)
  have hqb := hbd q (by simp)
  have hlb := hbd link (by simp)
  rw [nlq] at hn
  exact linkAfter_frame m nw link hl (by rw [nlq]; exact hn)
    (by rw [nlq]; dsimp only [Addr] at *; omega) (by rw [nlq]; dsimp only [Addr] at *; omega)
    (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
    (by rw [nlq]; dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)

/-- **`split_block` writes no word outside the arena**. -/
theorem splitBlock_outside {m : σ} {base len b : Addr} {l r : List Addr} {n : Usize}
    (h : Tiled m base len (l ++ b :: r)) (h16 : n.toNat % 16 = 0)
    (hsz : n.toNat + 56 ≤ (size m b).toNat) {a : Addr} (ha : a < base ∨ base + len ≤ a) :
    rd (setUnused (linkAfter m (b + (n + BLOCK_HEADER).toNat) b)
      (b + (n + BLOCK_HEADER).toNat)) a = rd m a := by
  have hba := h.aligned b (by simp)
  have hbd := h.bounds b (by simp)
  have hnb := h.next_bound (x := b) (by simp)
  have hnw : b + (n + BLOCK_HEADER).toNat = b + 16 + n.toNat := by
    rw [toNat_add_header (by have := (size m b).isLt; dsimp only [Addr] at *; omega)]
    dsimp only [Addr]; omega
  rw [hnw]
  have h' : Tiled m base len ((l ++ [b]) ++ r) := by simpa using h
  rw [next_eq] at hnb
  have hl := linkAfter_outside (nw := b + 16 + n.toNat) (link := b) h' (A := base :: l)
    (by simp) (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
    (by rw [next_eq]; dsimp only [Addr] at *; omega) ha
  rw [← hl]
  unfold setUnused sfAddr
  exact rd_wr_of_ne (by dsimp only [Addr] at *; omega)

/-- **`shift_block` writes no word outside the arena**. -/
theorem shiftBlock_outside {m : σ} {base len b : Addr} {l r : List Addr} {offs : Usize}
    (h : Tiled m base len (l ++ b :: r)) (h16 : offs.toNat % 16 = 0)
    (ho : offs.toNat + 48 ≤ (size m b).toNat) {a : Addr} (ha : a < base ∨ base + len ≤ a) :
    rd (setUnused (linkAfter (unlink m b) (b + offs.toNat) (prev m b)) (b + offs.toNat)) a =
      rd m a := by
  obtain ⟨A, p, hA⟩ := exists_concat_of_ne_nil (List.cons_ne_nil base l)
  obtain ⟨q, B, hB⟩ := exists_head_cons r (endFence base len)
  have hc := chain_around (t := b) hA hB
  have hch := h.chain
  rw [hc] at hch
  obtain ⟨npb, pbp, -⟩ := hdrLinked_cons_cons.1 ((hdrLinked_append_iff A p _).1 hch).2
  have hba := h.aligned b (by simp)
  have hbd := h.bounds b (by simp)
  have hnb := h.next_bound (x := b) (by simp)
  rw [next_eq] at npb hnb
  have hn1 : next (unlink m b) p = b + 16 + (size m b).toNat := by
    rw [next_eq, (unlink_pred h hA).1]; dsimp only [Addr] at *; omega
  rw [pbp]
  have hl := linkAfter_outside (nw := b + offs.toNat) (link := p) (unlink_tiled h) hA
    (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
    (by rw [hn1]; dsimp only [Addr] at *; omega) ha
  rw [← unlink_outside h (t := b) (by simp) ha, ← hl]
  unfold setUnused sfAddr
  exact rd_wr_of_ne (by dsimp only [Addr] at *; omega)

end Theorem2

/-! ## The model's functions

`Mem/Tree.lean`'s `splitBlock`, `shiftBlock` and their event wrappers `split`, `shift` and
`merge` always run, and change only the memory and, for the wrappers, the log by their one
event. With the memory theorems above, each keeps the arena tiled. -/

/-- **`splitBlock` runs**, changing only the memory, to the memory of `splitBlock_tiled`. -/
theorem splitBlock_run (s : State σ) (bl : Addr) (sz : Usize) :
    splitBlock bl sz s = some ((), { s with
      m := setUnused (linkAfter s.m (bl + (sz + BLOCK_HEADER).toNat) bl)
        (bl + (sz + BLOCK_HEADER).toNat) }) := rfl

/-- **`shiftBlock` runs** and returns the moved header, changing only the memory, to the memory
of `shiftBlock_tiled`. -/
theorem shiftBlock_run (s : State σ) (bl : Addr) (offs : Usize) :
    shiftBlock bl offs s = some (bl + offs.toNat, { s with
      m := setUnused (linkAfter (unlink s.m bl) (bl + offs.toNat) (prev s.m bl))
        (bl + offs.toNat) }) := rfl

/-- **`merge` runs**, logging its event and changing the memory as `unlink` does
(`unlink_tiled`). -/
theorem merge_run (s : State σ) (bl : Addr) :
    merge bl s = some ((), { s with m := unlink s.m bl, log := s.log ++ [.merge bl] }) := rfl

/-- **`split` runs**, logging its event, then as `splitBlock`. -/
theorem split_run (s : State σ) (bl : Addr) (sz : Usize) :
    split bl sz s = some ((), { s with
      m := setUnused (linkAfter s.m (bl + (sz + BLOCK_HEADER).toNat) bl)
        (bl + (sz + BLOCK_HEADER).toNat),
      log := s.log ++ [.split bl sz] }) := rfl

/-- **`shift` runs**, logging its event (the header before the move), then as `shiftBlock`. -/
theorem shift_run (s : State σ) (bl : Addr) (offs : Usize) :
    shift bl offs s = some (bl + offs.toNat, { s with
      m := setUnused (linkAfter (unlink s.m bl) (bl + offs.toNat) (prev s.m bl))
        (bl + offs.toNat),
      log := s.log ++ [.shift bl offs] }) := rfl

/-! ## Theorem 2: `add_block`

`add_block` makes eleven header writes, from the front fence to the back fence's `prev`, then
calls `coalesce_block`, which finds a fence on each side and does nothing. It assumes nothing of
the memory before: every header it lays out ends with a size and a flag it wrote. -/

/-- **Proof device** (`CONVENTIONS.md` § *Proof devices*): the memory after `addBlock`'s eleven
header writes, in its order, before its `coalesce_block`; `addBlock_eq` proves that `addBlock`
performs exactly them. -/
def addBlockMem (m : σ) (base : Addr) (sz : Usize) : σ :=
  let realFront := mem base
  let endFence := base + (sz - BLOCK_HEADER).toNat
  let m := setUsed (setSize (setPrev m base null) base 0) base
  let m := setUsed (setSize (setPrev m realFront base) realFront 0) realFront
  let m := setUsed (setSize m endFence 0) endFence
  setPrev (setNext (setUnused m realFront) realFront endFence) endFence realFront

/-- `addBlock` is its header writes, then `coalesce_block` on the real block. -/
theorem addBlock_eq (s : State σ) (fuel : Nat) (base : Addr) (sz : Usize) :
    addBlock fuel base sz s =
      coalesceBlock fuel (mem base) { s with m := addBlockMem s.m base sz } := rfl

/-- **`coalesce_block` between two used neighbours does nothing**: it returns its block, the
state unchanged, with any fuel. -/
theorem coalesceBlock_of_used (s : State σ) (fuel : Nat) {bl : Addr}
    (hn : used s.m (next s.m bl) = true) (hp : used s.m (prev s.m bl) = true) :
    coalesceBlock fuel bl s = some (bl, s) := by
  have e : coalesceBlock fuel bl s =
      (do
        if !used s.m (next s.m bl) then
          detach fuel (next s.m bl)
          merge (next s.m bl)
        let pv := prev (← getMem) bl
        if !used (← getMem) pv then
          detach fuel pv
          merge bl
          return pv
        else return bl : M σ Addr) s := rfl
  rw [e, hn]
  have e' : ((do
        let pv := prev (← getMem) bl
        if !used (← getMem) pv then
          detach fuel pv
          merge bl
          return pv
        else return bl : M σ Addr) s) =
      (if !used s.m (prev s.m bl) then
          (do detach fuel (prev s.m bl); merge bl; return prev s.m bl : M σ Addr)
        else return bl) s := rfl
  exact e'.trans (by rw [hp]; rfl)

/-- `add_block`'s offset of the back fence does not wrap. -/
theorem toNat_sub_header {sz : Usize} (h : 16 ≤ sz.toNat) :
    (sz - BLOCK_HEADER).toNat = sz.toNat - 16 := by
  have h16 : BLOCK_HEADER.toNat = 16 := rfl
  rw [BitVec.toNat_sub, h16]; have := sz.isLt; omega

section AddBlock

variable [LawfulWordMem σ]

/-- **`add_block`'s writes stay in the arena**: every word outside it reads as before,
for any size the Rust's contract allows. -/
theorem addBlockMem_frame (m : σ) {base : Addr} {sz : Usize} (h48 : 48 ≤ sz.toNat)
    {a : Addr} (ha : a < base ∨ base + sz.toNat ≤ a) :
    rd (addBlockMem m base sz) a = rd m a := by
  have he := toNat_sub_header (sz := sz) (by omega)
  unfold addBlockMem setNext setUsed setUnused setSize setPrev sfAddr
  simp only [he, mem_eq]
  repeat rw [rd_wr_of_ne]
  all_goals (dsimp only [Addr] at *; omega)

/-- **`add_block`'s writes tile the arena** with one real block, unused, which takes all but the
three headers. -/
theorem addBlockMem_tiled (m : σ) {base : Addr} {sz : Usize} (hb : base % 16 = 0)
    (h16 : sz.toNat % 16 = 0) (h96 : 96 ≤ sz.toNat) (hlt : base + sz.toNat < 2^63) :
    Tiled (addBlockMem m base sz) base sz.toNat [base + 16] ∧
    (size (addBlockMem m base sz) (base + 16)).toNat = sz.toNat - 48 ∧
    used (addBlockMem m base sz) (base + 16) = false := by
  have he : base + (sz - BLOCK_HEADER).toNat = endFence base sz.toNat := by
    rw [toNat_sub_header (by omega)]; unfold endFence; dsimp only [Addr] at *; omega
  have hef : endFence base sz.toNat + 16 = base + sz.toNat := by
    unfold endFence; dsimp only [Addr] at *; omega
  generalize hM : addBlockMem m base sz = M
  unfold addBlockMem at hM
  simp only [he, mem_eq] at hM
  generalize hE : endFence base sz.toNat = e at hef hM
  have z4 : (0 : Word).toNat % 4 = 0 := rfl
  have hnull : null < 2^64 := by decide
  obtain ⟨pb, sb, ub, pf, nf, uf, pe, se, ue⟩ : prev M base = null ∧ size M base = 0 ∧
      used M base = true ∧ prev M (base + 16) = base ∧ next M (base + 16) = e ∧
      used M (base + 16) = false ∧ prev M e = base + 16 ∧ size M e = 0 ∧ used M e = true := by
    subst hM
    simp (disch := first | assumption | (dsimp only [Addr] at *; omega)) only [
      prev_setPrev_self, prev_setPrev_ne, prev_setNext, prev_setSize, prev_setUsed,
      prev_setUnused, size_setPrev, size_setNext_ne, size_setSize_self, size_setSize_ne,
      size_setUsed, size_setUnused, used_setPrev, used_setNext_self, used_setNext_ne,
      used_setUsed_self, used_setUsed_ne, used_setUnused_self, used_setUnused_ne,
      used_setSize_ne, next_setPrev, next_setNext_self, and_self]
  have nb : next M base = base + 16 := by rw [next_eq, sb]; rfl
  have sf : (size M (base + 16)).toNat = sz.toNat - 48 := by
    rw [next_eq] at nf; dsimp only [Addr] at *; omega
  refine ⟨⟨?_, ⟨hb, hlt⟩, ⟨pb, ub, by rw [sb]; rfl⟩, ?_, ?_⟩, sf, uf⟩
  · rw [hE]; exact ⟨nb, pf, nf, pe, trivial⟩
  · rw [hE]; exact ⟨ue, se⟩
  · intro x hx
    rw [List.mem_singleton.1 hx, sf]; omega

/-- **`add_block` lays out an arena**, over whatever its memory held, and with any fuel: it
returns the real block's header, `base + 16`, and changes only the memory, and no word of it
outside the arena; the arena is then tiled, with that one real block, unused, `sz - 48` bytes
long. For a base and a size that are multiples of 16, the arena ending below `2^63`, and at
least 96 bytes: three headers and the 48 bytes `Tiled` asks of a real block. The Rust's contract
allows 48, which leaves a real block of 0 bytes; `grow`, its only caller outside the tests,
passes whole pages. -/
theorem addBlock_spec (s : State σ) (fuel : Nat) {base : Addr} {sz : Usize}
    (hb : base % 16 = 0) (h16 : sz.toNat % 16 = 0) (h96 : 96 ≤ sz.toNat)
    (hlt : base + sz.toNat < 2^63) :
    ∃ m', addBlock fuel base sz s = some (base + 16, { s with m := m' }) ∧
      Tiled m' base sz.toNat [base + 16] ∧
      (size m' (base + 16)).toNat = sz.toNat - 48 ∧ used m' (base + 16) = false ∧
      ∀ a, a < base ∨ base + sz.toNat ≤ a → rd m' a = rd s.m a := by
  obtain ⟨ht, hs, hu⟩ := addBlockMem_tiled s.m hb h16 h96 hlt
  refine ⟨addBlockMem s.m base sz, ?_, ht, hs, hu, fun a ha => addBlockMem_frame s.m (by omega) ha⟩
  obtain ⟨-, pf, nf, -, -⟩ := ht.chain
  rw [addBlock_eq, mem_eq]
  exact coalesceBlock_of_used _ fuel
    (show used (addBlockMem s.m base sz) (next (addBlockMem s.m base sz) (base + 16)) = true by
      rw [nf]; exact ht.back.1)
    (show used (addBlockMem s.m base sz) (prev (addBlockMem s.m base sz) (base + 16)) = true by
      rw [pf]; exact ht.front.2.1)

end AddBlock

/-! ## Each condition is needed

Each theorem below drops one condition of `splitBlock_tiled`, `shiftBlock_tiled`,
`unlink_tiled`, `linkAfter_tiled`, `setUsed_tiled`, `setUnused_tiled` or `addBlock_spec`, keeps
the others, and shows that no list at all tiles the arena afterwards (`exists_tiled_iff`: the
walk decides it), on a concrete memory, by `decide +kernel`. The arena is `cexArena`, 256 bytes
at `65536`, `cexFront` or `cexStale`; `addBlock_spec`'s two lay out 80 and 104 bytes of the empty
memory. That the arena must be tiled to begin with is needed trivially (a break the operation
does not touch stays); one witness, `splitBlock_tiled_needs_tiled`, shows it. -/

/-- The counterexamples' arena: 256 bytes at `65536`, the front fence at `65536`, real blocks
at `65552` (64 bytes) and `65632` (128 bytes), unused, and the back fence at `65776`. Used by
the `_needs_` theorems of `splitBlock_tiled`, `shiftBlock_tiled`, `linkAfter_tiled` (but
`_needs_link`), `setUsed_tiled` and `setUnused_tiled`. -/
private def cexArena : Mem :=
  let m : Mem := WordMem.empty
  let m := wr m 65536 (ofAddr null)
  let m := wr m 65544 1
  let m := wr m 65552 (ofAddr 65536)
  let m := wr m 65560 64
  let m := wr m 65632 (ofAddr 65552)
  let m := wr m 65640 128
  let m := wr m 65776 (ofAddr 65632)
  wr m 65784 1

/-- **`splitBlock_tiled` needs room for the new block**: cutting 80 bytes from the 128-byte
block leaves the new block 32 bytes. -/
theorem splitBlock_tiled_needs_room :
    Tiled cexArena 65536 256 ([65552] ++ 65632 :: []) ∧ (80 : Usize).toNat % 16 = 0 ∧
      48 ≤ (80 : Usize).toNat ∧ ¬ (80 : Usize).toNat + 56 ≤ (size cexArena 65632).toNat ∧
      ¬ ∃ xs, Tiled (setUnused (linkAfter cexArena (65632 + (80 + BLOCK_HEADER).toNat) 65632)
        (65632 + (80 + BLOCK_HEADER).toNat)) 65536 256 xs := by
  decide +kernel

/-- **`splitBlock_tiled` needs `n` at least 48**: a 32-byte cut leaves the block 32 bytes. -/
theorem splitBlock_tiled_needs_min :
    Tiled cexArena 65536 256 ([65552] ++ 65632 :: []) ∧ (32 : Usize).toNat % 16 = 0 ∧
      ¬ 48 ≤ (32 : Usize).toNat ∧ (32 : Usize).toNat + 56 ≤ (size cexArena 65632).toNat ∧
      ¬ ∃ xs, Tiled (setUnused (linkAfter cexArena (65632 + (32 + BLOCK_HEADER).toNat) 65632)
        (65632 + (32 + BLOCK_HEADER).toNat)) 65536 256 xs := by
  decide +kernel

/-- **`splitBlock_tiled` needs `n` a multiple of 16**: a 56-byte cut leaves the block a size
that is not one. -/
theorem splitBlock_tiled_needs_multiple :
    Tiled cexArena 65536 256 ([65552] ++ 65632 :: []) ∧ ¬ (56 : Usize).toNat % 16 = 0 ∧
      48 ≤ (56 : Usize).toNat ∧ (56 : Usize).toNat + 56 ≤ (size cexArena 65632).toNat ∧
      ¬ ∃ xs, Tiled (setUnused (linkAfter cexArena (65632 + (56 + BLOCK_HEADER).toNat) 65632)
        (65632 + (56 + BLOCK_HEADER).toNat)) 65536 256 xs := by
  decide +kernel

/-- **`splitBlock_tiled` needs a tiled arena**: with the back fence's flag cleared, a split
that meets the other conditions does not tile it again. -/
theorem splitBlock_tiled_needs_tiled :
    ¬ (∃ xs, Tiled (wr cexArena 65784 0) 65536 256 xs) ∧ (48 : Usize).toNat % 16 = 0 ∧
      48 ≤ (48 : Usize).toNat ∧ (48 : Usize).toNat + 56 ≤ (size (wr cexArena 65784 0) 65632).toNat ∧
      ¬ ∃ xs, Tiled
        (setUnused (linkAfter (wr cexArena 65784 0) (65632 + (48 + BLOCK_HEADER).toNat) 65632)
          (65632 + (48 + BLOCK_HEADER).toNat)) 65536 256 xs := by
  decide +kernel

/-- **`shiftBlock_tiled` needs room in the moved block**: moving the 128-byte block up by 96
bytes leaves it 32. -/
theorem shiftBlock_tiled_needs_room :
    Tiled cexArena 65536 256 ([65552] ++ 65632 :: []) ∧ (96 : Usize).toNat % 16 = 0 ∧
      ¬ (96 : Usize).toNat + 48 ≤ (size cexArena 65632).toNat ∧
      ¬ ∃ xs, Tiled
        (setUnused
          (linkAfter (unlink cexArena 65632) (65632 + (96 : Usize).toNat) (prev cexArena 65632))
          (65632 + (96 : Usize).toNat)) 65536 256 xs := by
  decide +kernel

/-- **`shiftBlock_tiled` needs `offs` a multiple of 16**: a shift by 8 gives the block before
a size that is not one. -/
theorem shiftBlock_tiled_needs_multiple :
    Tiled cexArena 65536 256 ([65552] ++ 65632 :: []) ∧ ¬ (8 : Usize).toNat % 16 = 0 ∧
      (8 : Usize).toNat + 48 ≤ (size cexArena 65632).toNat ∧
      ¬ ∃ xs, Tiled
        (setUnused
          (linkAfter (unlink cexArena 65632) (65632 + (8 : Usize).toNat) (prev cexArena 65632))
          (65632 + (8 : Usize).toNat)) 65536 256 xs := by
  decide +kernel

/-- `cexStale`'s history: a real block at `65552` (48 bytes) followed by two of 64 bytes, at
`65616` and `65696`. -/
private def cexBeforeMerges : Mem :=
  let m : Mem := WordMem.empty
  let m := wr m 65536 (ofAddr null)
  let m := wr m 65544 1
  let m := wr m 65552 (ofAddr 65536)
  let m := wr m 65560 48
  let m := wr m 65616 (ofAddr 65552)
  let m := wr m 65624 64
  let m := wr m 65696 (ofAddr 65616)
  let m := wr m 65704 64
  let m := wr m 65776 (ofAddr 65696)
  wr m 65784 1

/-- `unlink_tiled_needs_member`'s arena: `cexBeforeMerges` after `BlockHeader::unlink` merged
`65616`, then `65696`, into the block at `65552` (208 bytes); their stale headers remain in its
payload, as `unlink` leaves them. -/
private def cexStale : Mem := unlink (unlink cexBeforeMerges 65616) 65696

/-- **`unlink_tiled` needs a block of the list**: unlinking the stale header at `65616` a
second time (a merge repeated) shrinks the block at `65552` to end at the other stale header,
whose successor, the back fence, does not point back to it. (A stale header whose neighbours
still match, as right after its merge, or a zeroed payload word away from a header, can be
unlinked without breaking the tiling, so neither would show the condition needed.) -/
theorem unlink_tiled_needs_member :
    Tiled cexBeforeMerges 65536 256 [65552, 65616, 65696] ∧
      Tiled cexStale 65536 256 [65552] ∧ 65616 ∉ [65552] ∧
      ¬ ∃ xs, Tiled (unlink cexStale 65616) 65536 256 xs := by
  decide +kernel

/-- **`linkAfter_tiled` needs `nw` at a multiple of 16**: linking a header at `65704` after the
block at `65632` leaves that block 56 bytes. -/
theorem linkAfter_tiled_needs_multiple :
    Tiled cexArena 65536 256 ([65552, 65632] ++ []) ∧
      65536 :: [65552, 65632] = [65536, 65552] ++ [65632] ∧ ¬ (65704 : Addr) % 16 = 0 ∧
      65632 + 16 ≤ (65704 : Addr) ∧ (65632 = 65536 ∨ 65632 + 64 ≤ (65704 : Addr)) ∧
      65704 + 64 ≤ next cexArena 65632 ∧
      ¬ ∃ xs, Tiled (linkAfter cexArena 65704 65632) 65536 256 xs := by
  decide +kernel

/-- **`linkAfter_tiled` needs room after `nw`**: a header at `65728` leaves 32 bytes before the
back fence. -/
theorem linkAfter_tiled_needs_room :
    Tiled cexArena 65536 256 ([65552, 65632] ++ []) ∧
      65536 :: [65552, 65632] = [65536, 65552] ++ [65632] ∧ (65728 : Addr) % 16 = 0 ∧
      65632 + 16 ≤ (65728 : Addr) ∧ (65632 = 65536 ∨ 65632 + 64 ≤ (65728 : Addr)) ∧
      ¬ 65728 + 64 ≤ next cexArena 65632 ∧
      ¬ ∃ xs, Tiled (linkAfter cexArena 65728 65632) 65536 256 xs := by
  decide +kernel

/-- **`linkAfter_tiled` needs room before `nw` after a real block**: a header at `65664` leaves
the block at `65632` no payload. -/
theorem linkAfter_tiled_needs_real :
    Tiled cexArena 65536 256 ([65552, 65632] ++ []) ∧
      65536 :: [65552, 65632] = [65536, 65552] ++ [65632] ∧ (65664 : Addr) % 16 = 0 ∧
      65632 + 16 ≤ (65664 : Addr) ∧ ¬ (65632 = 65536 ∨ 65632 + 64 ≤ (65664 : Addr)) ∧
      65664 + 64 ≤ next cexArena 65632 ∧
      ¬ ∃ xs, Tiled (linkAfter cexArena 65664 65632) 65536 256 xs := by
  decide +kernel

/-- `linkAfter_tiled_needs_link`'s arena: 256 bytes at `65536`, a front fence of 64 bytes, one
real block at `65616` (144 bytes), the back fence at `65776`. -/
private def cexFront : Mem :=
  let m : Mem := WordMem.empty
  let m := wr m 65536 (ofAddr null)
  let m := wr m 65544 65
  let m := wr m 65616 (ofAddr 65536)
  let m := wr m 65624 144
  let m := wr m 65776 (ofAddr 65616)
  wr m 65784 1

/-- **`linkAfter_tiled` needs `nw` after `link`'s header**: linking the front fence after
itself, which meets the other conditions, writes its `prev`. -/
theorem linkAfter_tiled_needs_link :
    Tiled cexFront 65536 256 ([] ++ [65616]) ∧ 65536 :: [] = [] ++ [65536] ∧
      (65536 : Addr) % 16 = 0 ∧ ¬ 65536 + 16 ≤ (65536 : Addr) ∧
      (65536 = 65536 ∨ 65536 + 64 ≤ (65536 : Addr)) ∧ 65536 + 64 ≤ next cexFront 65536 ∧
      ¬ ∃ xs, Tiled (linkAfter cexFront 65536 65536) 65536 256 xs := by
  decide +kernel

/-- **`setUsed_tiled` needs a block of the list**: `set_used` at `65544`, the front fence's
second word, sets the lowest bit of the next header's `prev`. -/
theorem setUsed_tiled_needs_member :
    Tiled cexArena 65536 256 [65552, 65632] ∧ 65544 ∉ [65552, 65632] ∧
      ¬ ∃ xs, Tiled (setUsed cexArena 65544) 65536 256 xs := by
  decide +kernel

/-- **`setUnused_tiled` needs a block of the list**: `set_unused` on the back fence clears its
flag. -/
theorem setUnused_tiled_needs_member :
    Tiled cexArena 65536 256 [65552, 65632] ∧ 65776 ∉ [65552, 65632] ∧
      ¬ ∃ xs, Tiled (setUnused cexArena 65776) 65536 256 xs := by
  decide +kernel

/-- **`addBlock_spec` needs 96 bytes.** With 80, a multiple of 16 that the Rust's contract
allows, the real block has 32 bytes, below the 48 of every normalized size, which `Tiled` asks
of a real block, and no list tiles the arena. -/
theorem addBlock_spec_needs_min :
    (65536 : Addr) % 16 = 0 ∧ (80 : Usize).toNat % 16 = 0 ∧ ¬ 96 ≤ (80 : Usize).toNat ∧
    65536 + (80 : Usize).toNat < 2^63 ∧
    ∃ s', addBlock 0 65536 80 (State.empty : State Mem) = some (65552, s') ∧
      (size s'.m 65552).toNat = 32 ∧ ¬ ∃ xs, Tiled s'.m 65536 80 xs :=
  ⟨by decide, by decide, by decide, by decide, _, rfl, by decide +kernel, by decide +kernel⟩

/-- **`addBlock_spec` needs a multiple of 16.** With 104 bytes, the back fence, and the real
block's size, are 8 bytes off, and no list tiles the arena. -/
theorem addBlock_spec_needs_multiple :
    (65536 : Addr) % 16 = 0 ∧ ¬ (104 : Usize).toNat % 16 = 0 ∧ 96 ≤ (104 : Usize).toNat ∧
    65536 + (104 : Usize).toNat < 2^63 ∧
    ∃ s', addBlock 0 65536 104 (State.empty : State Mem) = some (65552, s') ∧
      (size s'.m 65552).toNat = 56 ∧ ¬ ∃ xs, Tiled s'.m 65536 104 xs :=
  ⟨by decide, by decide, by decide, by decide, _, rfl, by decide +kernel, by decide +kernel⟩

end Oris.Mem
