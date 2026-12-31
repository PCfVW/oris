-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Rd

/-!
# The tiling of an arena

Step 3b-i of the memory layer (`Lean/docs/memory-layer.md`, §4 theorem 2 and §12). An arena,
`base` to `base + len`, is tiled by block headers: `add_block` (`Rust/src/tree.rs`) lays out a
front fence at `base`, a back fence 16 bytes before the end, and real blocks between them, and
every block primitive keeps the headers linked, each block running from its header to the next
one (`BlockHeader::next`), whose `prev` points back. This file states that layout as a relation
on the memory and the list of the arena's real blocks; the primitives keep it (theorem 2) in the
files that follow.

- **The relation.** `HdrLinked m l`: along `l`, each header's `next` is the one after it, whose
  `prev` points back. `Tiled m base len xs`: the headers `base :: xs ++ [endFence base len]`
  linked; the arena's base a multiple of 16 and its end below `2^63` (`docs/memory-layer.md`
  §2, decision 6); the front fence used, with a null `prev` and a size that is a multiple of 16
  (`shift_block` grows it); the back fence used, with size 0; every real block at least 48
  bytes (a normalized size) and a multiple of 16.
- **What a tiling gives**: every header a multiple of 16 (`Tiled.aligned`), the headers in
  increasing order, at least 16 bytes apart (`Tiled.sorted`), inside the arena
  (`Tiled.bounds`); a memory that agrees on the arena's bytes tiles it the same way
  (`Tiled.frame`).
- **The list is determined by the memory.** `walk` follows `next` from the front fence to the
  back one (a proof device, not a transcription); a tiling's list is that walk
  (`Tiled.walk_eq`), so it is unique (`Tiled.unique`) and "some list tiles the arena" is
  decidable, which the `_needs_` theorems use to show that none does.
-/

namespace Oris.Mem

open Oris.RB.Heap (Addr null)

variable {σ : Type} [WordMem σ]

/-! ## The relation -/

/-- **An arena's back fence**: the header 16 bytes before its end. -/
def endFence (base len : Addr) : Addr := base + len - 16

/-- **Headers along a list of addresses**: each one's `next` (`BlockHeader::next`) is the one
after it, whose `prev` points back. -/
def HdrLinked (m : σ) : List Addr → Prop
  | x :: y :: rest => next m x = y ∧ prev m y = x ∧ HdrLinked m (y :: rest)
  | _ => True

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

instance (m : σ) (base len : Addr) (xs : List Addr) : Decidable (Tiled m base len xs) :=
  decidable_of_iff (HdrLinked m (base :: xs ++ [endFence base len]) ∧
      (base % 16 = 0 ∧ base + len < 2^63) ∧
      (prev m base = null ∧ used m base = true ∧ (size m base).toNat % 16 = 0) ∧
      (used m (endFence base len) = true ∧ size m (endFence base len) = 0) ∧
      ∀ x ∈ xs, 48 ≤ (size m x).toNat ∧ (size m x).toNat % 16 = 0)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-! ## Linked headers -/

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

end Tiled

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

end Oris.Mem
