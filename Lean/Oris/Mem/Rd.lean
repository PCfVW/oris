-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Block

/-!
# Reading after writes

Steps 3a and 3b-i of the memory layer (`Lean/docs/memory-layer.md`, §11 and §12). The lemmas
every proof about the model of `Mem/Block.lean` and `Mem/Tree.lean` starts from: what a word, a
link's `prev` and `next`, and a block header's fields read after a write. They assume only the
memory's laws (`LawfulWordMem`), so they hold for every representation.

- `rd_wr`: a read after a write, as an `if` on the two addresses. With the addresses `Nat`s, the
  `if` is decided by `omega` from how far apart the words are.
- `toAddr_ofAddr`: a pointer stored in a word reads back as itself, below `2^64`.
- `rd_wr_of_ne`: a word after a write elsewhere, unchanged.
- `linkPrev_wr_self`, `linkPrev_wr_ne`, `linkNext_wr_self`, `linkNext_wr_ne`: a link's two
  words after a write, as `simp` lemmas whose side condition (the write lands elsewhere) `omega`
  discharges.
- `linkBefore_reads`: the four words `ListLink::link_before` writes read back as the Rust sets
  them, for links whose words do not overlap. It is the measurement §11 asked for, first, of
  what a read after several writes costs.
- Block headers (§12, step 3b-i): `prev`, `size`, `used` and `next` after each of `setPrev`,
  `setSize`, `setNext`, `setUsed` and `setUnused`, at the header written and elsewhere. A
  size reads back through `Arith.lean`'s `hdr_fields`, for a multiple of 4; the flag writes keep
  every size.
- `linkAfter_reads`: what `BlockHeader::link_after`'s four writes leave in the three headers
  it touches, the measurement §12 asked for, first, of reads after `set_next`'s
  read-modify-write.
- `unlink_frame`, `linkAfter_frame`: every word but the ones `BlockHeader::unlink` and
  `link_after` write reads as before; `hdr_of_rd` turns that into a header's fields.

**How the proofs use them.** `simp (disch := (dsimp only [Addr, linkNextAddr] at *; omega))
only [...]`: `omega` does not see through the abbreviation `Addr := Nat` (it ignores a goal `a ≠
b` between `Addr`s even where it reads the hypotheses), so the discharger unfolds it everywhere,
with a link's `next` address and any other definition the side condition names (such as
`Mem/Ring.lean`'s `LinkApart`), before calling `omega`.
-/

namespace Oris.Mem

open Oris.RB.Heap (Addr null)

variable {σ : Type} [WordMem σ] [LawfulWordMem σ]

/-- **A read after a write**: the word written, at its address; the word before, elsewhere. -/
theorem rd_wr (m : σ) (a b : Addr) (w : Word) :
    rd (wr m a w) b = if b = a then w else rd m b := by
  by_cases h : b = a
  · subst h; simp only [ite_true]; exact LawfulWordMem.rd_wr_self m b w
  · simp only [h, ite_false]; exact LawfulWordMem.rd_wr_ne m a b w h

/-- A word after a write elsewhere: unchanged. -/
theorem rd_wr_of_ne {m : σ} {a b : Addr} {w : Word} (h : b ≠ a) : rd (wr m a w) b = rd m b :=
  LawfulWordMem.rd_wr_ne m a b w h

/-- **A stored pointer reads back as itself**, for an address below `2^64`. -/
theorem toAddr_ofAddr {a : Addr} (h : a < 2^64) : toAddr (ofAddr a) = a := by
  simp only [toAddr, ofAddr, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- A link's `prev` after a write to it: the pointer written. -/
@[simp] theorem linkPrev_wr_self (m : σ) (l : Addr) (w : Word) :
    linkPrev (wr m l w) l = toAddr w := by
  unfold linkPrev; rw [LawfulWordMem.rd_wr_self]

/-- A link's `prev` after a write elsewhere: unchanged. -/
theorem linkPrev_wr_ne {m : σ} {a l : Addr} {w : Word} (h : l ≠ a) :
    linkPrev (wr m a w) l = linkPrev m l := by
  unfold linkPrev; rw [LawfulWordMem.rd_wr_ne m a l w h]

/-- A link's `next` after a write to it: the pointer written. -/
@[simp] theorem linkNext_wr_self (m : σ) (l : Addr) (w : Word) :
    linkNext (wr m (linkNextAddr l) w) l = toAddr w := by
  unfold linkNext; rw [LawfulWordMem.rd_wr_self]

/-- A link's `next` after a write elsewhere: unchanged. -/
theorem linkNext_wr_ne {m : σ} {a l : Addr} {w : Word} (h : linkNextAddr l ≠ a) :
    linkNext (wr m a w) l = linkNext m l := by
  unfold linkNext; rw [LawfulWordMem.rd_wr_ne m a _ w h]

/-- **`ListLink::link_before`'s four writes read back.** For a link `this` whose words overlap
neither `before`'s nor its `prev`'s (`pv`), which is `before` itself or a link apart from it,
all three below `2^64`: `this`'s `prev` is `pv` and its `next` is `before`, `before`'s `prev`
is `this`, and `pv`'s `next` is `this`. -/
theorem linkBefore_reads (m : σ) (this before : Addr)
    (hb : this + 16 ≤ before ∨ before + 16 ≤ this)
    (hp : this + 16 ≤ linkPrev m before ∨ linkPrev m before + 16 ≤ this)
    (hpb : linkPrev m before = before ∨ linkPrev m before + 16 ≤ before ∨
      before + 16 ≤ linkPrev m before)
    (hlt : this < 2^64) (hblt : before < 2^64) (hplt : linkPrev m before < 2^64) :
    linkPrev (linkBefore m this before) this = linkPrev m before ∧
    linkNext (linkBefore m this before) this = before ∧
    linkPrev (linkBefore m this before) before = this ∧
    linkNext (linkBefore m this before) (linkPrev m before) = this := by
  unfold linkBefore
  generalize linkPrev m before = pv at *
  simp (disch := (dsimp only [Addr, linkNextAddr] at *; omega)) only [linkPrev_wr_ne,
    linkNext_wr_ne, linkPrev_wr_self, linkNext_wr_self, toAddr_ofAddr, and_self]

/-! ## Block headers

A header at `b` is `prev` at `b` and `size_and_flags` at `b + 8` (`Mem/Block.lean`). The lemmas
below state what each reader returns after each writer: the writer's own field, read back (for
`setSize`, through `Arith.lean`'s `hdr_fields`, for a size that is a multiple of 4), and every
other field unchanged. Their side conditions are inequalities between addresses, which `omega`
discharges for headers that are multiples of 16 apart. -/

open Oris.Arith (hdr_fields)

/-- `BlockHeader::mem`: the payload starts 16 bytes after the header. -/
theorem mem_eq (b : Addr) : mem b = b + 16 := rfl

/-- `BlockHeader::next`: the payload's end. -/
theorem next_eq {σ : Type} [WordMem σ] (m : σ) (b : Addr) :
    next m b = b + 16 + (size m b).toNat := rfl

/-- A header's `prev` after a write elsewhere: unchanged. -/
theorem prev_wr_ne {m : σ} {a b : Addr} {w : Word} (h : b ≠ a) : prev (wr m a w) b = prev m b := by
  unfold prev; rw [rd_wr_of_ne h]

/-- A header's `size` after a write elsewhere: unchanged. -/
theorem size_wr_ne {m : σ} {a b : Addr} {w : Word} (h : b + 8 ≠ a) :
    size (wr m a w) b = size m b := by
  unfold size sfAddr; rw [rd_wr_of_ne h]

/-- A header's `used` after a write elsewhere: unchanged. -/
theorem used_wr_ne {m : σ} {a b : Addr} {w : Word} (h : b + 8 ≠ a) :
    used (wr m a w) b = used m b := by
  unfold used sfAddr; rw [rd_wr_of_ne h]

/-- **A header's fields depend on its two words**: its `prev` on the first, its size, flag
and `next` on the second. -/
theorem hdr_of_rd {σ : Type} [WordMem σ] {m m' : σ} {c : Addr} :
    (rd m' c = rd m c → prev m' c = prev m c) ∧
    (rd m' (c + 8) = rd m (c + 8) →
      size m' c = size m c ∧ used m' c = used m c ∧ next m' c = next m c) := by
  refine ⟨fun h => by unfold prev; rw [h], fun h => ?_⟩
  unfold next size used sfAddr; rw [h]; exact ⟨rfl, rfl, rfl⟩

/-! ### `set_prev` -/

/-- `set_prev`'s pointer reads back, below `2^64`. -/
@[simp] theorem prev_setPrev_self (m : σ) (b : Addr) {p : Addr} (hp : p < 2^64) :
    prev (setPrev m b p) b = p := by
  unfold prev setPrev; rw [LawfulWordMem.rd_wr_self, toAddr_ofAddr hp]

/-- `set_prev` leaves every other header's `prev`. -/
theorem prev_setPrev_ne {m : σ} {b c p : Addr} (h : c ≠ b) :
    prev (setPrev m b p) c = prev m c := prev_wr_ne h

/-- `set_prev` leaves every size but one whose word it overwrites. -/
theorem size_setPrev {m : σ} {b c p : Addr} (h : c + 8 ≠ b) :
    size (setPrev m b p) c = size m c := size_wr_ne h

/-- `set_prev` leaves every flag but one whose word it overwrites. -/
theorem used_setPrev {m : σ} {b c p : Addr} (h : c + 8 ≠ b) :
    used (setPrev m b p) c = used m c := used_wr_ne h

/-- `set_prev` leaves every `next` but one whose size word it overwrites. -/
theorem next_setPrev {m : σ} {b c p : Addr} (h : c + 8 ≠ b) :
    next (setPrev m b p) c = next m c := by
  unfold next; rw [size_setPrev h]

/-! ### `set_size` and `set_next` -/

/-- `set_size` leaves every `prev` but one whose word it overwrites. -/
theorem prev_setSize {m : σ} {b c : Addr} {s : Word} (h : c ≠ b + 8) :
    prev (setSize m b s) c = prev m c := prev_wr_ne h

/-- `set_size`'s size reads back, for a multiple of 4 (`hdr_fields`). -/
theorem size_setSize_self (m : σ) (b : Addr) {s : Word} (h : s.toNat % 4 = 0) :
    size (setSize m b s) b = s := by
  unfold size setSize; rw [LawfulWordMem.rd_wr_self]; exact (hdr_fields _ s h).1

/-- `set_size` leaves every other header's size. -/
theorem size_setSize_ne {m : σ} {b c : Addr} {s : Word} (h : c ≠ b) :
    size (setSize m b s) c = size m c := size_wr_ne (by dsimp only [Addr, sfAddr] at *; omega)

/-- `set_size` keeps the flag, for a size that is a multiple of 4 (`hdr_fields`). -/
theorem used_setSize_self (m : σ) (b : Addr) {s : Word} (h : s.toNat % 4 = 0) :
    used (setSize m b s) b = used m b := by
  unfold used setSize; rw [LawfulWordMem.rd_wr_self]; exact (hdr_fields _ s h).2.1

/-- `set_size` leaves every other header's flag. -/
theorem used_setSize_ne {m : σ} {b c : Addr} {s : Word} (h : c ≠ b) :
    used (setSize m b s) c = used m c := used_wr_ne (by dsimp only [Addr, sfAddr] at *; omega)

/-- `set_size` leaves every other header's `next`. -/
theorem next_setSize_ne {m : σ} {b c : Addr} {s : Word} (h : c ≠ b) :
    next (setSize m b s) c = next m c := by
  unfold next; rw [size_setSize_ne h]

/-- **`set_next`'s target reads back**: for a target at or after the payload, at a multiple of 4
from it and below `2^64`. -/
theorem next_setNext_self (m : σ) (b : Addr) {n : Addr} (h1 : b + 16 ≤ n)
    (h4 : (n - (b + 16)) % 4 = 0) (hlt : n < 2^64) : next (setNext m b n) b = n := by
  dsimp only [Addr] at *
  have ht : (BitVec.ofNat 64 (n - mem b)).toNat = n - (b + 16) := by
    rw [BitVec.toNat_ofNat, mem_eq]; exact Nat.mod_eq_of_lt (by omega)
  unfold setNext
  rw [next_eq, size_setSize_self m b (by rw [ht]; exact h4), ht]; omega

/-- `set_next`'s size, as a number: the distance from the payload to the target, under
`next_setNext_self`'s conditions. -/
theorem toNat_size_setNext_self (m : σ) (b : Addr) {n : Addr} (h1 : b + 16 ≤ n)
    (h4 : (n - (b + 16)) % 4 = 0) (hlt : n < 2^64) :
    (size (setNext m b n) b).toNat = n - (b + 16) := by
  have := next_setNext_self m b h1 h4 hlt
  rw [next_eq] at this; dsimp only [Addr] at *; omega

/-- `set_next` keeps the flag, under `next_setNext_self`'s conditions. -/
theorem used_setNext_self (m : σ) (b : Addr) {n : Addr} (h1 : b + 16 ≤ n)
    (h4 : (n - (b + 16)) % 4 = 0) (hlt : n < 2^64) : used (setNext m b n) b = used m b := by
  dsimp only [Addr] at *
  have ht : (BitVec.ofNat 64 (n - mem b)).toNat = n - (b + 16) := by
    rw [BitVec.toNat_ofNat, mem_eq]; exact Nat.mod_eq_of_lt (by omega)
  exact used_setSize_self m b (by rw [ht]; exact h4)

/-- `set_next` leaves every `prev` but one whose word it overwrites. -/
theorem prev_setNext {m : σ} {b c n : Addr} (h : c ≠ b + 8) :
    prev (setNext m b n) c = prev m c := prev_setSize h

/-- `set_next` leaves every other header's size. -/
theorem size_setNext_ne {m : σ} {b c n : Addr} (h : c ≠ b) :
    size (setNext m b n) c = size m c := size_setSize_ne h

/-- `set_next` leaves every other header's flag. -/
theorem used_setNext_ne {m : σ} {b c n : Addr} (h : c ≠ b) :
    used (setNext m b n) c = used m c := used_setSize_ne h

/-- `set_next` leaves every other header's `next`. -/
theorem next_setNext_ne {m : σ} {b c n : Addr} (h : c ≠ b) :
    next (setNext m b n) c = next m c := next_setSize_ne h

/-! ### `set_used` and `set_unused` -/

/-- `set_used` leaves every `prev` but one whose word it overwrites. -/
theorem prev_setUsed {m : σ} {b c : Addr} (h : c ≠ b + 8) :
    prev (setUsed m b) c = prev m c := prev_wr_ne h

/-- `set_used` keeps every size (`hdr_fields`). -/
@[simp] theorem size_setUsed (m : σ) (b c : Addr) : size (setUsed m b) c = size m c := by
  by_cases h : c = b
  · subst h; unfold size setUsed; rw [LawfulWordMem.rd_wr_self]; exact (hdr_fields _ 0 rfl).2.2.1
  · exact size_wr_ne (by dsimp only [Addr, sfAddr] at *; omega)

/-- `set_used` sets the flag. -/
@[simp] theorem used_setUsed_self (m : σ) (b : Addr) : used (setUsed m b) b = true := by
  unfold used setUsed; rw [LawfulWordMem.rd_wr_self]; exact (hdr_fields _ 0 rfl).2.2.2.1

/-- `set_used` leaves every other header's flag. -/
theorem used_setUsed_ne {m : σ} {b c : Addr} (h : c ≠ b) :
    used (setUsed m b) c = used m c := used_wr_ne (by dsimp only [Addr, sfAddr] at *; omega)

/-- `set_used` leaves every `next`. -/
@[simp] theorem next_setUsed (m : σ) (b c : Addr) : next (setUsed m b) c = next m c := by
  unfold next; rw [size_setUsed]

/-- `set_unused` leaves every `prev` but one whose word it overwrites. -/
theorem prev_setUnused {m : σ} {b c : Addr} (h : c ≠ b + 8) :
    prev (setUnused m b) c = prev m c := prev_wr_ne h

/-- `set_unused` keeps every size (`hdr_fields`). -/
@[simp] theorem size_setUnused (m : σ) (b c : Addr) : size (setUnused m b) c = size m c := by
  by_cases h : c = b
  · subst h; unfold size setUnused; rw [LawfulWordMem.rd_wr_self]
    exact (hdr_fields _ 0 rfl).2.2.2.2.1
  · exact size_wr_ne (by dsimp only [Addr, sfAddr] at *; omega)

/-- `set_unused` clears the flag. -/
@[simp] theorem used_setUnused_self (m : σ) (b : Addr) : used (setUnused m b) b = false := by
  unfold used setUnused; rw [LawfulWordMem.rd_wr_self]; exact (hdr_fields _ 0 rfl).2.2.2.2.2

/-- `set_unused` leaves every other header's flag. -/
theorem used_setUnused_ne {m : σ} {b c : Addr} (h : c ≠ b) :
    used (setUnused m b) c = used m c := used_wr_ne (by dsimp only [Addr, sfAddr] at *; omega)

/-- `set_unused` leaves every `next`. -/
@[simp] theorem next_setUnused (m : σ) (b c : Addr) : next (setUnused m b) c = next m c := by
  unfold next; rw [size_setUnused]


/-- **`BlockHeader::link_after`'s writes read back.** For headers `link < this < nx`, `nx`
being `link`'s `next` before the call, each block at least its header, at multiples of 4 apart,
below `2^64`: `this`'s `prev` is `link` and its `next` is `nx`, `nx`'s `prev` is `this`, and
`link`'s `next` is `this`; each keeps its flag, `link` and `nx` the rest of their header. It is
the measurement §12 asked for, first, of what reads after `set_next`'s read-modify-write
cost. -/
theorem linkAfter_reads (m : σ) (this link : Addr)
    (hl : link + 16 ≤ this) (hn : this + 16 ≤ next m link)
    (hl4 : (this - (link + 16)) % 4 = 0) (hn4 : (next m link - (this + 16)) % 4 = 0)
    (hlt : next m link < 2^64) :
    prev (linkAfter m this link) this = link ∧
    next (linkAfter m this link) this = next m link ∧
    prev (linkAfter m this link) (next m link) = this ∧
    next (linkAfter m this link) link = this ∧
    used (linkAfter m this link) this = used m this ∧
    used (linkAfter m this link) link = used m link ∧
    prev (linkAfter m this link) link = prev m link ∧
    used (linkAfter m this link) (next m link) = used m (next m link) ∧
    size (linkAfter m this link) (next m link) = size m (next m link) := by
  unfold linkAfter
  generalize hnx : next m link = nx at *
  have hnx1 : next (setPrev m this link) link = nx := by
    rw [next_setPrev (by dsimp only [Addr] at *; omega), hnx]
  have hthis : next (setNext (setPrev m this link) this nx) this = nx :=
    next_setNext_self _ _ hn hn4 hlt
  simp (disch := (dsimp only [Addr] at *; omega)) only [hnx1, hthis, prev_setPrev_self,
    prev_setPrev_ne, prev_setNext, next_setNext_self, next_setNext_ne, next_setPrev,
    used_setNext_self, used_setNext_ne, used_setPrev, size_setNext_ne, size_setPrev, and_self]


/-- **What `BlockHeader::unlink` leaves alone**: every word but `next`'s `prev` and `prev`'s
`size_and_flags`, the two it writes. -/
theorem unlink_frame (m : σ) (t : Addr) {a : Addr} (h1 : a ≠ next m t)
    (h2 : a ≠ prev m t + 8) : rd (unlink m t) a = rd m a := by
  unfold unlink setNext setSize setPrev sfAddr
  rw [rd_wr_of_ne h2, rd_wr_of_ne h1]

/-- **What `BlockHeader::link_after` leaves alone**: every word but the four it writes, `this`'s
two, `link`'s `size_and_flags` and the `prev` of `link`'s old `next`, under `linkAfter_reads`'s
conditions. -/
theorem linkAfter_frame (m : σ) (this link : Addr)
    (hl : link + 16 ≤ this) (hn : this + 16 ≤ next m link)
    (hn4 : (next m link - (this + 16)) % 4 = 0) (hlt : next m link < 2^64) {a : Addr}
    (h1 : a ≠ this) (h2 : a ≠ this + 8) (h3 : a ≠ next m link) (h4 : a ≠ link + 8) :
    rd (linkAfter m this link) a = rd m a := by
  unfold linkAfter
  generalize hnx : next m link = nx at *
  have hnx1 : next (setPrev m this link) link = nx := by
    rw [next_setPrev (by dsimp only [Addr] at *; omega), hnx]
  have hthis : next (setNext (setPrev m this link) this nx) this = nx :=
    next_setNext_self _ _ hn hn4 hlt
  have hpthis : prev (setPrev (setNext (setPrev m this link) this nx) nx this) this = link := by
    rw [prev_setPrev_ne (by dsimp only [Addr] at *; omega),
      prev_setNext (by dsimp only [Addr] at *; omega),
      prev_setPrev_self _ _ (by dsimp only [Addr] at *; omega)]
  simp only [hnx1, hthis, hpthis]
  unfold setNext setSize setPrev sfAddr
  rw [rd_wr_of_ne h4, rd_wr_of_ne h3, rd_wr_of_ne h2, rd_wr_of_ne h1]

end Oris.Mem
