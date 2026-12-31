-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Block

/-!
# Reading after writes

Step 3a of the memory layer (`Lean/docs/memory-layer.md`, §11). The lemmas every proof about the
model of `Mem/Block.lean` and `Mem/Tree.lean` starts from: what a word, a link's `prev` and a
link's `next` read after a write. They assume only the memory's laws (`LawfulWordMem`), so they
hold for every representation.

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

**How the proofs use them.** `simp (disch := (dsimp only [Addr, linkNextAddr] at *; omega))
only [...]`: `omega` does not see through the abbreviation `Addr := Nat`, so the discharger
unfolds it, a link's `next` address and any other definition the side condition names (such as
`Mem/Ring.lean`'s `LinkApart`) before calling `omega`.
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

end Oris.Mem
