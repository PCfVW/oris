-- SPDX-License-Identifier: MIT OR Apache-2.0
import Std.Data.HashMap
import Oris.Mem.Block

/-!
# The memory layer's model: a hash-map memory

Step 2b of the memory layer (`Lean/docs/memory-layer.md`, §10). The model is generic over its
memory (`WordMem`, `Mem/Block.lean`). The function memory `Mem` is what proofs and the
kernel-checked runs use; compiled, each read walks back through every write before it, so a run
of thousands of operations stalls. `HashMem` holds the written words in a `Std.HashMap`, an
absent address reading 0, and is what the corpus replay (`Tools/MemReplay.lean`) runs the model
on. Its laws are proven (`LawfulWordMem`), so the replay runs the model's own definitions on a
memory that behaves as the function memory does.

- A write inserts; a zeroing erases every byte address of its region, so that each of them
  reads 0 again. Its cost grows with the region: fine for the corpus's arenas (at most about
  1 MiB), but a trace mapping a 1 GiB arena (`docs/traces.md`'s C4 allows it) would be slow.
-/

namespace Oris.Mem

open Oris.RB.Heap (Addr)

/-- A memory as a hash map: the words written, an absent address reading 0. -/
structure HashMem where
  /-- The words written, by address. -/
  map : Std.HashMap Nat Word

/-- Erases the `n` byte addresses from `base`. -/
def eraseRegion (mp : Std.HashMap Nat Word) (base n : Nat) : Std.HashMap Nat Word :=
  (List.range n).foldl (fun mp i => mp.erase (base + i)) mp

instance : WordMem HashMem where
  empty := ⟨∅⟩
  rd m a := m.map.getD a 0
  wr m a w := ⟨m.map.insert a w⟩
  zero m base n := ⟨eraseRegion m.map base n⟩

/-- Erasing the addresses `base + i`, `i ∈ l`, leaves 0 at each of them and every other word. -/
theorem getD_foldl_erase (base a : Nat) (l : List Nat) (mp : Std.HashMap Nat Word) :
    (l.foldl (fun mp i => mp.erase (base + i)) mp).getD a 0 =
      if ∃ i ∈ l, a = base + i then 0 else mp.getD a 0 := by
  induction l generalizing mp with
  | nil => simp
  | cons j l ih =>
    rw [List.foldl_cons, ih, Std.HashMap.getD_erase]
    by_cases h : a = base + j
    · subst h; simp
    · have hj : (base + j == a) = false := by
        simp only [beq_eq_false_iff_ne]; exact fun e => h e.symm
      simp only [hj, List.mem_cons, exists_eq_or_imp, h, false_or]
      simp

instance : LawfulWordMem HashMem where
  rd_empty _ := Std.HashMap.getD_empty
  rd_wr_self m a w := by
    show (m.map.insert a w).getD a 0 = w
    simp
  rd_wr_ne m a b w h := by
    show (m.map.insert a w).getD b 0 = m.map.getD b 0
    have : (a == b) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => h e.symm
    simp [Std.HashMap.getD_insert, this]
  rd_zero m base n a := by
    show (eraseRegion m.map base n).getD a 0 = _
    rw [eraseRegion, getD_foldl_erase]
    have hiff : (∃ i ∈ List.range n, a = base + i) ↔ (base ≤ a ∧ a < base + n) := by
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (List.mem_range.mp hi) _⟩
      · rintro ⟨h1, h2⟩
        exact ⟨a - base, List.mem_range.mpr (Nat.sub_lt_left_of_lt_add h1 h2),
          (Nat.add_sub_cancel' h1).symm⟩
    simp only [hiff]
    rfl

end Oris.Mem
