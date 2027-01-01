-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Tiled
import Oris.Arith

/-!
# The layout over every arena

Step 3b-ii of the memory layer (`Lean/docs/memory-layer.md`, §3, §4 theorem 2 and §13).
`Mem/Tiled.lean` is about one arena; here are all of them at once, the layout part of the
invariant.

- **The relation.** `Arena`: an arena's base, its length and its real blocks' headers, a ghost
  list. `Layout m as`: each arena of `as` tiled by its blocks, placed on whole pages as
  `os::map` places it, and no two overlapping. `Counted s as`: `allocated_bytes` is the sum of
  their lengths.
- **What a layout gives**: an address, so a block, belongs to one arena only
  (`Layout.arena_unique`, `Layout.block_unique`), and the list's and the tree's sentinels are
  outside every arena (`Layout.sentinels_outside`).
- **Editing one arena** (`Layout.edit`): a change to the words of one arena that leaves it tiled
  by a new list keeps the layout, with that list in the old one's place.
-/

namespace Oris.Mem

open Oris.RB.Heap (Addr null exists_concat_of_ne_nil)
open Oris.Arith (Usize ArenaDisjoint totalSize)

variable {σ : Type} [WordMem σ]

/-! ## The relation -/

/-- **An arena**, as the layout's ghost list records it: where `os::map` placed it, its length in
bytes, and the headers of its real blocks in address order. The Rust keeps no such list
(`CONVENTIONS.md` § *Proof devices*). -/
structure Arena where
  /-- Its first byte, the front fence's header. -/
  base : Addr
  /-- Its length in bytes. -/
  len : Addr
  /-- Its real blocks' headers. -/
  blocks : List Addr
  deriving DecidableEq, Repr

/-- An arena's `(base, length)`, the form `Arith.lean`'s counter theorems take. -/
def Arena.span (a : Arena) : Nat × Nat := (a.base, a.len)

/-- **The layout of the whole memory**: every arena tiled by its blocks, placed as `os::map`
places it, and no two overlapping. -/
structure Layout (m : σ) (as : List Arena) : Prop where
  /-- Each arena is tiled by its real blocks (so it also ends below `2^63`). -/
  tiled : ∀ a ∈ as, Tiled m a.base a.len a.blocks
  /-- Each starts on a page, not the first one, and is a whole number of pages long. -/
  placed : ∀ a ∈ as, 65536 ≤ a.base ∧ a.base % 65536 = 0 ∧ a.len % 65536 = 0
  /-- No two arenas overlap. -/
  disjoint : (as.map Arena.span).Pairwise ArenaDisjoint

/-- **The byte counter is exact**: `allocated_bytes` is the sum of the arenas' lengths. -/
def Counted (s : State σ) (as : List Arena) : Prop :=
  s.allocated.toNat = totalSize (as.map Arena.span)

/-- `ArenaDisjoint` is decidable, which `Layout`'s decidability uses. -/
instance (x y : Nat × Nat) : Decidable (ArenaDisjoint x y) :=
  inferInstanceAs (Decidable (x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1))

/-- `Layout` is decidable, field by field, which the `_needs_` theorems use. -/
instance (m : σ) (as : List Arena) : Decidable (Layout m as) :=
  decidable_of_iff ((∀ a ∈ as, Tiled m a.base a.len a.blocks) ∧
      (∀ a ∈ as, 65536 ≤ a.base ∧ a.base % 65536 = 0 ∧ a.len % 65536 = 0) ∧
      (as.map Arena.span).Pairwise ArenaDisjoint)
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

/-- `Counted` is decidable, an equality of numbers. -/
instance (s : State σ) (as : List Arena) : Decidable (Counted s as) :=
  inferInstanceAs (Decidable (s.allocated.toNat = totalSize (as.map Arena.span)))

/-- The empty tree: no arena. -/
theorem layout_empty : Layout (State.empty : State σ).m [] ∧
    Counted (State.empty : State σ) [] :=
  ⟨⟨by simp, by simp, by simp⟩, rfl⟩

/-! ## What a layout gives -/

theorem arenaDisjoint_symm {x y : Nat × Nat} (h : ArenaDisjoint x y) : ArenaDisjoint y x :=
  Or.symm h

/-- Two members of a pairwise list are equal or related, for a symmetric relation. -/
theorem pairwise_mem {α : Type} {R : α → α → Prop} (hs : ∀ {x y}, R x y → R y x) {x y : α} :
    ∀ {l : List α}, l.Pairwise R → x ∈ l → y ∈ l → x = y ∨ R x y
  | [], _, hx, _ => by simp at hx
  | z :: l, h, hx, hy => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 hx with ex | hx <;> rcases List.mem_cons.1 hy with ey | hy
    · exact .inl (ex.trans ey.symm)
    · rw [ex]; exact .inr (h.1 y hy)
    · rw [ey]; exact .inr (hs (h.1 x hx))
    · exact pairwise_mem hs h.2 hx hy

/-- **An address belongs to one arena only**: two arenas of a layout that hold the same address
are the same arena. -/
theorem Layout.arena_unique {m : σ} {as : List Arena} (h : Layout m as) {a b : Arena}
    (ha : a ∈ as) (hb : b ∈ as) {w : Addr} (hwa : a.base ≤ w ∧ w < a.base + a.len)
    (hwb : b.base ≤ w ∧ w < b.base + b.len) : a = b := by
  have hd := List.pairwise_map.1 h.disjoint
  rcases pairwise_mem (fun h => arenaDisjoint_symm h) hd ha hb with e | e
  · exact e
  · unfold ArenaDisjoint Arena.span at e; dsimp only [Addr] at *; omega

/-- **A block belongs to one arena only.** -/
theorem Layout.block_unique {m : σ} {as : List Arena} (h : Layout m as) {a b : Arena}
    (ha : a ∈ as) (hb : b ∈ as) {x : Addr} (hxa : x ∈ a.blocks) (hxb : x ∈ b.blocks) :
    a = b := by
  have h1 := (h.tiled a ha).bounds x (by simp [hxa])
  have h2 := (h.tiled b hb).bounds x (by simp [hxb])
  exact h.arena_unique ha hb (w := x) (by dsimp only [Addr] at *; omega)
    (by dsimp only [Addr] at *; omega)

/-- **The sentinels lie outside every arena**: the list's two words and the tree's five come
before the first page an arena can start on. -/
theorem Layout.sentinels_outside {m : σ} {as : List Arena} (h : Layout m as) {a : Arena}
    (ha : a ∈ as) : listHead + 16 ≤ a.base ∧ treeHead + 40 ≤ a.base := by
  have := (h.placed a ha).1
  unfold listHead treeHead; dsimp only [Addr] at *; omega

/-! ## Editing one arena -/

/-- **An edit of one arena keeps the layout**: if only the words of one arena change, and a new
list tiles it, the layout holds with that list in the old one's place. -/
theorem Layout.edit {m m' : σ} {L R : List Arena} {base len : Addr} {xs ys : List Addr}
    (h : Layout m (L ++ ⟨base, len, xs⟩ :: R)) (ht : Tiled m' base len ys)
    (hm : ∀ w, w < base ∨ base + len ≤ w → rd m' w = rd m w) :
    Layout m' (L ++ ⟨base, len, ys⟩ :: R) := by
  have hmap : (L ++ ⟨base, len, ys⟩ :: R).map Arena.span =
      (L ++ ⟨base, len, xs⟩ :: R).map Arena.span := by simp [Arena.span]
  have hd := h.disjoint
  rw [List.map_append, List.map_cons, List.pairwise_append, List.pairwise_cons] at hd
  have apart : ∀ a, a ∈ L ∨ a ∈ R → ArenaDisjoint a.span (base, len) := by
    intro a ha
    rcases ha with ha | ha
    · exact hd.2.2 _ (List.mem_map_of_mem ha) _ List.mem_cons_self
    · exact arenaDisjoint_symm (hd.2.1.1 _ (List.mem_map_of_mem ha))
  have keep : ∀ a, a ∈ L ∨ a ∈ R → Tiled m' a.base a.len a.blocks := by
    intro a ha
    refine (h.tiled a (by rcases ha with ha | ha <;> simp [ha])).frame ?_
    intro w h1 h2
    have := apart a ha
    unfold ArenaDisjoint Arena.span at this
    exact hm w (by dsimp only [Addr] at *; omega)
  refine ⟨?_, ?_, by rw [hmap]; exact h.disjoint⟩
  · intro a ha
    rw [List.mem_append, List.mem_cons] at ha
    rcases ha with ha | ha | ha
    · exact keep a (.inl ha)
    · rw [ha]; exact ht
    · exact keep a (.inr ha)
  · intro a ha
    rw [List.mem_append, List.mem_cons] at ha
    rcases ha with ha | ha | ha
    · exact h.placed a (by simp [ha])
    · rw [ha]; exact h.placed ⟨base, len, xs⟩ (by simp)
    · exact h.placed a (by simp [ha])

omit [WordMem σ] in
/-- The counter does not see an edit of an arena's blocks: it stays exact while
`allocated_bytes` does not change. -/
theorem Counted.edit {s s' : State σ} {L R : List Arena} {base len : Addr} {xs ys : List Addr}
    (h : Counted s (L ++ ⟨base, len, xs⟩ :: R)) (hs : s'.allocated = s.allocated) :
    Counted s' (L ++ ⟨base, len, ys⟩ :: R) := by
  unfold Counted at *
  rw [hs, h]; simp [Arena.span]

end Oris.Mem
