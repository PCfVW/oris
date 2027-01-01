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
- **Theorem 2 over every arena**, on the model's functions: `split_layout`, `shift_layout` and
  `merge_layout`, each run edits one arena's list, logs its event and writes nothing outside
  that arena; `setUsed_layout` and `setUnused_layout` on the memory.
- **`grow`**: `grow_spec`, an arena added to the layout and its bytes to the counter, or
  nothing changed without an answer from the OS (`grow_none`).
- **Each condition is needed**: `split_layout_needs_disjoint`, `shift_layout_needs_disjoint`,
  `grow_spec_needs_size` and `grow_spec_needs_disjoint`.
-/

namespace Oris.Mem

open Oris.RB.Heap (Addr null exists_concat_of_ne_nil)
open Oris.Arith (Usize MAX_ALLOCATION ArenaDisjoint totalSize growSize growSize_spec
  allocated_map)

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

/-! ## `split`, `shift`, `merge` and the flag writes

Each run succeeds, edits one arena's list and keeps the others. The final state is written as
an update of the first: `mr`, `indexed` and `allocated` are unchanged (so `Counted` holds,
`Counted.edit`), and the log is one event longer. -/

section Lifted

variable [LawfulWordMem σ]

/-- **`split` keeps the layout**: the block `b` keeps `n` bytes and its flag, and a new block,
unused, takes the rest, right after it. Under `splitBlock_tiled`'s conditions: `split_block`'s
contract, and `n` at least 48, which every call site passes. -/
theorem split_layout {s : State σ} {L R : List Arena} {base len b : Addr} {l r : List Addr}
    {n : Usize} (h : Layout s.m (L ++ ⟨base, len, l ++ b :: r⟩ :: R))
    (h16 : n.toNat % 16 = 0) (h48 : 48 ≤ n.toNat) (hsz : n.toNat + 56 ≤ (size s.m b).toNat) :
    ∃ m', split b n s = some ((), { s with m := m', log := s.log ++ [.split b n] }) ∧
      Layout m' (L ++ ⟨base, len, l ++ b :: (b + 16 + n.toNat) :: r⟩ :: R) ∧
      ((size m' b).toNat = n.toNat ∧ used m' b = used s.m b ∧
        (size m' (b + 16 + n.toNat)).toNat = (size s.m b).toNat - n.toNat - 16 ∧
        used m' (b + 16 + n.toNat) = false) ∧
      ∀ w, w < base ∨ base + len ≤ w → rd m' w = rd s.m w := by
  have ht : Tiled s.m base len (l ++ b :: r) := h.tiled ⟨base, len, _⟩ (by simp)
  have hout := fun w => splitBlock_outside ht h16 hsz (a := w)
  exact ⟨_, split_run s b n, h.edit (splitBlock_tiled ht h16 h48 hsz) hout,
    splitBlock_reads ht h16 h48 hsz, hout⟩

/-- **`shift` keeps the layout**: the header of `b` moves up by `offs`, to the address it
returns, and the block before, a real block or the front fence, grows by `offs` and keeps its
flag. Under `shiftBlock_tiled`'s conditions. -/
theorem shift_layout {s : State σ} {L R : List Arena} {base len b : Addr} {l r : List Addr}
    {offs : Usize} (h : Layout s.m (L ++ ⟨base, len, l ++ b :: r⟩ :: R))
    (h16 : offs.toNat % 16 = 0) (ho : offs.toNat + 48 ≤ (size s.m b).toNat) :
    ∃ m', shift b offs s =
        some (b + offs.toNat, { s with m := m', log := s.log ++ [.shift b offs] }) ∧
      Layout m' (L ++ ⟨base, len, l ++ (b + offs.toNat) :: r⟩ :: R) ∧
      ((size m' (prev s.m b)).toNat = (size s.m (prev s.m b)).toNat + offs.toNat ∧
        used m' (prev s.m b) = used s.m (prev s.m b) ∧
        (size m' (b + offs.toNat)).toNat = (size s.m b).toNat - offs.toNat ∧
        used m' (b + offs.toNat) = false) ∧
      ∀ w, w < base ∨ base + len ≤ w → rd m' w = rd s.m w := by
  have ht : Tiled s.m base len (l ++ b :: r) := h.tiled ⟨base, len, _⟩ (by simp)
  have hout := fun w => shiftBlock_outside ht h16 ho (a := w)
  exact ⟨_, shift_run s b offs, h.edit (shiftBlock_tiled ht h16 ho) hout,
    shiftBlock_reads ht h16 ho, hout⟩

/-- **`merge` keeps the layout**: the block `t` leaves its arena's list, and the block before, a
real block or the front fence, grows by `t`'s header and bytes and keeps its flag. For any real
block. -/
theorem merge_layout {s : State σ} {L R : List Arena} {base len t : Addr} {l r : List Addr}
    (h : Layout s.m (L ++ ⟨base, len, l ++ t :: r⟩ :: R)) :
    ∃ m', merge t s = some ((), { s with m := m', log := s.log ++ [.merge t] }) ∧
      Layout m' (L ++ ⟨base, len, l ++ r⟩ :: R) ∧
      ((size m' (prev s.m t)).toNat =
          (size s.m (prev s.m t)).toNat + 16 + (size s.m t).toNat ∧
        used m' (prev s.m t) = used s.m (prev s.m t)) ∧
      ∀ w, w < base ∨ base + len ≤ w → rd m' w = rd s.m w := by
  have ht : Tiled s.m base len (l ++ t :: r) := h.tiled ⟨base, len, _⟩ (by simp)
  have hout := fun w => unlink_outside ht (t := t) (by simp) (a := w)
  refine ⟨_, merge_run s t, h.edit (unlink_tiled ht) hout, ?_, hout⟩
  obtain ⟨A, p, hA⟩ := exists_concat_of_ne_nil (List.cons_ne_nil base l)
  obtain ⟨q, B, hB⟩ := exists_head_cons r (endFence base len)
  have hch := ht.chain
  rw [chain_around (t := t) hA hB] at hch
  obtain ⟨-, ptp, -⟩ := hdrLinked_cons_cons.1 ((hdrLinked_append_iff A p _).1 hch).2
  rw [ptp]; exact unlink_pred ht hA

/-- **`set_used` keeps the layout**, for a real block of one of its arenas. -/
theorem setUsed_layout {m : σ} {as : List Arena} (h : Layout m as) {a : Arena} (ha : a ∈ as)
    {x : Addr} (hx : x ∈ a.blocks) : Layout (setUsed m x) as := by
  obtain ⟨L, R, rfl⟩ := List.append_of_mem ha
  have ht := h.tiled a ha
  exact h.edit (setUsed_tiled ht hx) fun _ => setUsed_outside ht hx

/-- **`set_unused` keeps the layout**, for a real block of one of its arenas. -/
theorem setUnused_layout {m : σ} {as : List Arena} (h : Layout m as) {a : Arena} (ha : a ∈ as)
    {x : Addr} (hx : x ∈ a.blocks) : Layout (setUnused m x) as := by
  obtain ⟨L, R, rfl⟩ := List.append_of_mem ha
  have ht := h.tiled a ha
  exact h.edit (setUnused_tiled ht hx) fun _ => setUnused_outside ht hx

end Lifted

/-! ## `grow` -/

/-- **`grow` without an answer from the OS changes nothing**, and returns `None`. -/
theorem grow_none (fuel : Nat) (sz : Usize) (s : State σ) :
    grow fuel none sz s = some (none, s) := rfl

/-- `grow` with an answer: the zeroing, the counter and the event of `system_alloc`, then
`add_block`. -/
theorem grow_run (fuel : Nat) (base : Addr) (sz : Usize) (s : State σ) :
    grow fuel (some base) sz s =
      (addBlock fuel base (growSize sz)
        { s with
          m := zero s.m base (growSize sz).toNat
          allocated := s.allocated + growSize sz
          log := s.log ++ [.map base (growSize sz)] }).bind fun p => some (some p.1, p.2) := rfl

/-- **`grow` adds an arena to the layout**, and its bytes to the counter: the new arena,
`growSize sz` bytes at the OS's answer, has one real block, unused and of at least `sz` bytes,
whose header `grow` returns. The log gains `map t`, `mr` and `indexed` are unchanged, and no word
outside the new arena changes. For a size up to `growSize_spec`'s bound, which both callers meet,
and an answer as `docs/memory-layer.md` §2 assumes it: on a page other than the first, ending
below `2^63`, disjoint from every arena. -/
theorem grow_spec [LawfulWordMem σ] {s : State σ} {as : List Arena} (fuel : Nat) {base : Addr}
    {sz : Usize} (h : Layout s.m as) (hc : Counted s as)
    (hsz : sz.toNat ≤ MAX_ALLOCATION.toNat + 16)
    (hlo : 65536 ≤ base) (hpg : base % 65536 = 0) (hhi : base + (growSize sz).toNat < 2^63)
    (hd : ∀ a ∈ as, ArenaDisjoint (base, (growSize sz).toNat) a.span) :
    ∃ m', let s' : State σ := { s with
            m := m'
            allocated := s.allocated + growSize sz
            log := s.log ++ [.map base (growSize sz)] }
      grow fuel (some base) sz s = some (some (base + 16), s') ∧
      Layout m' (⟨base, (growSize sz).toNat, [base + 16]⟩ :: as) ∧
      Counted s' (⟨base, (growSize sz).toNat, [base + 16]⟩ :: as) ∧
      (size m' (base + 16)).toNat = (growSize sz).toNat - 48 ∧
      sz.toNat ≤ (size m' (base + 16)).toNat ∧ used m' (base + 16) = false ∧
      ∀ w, w < base ∨ base + (growSize sz).toNat ≤ w → rd m' w = rd s.m w := by
  obtain ⟨-, g1, g2, -⟩ := growSize_spec sz hsz
  have hrun := grow_run fuel base sz s
  generalize growSize sz = T at *
  obtain ⟨m', e, ht, hs, hu, hf⟩ := addBlock_spec
    { s with
      m := zero s.m base T.toNat
      allocated := s.allocated + T
      log := s.log ++ [.map base T] } fuel (base := base) (sz := T)
    (by dsimp only [Addr] at *; omega) (by omega) (by omega) hhi
  have hout : ∀ w, w < base ∨ base + T.toNat ≤ w → rd m' w = rd s.m w := by
    intro w hw
    rw [hf w hw, LawfulWordMem.rd_zero, ite_eq_right (by dsimp only [Addr] at *; omega)]
  have hdis : ((⟨base, T.toNat, [base + 16]⟩ :: as).map Arena.span).Pairwise ArenaDisjoint := by
    rw [List.map_cons, List.pairwise_cons]
    refine ⟨fun y hy => ?_, h.disjoint⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    exact hd a ha
  rw [e] at hrun
  refine ⟨m', hrun, ⟨?_, ?_, hdis⟩, ?_, hs, by omega, hu, hout⟩
  · intro a ha
    rcases List.mem_cons.1 ha with ha | ha
    · rw [ha]; exact ht
    · refine (h.tiled a ha).frame fun w h1 h2 => hout w ?_
      have := hd a ha
      unfold ArenaDisjoint Arena.span at this
      dsimp only [Addr] at *; omega
  · intro a ha
    rcases List.mem_cons.1 ha with ha | ha
    · rw [ha]; exact ⟨hlo, hpg, g1⟩
    · exact h.placed a ha
  · refine (allocated_map (as.map Arena.span) (base, T.toNat) s.allocated T ?_ hdis hc rfl).1
    intro x hx
    rcases List.mem_cons.1 hx with hx | hx
    · rw [hx]; dsimp only [Addr] at *; omega
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      have := (h.tiled a ha).extent.2
      unfold Arena.span; dsimp only [Addr] at *; omega

/-! ## Each condition is needed

On concrete memories, computed by the kernel (`decide +kernel`). The conditions of
`split_layout` and `shift_layout` on the sizes are those of `splitBlock_tiled` and
`shiftBlock_tiled`, whose `_needs_` theorems are in `Mem/Tiled.lean`. The conditions below are
the ones about several arenas and about `grow`. Some get no theorem, because the conclusion
states them again, so that dropping one refutes the theorem for no interesting reason:
- the alignment and bounds of `grow`'s answer and of `addBlock_spec`'s base (`placed`, `extent`);
- the starting layout and counter of `grow_spec`, and the `placed` part of every starting layout;
- the disjointness in `merge_layout`, `setUsed_layout` and `setUnused_layout`. These write only
  words of their arena's own headers, which no arena at another base shares
  (`Tiled.base_eq_of_header`). -/

/-- A one-block arena of three pages at 65536, with another, of one page at 131072, laid out
inside that block's payload: each is tiled, and they overlap. For
`split_layout_needs_disjoint` and `shift_layout_needs_disjoint`. -/
private noncomputable def cexOverlap : Mem :=
  addBlockMem (addBlockMem WordMem.empty 65536 196608) 131072 65536

/-- **`split_layout` needs the arenas disjoint.** Two overlapping arenas, each tiled, on whole
pages; splitting the first one's block puts a header on one of the second's, which no list
tiles any more. -/
theorem split_layout_needs_disjoint :
    Tiled cexOverlap 65536 196608 [65552] ∧ Tiled cexOverlap 131072 65536 [131088] ∧
    ¬ ArenaDisjoint (65536, 196608) (131072, 65536) ∧
    (65520 : Usize).toNat % 16 = 0 ∧ 48 ≤ (65520 : Usize).toNat ∧
    (65520 : Usize).toNat + 56 ≤ (size cexOverlap 65552).toNat ∧
    ∃ m', split 65552 65520 ⟨cexOverlap, none, 0, [], []⟩ =
        some ((), ⟨m', none, 0, [], [.split 65552 65520]⟩) ∧
      ¬ ∃ xs, Tiled m' 131072 65536 xs :=
  ⟨by decide +kernel, by decide +kernel, by decide, by decide, by decide, by decide +kernel,
    _, rfl, by decide +kernel⟩

/-- **`shift_layout` needs the arenas disjoint.** As `split_layout_needs_disjoint`: the moved
header lands on one of the second arena's. The offset, 65536, meets the theorem's conditions; the
Rust's call sites shift by 16, 32 or 48 (`Arith.lean`'s `alignedShift_spec`). -/
theorem shift_layout_needs_disjoint :
    Tiled cexOverlap 65536 196608 [65552] ∧ Tiled cexOverlap 131072 65536 [131088] ∧
    ¬ ArenaDisjoint (65536, 196608) (131072, 65536) ∧
    (65536 : Usize).toNat % 16 = 0 ∧
    (65536 : Usize).toNat + 48 ≤ (size cexOverlap 65552).toNat ∧
    ∃ m', shift 65552 65536 ⟨cexOverlap, none, 0, [], []⟩ =
        some (131088, ⟨m', none, 0, [], [.shift 65552 65536]⟩) ∧
      ¬ ∃ xs, Tiled m' 131072 65536 xs :=
  ⟨by decide +kernel, by decide +kernel, by decide, by decide, by decide +kernel,
    _, rfl, by decide +kernel⟩

/-- **`grow_spec` needs the bound on the size.** For `2^64 - 48` bytes, the size and its three
headers wrap to 0: from the empty tree, `grow` maps no byte, returns a block all the same, and
has written a header where nothing is mapped. The starting layout and counter are
`layout_empty`'s, with no arena to be disjoint from. -/
theorem grow_spec_needs_size :
    ¬ (BitVec.ofNat 64 (2^64 - 48)).toNat ≤ MAX_ALLOCATION.toNat + 16 ∧
    (65536 : Addr) % 65536 = 0 ∧
    65536 + (growSize (BitVec.ofNat 64 (2^64 - 48))).toNat < 2^63 ∧
    growSize (BitVec.ofNat 64 (2^64 - 48)) = 0 ∧
    ∃ s', grow 0 (some 65536) (BitVec.ofNat 64 (2^64 - 48)) (State.empty : State Mem) =
        some (some 65552, s') ∧
      rd s'.m 65552 ≠ rd (State.empty : State Mem).m 65552 ∧
      ¬ ∃ xs, Tiled s'.m 65536 0 xs :=
  ⟨by decide +kernel, by decide, by decide +kernel, by decide +kernel, _, rfl,
    by decide +kernel, by decide +kernel⟩

/-- The tree after one `grow` from empty, of 65536 bytes: one arena of two pages at 65536. For
`grow_spec_needs_disjoint`. -/
private noncomputable def cexGrown : State Mem :=
  match grow 0 (some 65536) 65536 (State.empty : State Mem) with
  | some (_, s) => s
  | none => State.empty

/-- **`grow_spec` needs an answer disjoint from every arena.** After a first `grow`, an answer
on the second page of its arena meets every other condition; the new arena's headers overwrite
the first one's back fence, and no list tiles the first arena any more. -/
theorem grow_spec_needs_disjoint :
    Layout cexGrown.m [⟨65536, 131072, [65552]⟩] ∧
    Counted cexGrown [⟨65536, 131072, [65552]⟩] ∧
    (256 : Usize).toNat ≤ MAX_ALLOCATION.toNat + 16 ∧
    (65536 : Addr) ≤ 131072 ∧ (131072 : Addr) % 65536 = 0 ∧
    131072 + (growSize 256).toNat < 2^63 ∧
    ¬ ArenaDisjoint (131072, (growSize 256).toNat) (65536, 131072) ∧
    ∃ s', grow 0 (some 131072) 256 cexGrown = some (some 131088, s') ∧
      ¬ ∃ xs, Tiled s'.m 65536 131072 xs :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide,
    by decide +kernel, by decide +kernel, _, rfl, by decide +kernel⟩

end Oris.Mem
