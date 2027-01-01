-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Ops

/-!
# The memory layer: `purge`

Step 7 of the memory layer (`Lean/docs/memory-layer.md`, theorem 9 of §4, §19), over any memory with
the two laws: `purge` gives back to the OS exactly the arenas that are one free block.

- **`whole_arena`** (`wholeArena_eq`): on a real block, it answers with the arena's base and length
  if the block is the arena's only one, and with `None` otherwise.
- **An arena leaves** (`Inv.unmap`): once its one block is in hand, the invariant holds on the other
  arenas, whatever the words of that one become.
-/

namespace Oris.Mem

open Oris.Arith (Usize BLOCK_HEADER ArenaDisjoint allocated_unmap)
open Oris.RB.Heap
open RBTree (RBNode)

variable {σ : Type} [WordMem σ]

/-! ## The arena that is one free block -/

/-- **`whole_arena` on a real block**: the base and the length of its arena if the block is the
arena's only one, `None` otherwise. -/
theorem wholeArena_eq {m : σ} {as : List Arena} (h : Layout m as) {a : Arena} (ha : a ∈ as)
    {b : Addr} (hb : b ∈ a.blocks) :
    (a.blocks = [b] ∧ ∃ sz : Usize, sz.toNat = a.len ∧ wholeArena m b = some (a.base, sz)) ∨
      (a.blocks ≠ [b] ∧ wholeArena m b = none) := by
  obtain ⟨base, len, zs⟩ := a
  have ht : Tiled m base len zs := h.tiled _ ha
  have hpl : 65536 ≤ base := (h.placed _ ha).1
  obtain ⟨l, r, rfl⟩ := List.append_of_mem (show b ∈ zs from hb)
  obtain ⟨⟨A, hA⟩, -, -, B, hB⟩ := ht.around
  have hnb := next_eq m b
  have hend := ht.extent.2
  have hbd := ht.bounds
  by_cases hl : l = []
  · by_cases hr : r = []
    · subst hl hr
      left
      have hp : prev m b = base := by
        have := congrArg List.getLast? hA
        simpa using this.symm
      have hn : next m b = endFence base len := by
        have := congrArg List.head? hB
        simpa using this.symm
      have h1 := ht.front.1
      have h2 := ht.back.2
      have hz := (ht.real b (by simp)).1
      have hb2 := hbd b (by simp)
      refine ⟨rfl, ofAddr (mem b + (size m b).toNat + BLOCK_HEADER.toNat) - ofAddr base, ?_, ?_⟩
      · have e : mem b + (size m b).toNat + BLOCK_HEADER.toNat = base + len := by
          have h16 : BLOCK_HEADER.toNat = 16 := rfl
          rw [mem_eq, h16]; unfold endFence at hn; dsimp only [Addr] at *; omega
        have t1 : (ofAddr (base + len)).toNat = base + len := toAddr_ofAddr (by
          dsimp only [Addr] at *; omega)
        have t2 : (ofAddr base).toNat = base := toAddr_ofAddr (by dsimp only [Addr] at *; omega)
        rw [e, BitVec.toNat_sub_of_le (BitVec.le_def.2 (by
          rw [t1, t2]; exact Nat.le_add_right _ _)), t1, t2]
        exact Nat.add_sub_cancel_left _ _
      · unfold wholeArena
        simp only [hp, hn, h1, h2]
        rfl
    · right
      refine ⟨fun e => hr (by simpa [hl] using e), ?_⟩
      obtain ⟨q, r', rfl⟩ := List.exists_cons_of_ne_nil hr
      have hq : next m b = q := (List.cons.inj hB).1.symm
      have hz := (ht.real q (by simp)).1
      have : (size m (next m b) == 0) = false := by
        rw [hq, beq_eq_false_iff_ne]; intro e; rw [e] at hz; exact absurd hz (by decide)
      unfold wholeArena
      simp only [this, Bool.and_false, Bool.not_false, ite_true]
  · right
    refine ⟨fun e => hl ?_, ?_⟩
    · cases l with
      | nil => rfl
      | cons x l => simp at e
    have hm : prev m b ∈ l := by
      obtain ⟨l', x, rfl⟩ := exists_concat_of_ne_nil hl
      have := congrArg List.getLast? hA
      rw [← List.cons_append] at this
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.some.injEq] at this
      rw [← this]; simp
    have hpp := (ht.prev_bound (x := prev m b) (by simp [hm])).1
    have : (prev m (prev m b) == null) = false := by
      rw [beq_eq_false_iff_ne]; unfold null; dsimp only [Addr] at *; omega
    unfold wholeArena
    simp only [this, Bool.false_and, Bool.not_false, ite_true]

/-! ## An arena leaves -/

/-- The other arenas of a layout are apart from one of them. -/
theorem Layout.apart_mid {m : σ} {L R : List Arena} {a : Arena} (h : Layout m (L ++ a :: R))
    {a' : Arena} (ha' : a' ∈ L ++ R) : ArenaDisjoint a.span a'.span := by
  have hd := List.pairwise_append.1 (List.pairwise_map.1 h.disjoint)
  rcases List.mem_append.1 ha' with h' | h'
  · exact arenaDisjoint_symm (hd.2.2 _ h' _ List.mem_cons_self)
  · exact (List.pairwise_cons.1 hd.2.1).1 _ h'

/-- **An arena whose one block is in hand can leave**, whatever its words become: the invariant
holds on the other arenas, with the counter less its length, and the walk of the tree is the same.
-/
theorem Inv.unmap {s : State σ} {m' : σ} {L R : List Arena} {a : Arena} {b : Addr}
    {xs hand : List Addr} {sz : Usize} (h : Inv s (L ++ a :: R) xs (b :: hand))
    (hb : a.blocks = [b]) (hsz : sz.toNat = a.len)
    (hm : ∀ w, w < a.base ∨ a.base + a.len ≤ w → rd m' w = rd s.m w) :
    Inv { s with m := m', allocated := s.allocated - sz, log := s.log ++ [.unmap a.base sz] }
        (L ++ R) xs hand ∧
      (∀ t g, FreeTree s.m t g s.indexed → FreeTree m' t g s.indexed) ∧
      Evolves s (L ++ a :: R)
        { s with m := m', allocated := s.allocated - sz, log := s.log ++ [.unmap a.base sz] }
        (L ++ R) none none := by
  have hL := h.layout
  have haM : a ∈ L ++ a :: R := by simp
  have hsub : ∀ {a'}, a' ∈ L ++ R → a' ∈ L ++ a :: R := fun h' => by
    rcases List.mem_append.1 h' with h' | h' <;> simp [h']
  have hpg := (hL.placed a haM).1
  have hbb := (hL.tiled a haM).bounds b (by simp [hb])
  have hbr : Real (L ++ a :: R) b := ⟨a, haM, by simp [hb]⟩
  obtain ⟨-, hbu, hbs⟩ := (h.hand_iff b).1 List.mem_cons_self
  -- a header of another arena is outside the one that leaves
  have hout : ∀ {c}, Header (L ++ R) c → c + 16 ≤ a.base ∨ a.base + a.len ≤ c := by
    rintro c ⟨a', ha', hc⟩
    have h1 := (hL.tiled a' (hsub ha')).bounds c hc
    have h2 := hL.apart_mid ha'
    unfold ArenaDisjoint Arena.span at h2
    dsimp only [Addr] at *; omega
  have hre : ∀ c, Real (L ++ R) c ↔ Real (L ++ a :: R) c ∧ c ≠ b := fun c => by
    constructor
    · intro hc
      have := hout hc.header
      obtain ⟨a', ha', hc⟩ := hc
      exact ⟨⟨a', hsub ha', hc⟩, fun e => by dsimp only [Addr] at *; omega⟩
    · rintro ⟨⟨a', ha', hc⟩, hne⟩
      rcases List.mem_append.1 ha' with h' | h'
      · exact ⟨a', by simp [h'], hc⟩
      · rcases List.mem_cons.1 h' with rfl | h'
        · rw [hb, List.mem_singleton] at hc; exact absurd hc hne
        · exact ⟨a', by simp [h'], hc⟩
  have hk : KeepsHeaders s.m m' (L ++ R) := fun c hc => by
    have := hout hc
    refine ⟨hm c ?_, hm (c + 8) ?_⟩ <;> (dsimp only [Addr] at *; omega)
  have hpay : ∀ c, Real (L ++ R) c → ∀ w, c ≤ w → w < c + 16 + (size s.m c).toNat →
      rd m' w = rd s.m w := by
    rintro c ⟨a', ha', hc⟩ w h1 h2
    have h3 := (hL.tiled a' (hsub ha')).next_bound hc
    have h4 := (hL.tiled a' (hsub ha')).bounds c (by simp [hc])
    have h5 := hL.apart_mid ha'
    rw [next_eq] at h3
    unfold ArenaDisjoint Arena.span at h5
    exact hm w (by dsimp only [Addr] at *; omega)
  have hL0 : Layout s.m (L ++ R) := ⟨fun a' h' => hL.tiled a' (hsub h'),
    fun a' h' => hL.placed a' (hsub h'), hL.disjoint.sublist
      ((List.Sublist.refl L).append (List.sublist_cons_self a R) |>.map _)⟩
  have hL' := hL0.frame_headers hk
  have hst : ∀ c ∈ held s xs [], Real (L ++ R) c := fun c hc =>
    (hre c).2 ⟨(h.free_stored hc).1, fun e => hbs (e ▸ hc)⟩
  have h64 : ∀ w, w < 64 → rd m' w = rd s.m w := fun w hw =>
    hm w (.inl (by dsimp only [Addr] at *; omega))
  have hspan : (L ++ a :: R).map Arena.span = L.map Arena.span ++ a.span :: R.map Arena.span := by
    simp
  have herase : ((L ++ a :: R).map Arena.span).erase (a.base, sz.toNat) =
      (L ++ R).map Arena.span := by
    have e : (a.base, sz.toNat) = a.span := by rw [hsz]; rfl
    rw [hspan, e, List.erase_append_right _ fun hm => ?_, List.erase_cons_head, List.map_append]
    obtain ⟨a', h', e'⟩ := List.mem_map.1 hm
    have := hL.apart_mid (a' := a') (by simp [h'])
    rw [e'] at this
    unfold ArenaDisjoint Arena.span at this
    dsimp only [Addr] at *; omega
  refine ⟨h.relayout hL' ?_ rfl rfl h64 (fun c hc => ⟨hst c hc, fun w h1 h2 =>
      hpay c (hst c hc) w (by dsimp only [Addr] at *; omega) h2⟩) (fun c => ?_)
      (List.nodup_cons.1 (List.nodup_append.1 h.once).2.1).2 fun c hc h1 h2 => ?_,
    fun t g => h.tree_same h64 fun c hc w h1 h2 =>
      hpay c (hst c hc) w (by dsimp only [Addr] at *; omega) h2,
    fun c hc hu _ => ?_, fun c hc hu => .inr ?_, fun e => ?_, fun hf a' h' => hf a' (hsub h')⟩
  · show (s.allocated - sz).toNat = _
    rw [← herase, hsz]
    exact allocated_unmap _ _ _ _ (by rw [hspan]; simp [Arena.span]) h.counted hsz
  · have hbn := (List.nodup_cons.1 (List.nodup_append.1 h.once).2.1).1
    have h1 := h.hand_iff c
    rw [List.mem_cons] at h1
    show c ∈ hand ↔ _ ∧ used m' c = false ∧ _
    constructor
    · intro hc
      have hne : c ≠ b := fun e => hbn (e ▸ hc)
      obtain ⟨h2, h3, h4⟩ := h1.1 (.inr hc)
      have h5 := (hre c).2 ⟨h2, hne⟩
      exact ⟨h5, (hk.fields h5.header).used.trans h3, h4⟩
    · rintro ⟨h2, h3, h4⟩
      rw [(hk.fields h2.header).used] at h3
      obtain ⟨h5, hne⟩ := (hre c).1 h2
      exact (h1.2 ⟨h5, h3, h4⟩).resolve_left hne
  · change used m' c = false at h1
    change used m' (next m' c) = false at h2
    have hcr := (hre c).1 hc
    have f := hk.fields hc.header
    have hnx : Header (L ++ R) (next s.m c) := hL0.next_header hc
    rw [f.next, (hk.fields hnx).used] at h2
    rw [f.used] at h1
    have := h.coalesced c hcr.1 h1 h2
    have hnb : next s.m c ≠ b := fun e => by
      have := hout hnx; rw [e] at this; dsimp only [Addr] at *; omega
    show c ∈ hand ∨ next m' c ∈ hand
    rw [f.next]
    exact this.imp (fun h => (List.mem_cons.1 h).resolve_left hcr.2)
      fun h => (List.mem_cons.1 h).resolve_left hnb
  · have hc' := (hre c).2 ⟨hc, fun e => by rw [e, hbu] at hu; cases hu⟩
    have f := hk.fields hc'.header
    exact ⟨hc', f.used.trans hu, Nat.le_of_eq (congrArg BitVec.toNat f.size).symm,
      fun w h1 h2 => hpay c hc' w (by dsimp only [Addr] at *; omega) h2⟩
  · exact ⟨((hre c).1 hc).1, (hk.fields hc.header).used ▸ hu⟩
  · show _ = mapped (s.log ++ [.unmap a.base sz])
    rw [mapped_snoc, ← e]; exact herase.symm

end Oris.Mem
