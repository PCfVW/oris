-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Coalesce

/-!
# The memory layer: the layout edits keep the invariant

Steps 6a and 6b of the memory layer (`Lean/docs/memory-layer.md`, §17 and §18), over any memory
with the two laws.
`Mem/Layout.lean` shows that `split`, `shift`, `set_used`, `set_unused` and `grow` keep the layout.
Here each keeps the whole invariant, its stores included.

- **One lemma carries the stores to a new layout** (`Inv.relayout`): every stored block must be as
  it was, and the blocks in hand must be the other free ones.
- **The edits**: `split_inv`, `shift_inv`, `setUsed_inv`, `setUnused_inv`, `grow_inv`. None may
  touch a stored block: `split_inv_needs_unstored`, `shift_inv_needs_hand`, `shift_inv_needs_prev`,
  `setUsed_inv_needs_hand`, `setUnused_inv_needs_used`.
- **`merge`** (`join_inv`): two consecutive blocks become one, `merge_inv` with what it does to the
  used blocks.
- **A copy into a used block** (`copyWords_inv`, `copyWords_rd`): several such writes, and the words
  it leaves.
- **The program's write** (`write_inv`): inside a used block's payload it disturbs nothing; outside,
  it may (`write_inv_needs_used`, `write_inv_needs_real`).
- **A write outside the sentinels and the arenas** disturbs nothing (`Inv.elsewhere`).
- **What an operation does to the used blocks** (`Evolves`): each keeps its data, and none appears
  from nowhere. Every arena's first block stays 16 or 48 bytes after the base (`Near`), on which
  `purge` relies; `shift_inv` alone needs a condition for that (`shift_inv_needs_near`).
-/

namespace Oris.Mem

open Oris.Arith (Usize BLOCK_HEADER MAX_ALLOCATION ArenaDisjoint growSize growSize_spec)
open Oris.RB.Heap (Addr null)
open RBTree (RBNode)

variable {σ : Type} [WordMem σ]

/-! ## What a step does to the used blocks -/

/-- The regions mapped after one more event, as `(base, length)`, the latest first. -/
def mappedStep (l : List (Nat × Nat)) : Event → List (Nat × Nat)
  | .map base bytes => (base, bytes.toNat) :: l
  | .unmap base bytes => l.erase (base, bytes.toNat)
  | _ => l

/-- **The regions mapped at the end of a log**: those of its `map` events that no `unmap` has
given back. -/
def mapped (log : List Event) : List (Nat × Nat) := log.foldl mappedStep []

/-- One more event. -/
theorem mapped_snoc (log : List Event) (e : Event) :
    mapped (log ++ [e]) = mappedStep (mapped log) e := by
  unfold mapped; rw [List.foldl_append]; rfl

/-- **Where an arena's first block may start**: 16 bytes after the base, past the front fence's
header, or 48, once `shift` has moved it (`alignedShift_front`: once at most, and by 32 bytes). -/
def Near (base b : Addr) : Prop := b = base + 16 ∨ b = base + 48

/-- The arena has a real block, and the first one is where `Near` says. -/
def Arena.Fronted (a : Arena) : Prop := ∃ b, a.blocks.head? = some b ∧ Near a.base b

/-- **From `s` and its arenas `as` to `s'` and `as'`, what happened to the used blocks**: all but
`out` keep their data, and all but `new` were used before. -/
structure Evolves (s : State σ) (as : List Arena) (s' : State σ) (as' : List Arena)
    (out new : Option Addr) : Prop where
  /-- A used block other than `out` is still a real block, used, at least as large (a `shift`
  lengthens the block before it), and every word of its old payload is the same. -/
  kept : ∀ b, Real as b → used s.m b = true → out ≠ some b →
    Real as' b ∧ used s'.m b = true ∧ (size s.m b).toNat ≤ (size s'.m b).toNat ∧
      ∀ w, b + 16 ≤ w → w < b + 16 + (size s.m b).toNat → rd s'.m w = rd s.m w
  /-- A used block is `new` or was used before. -/
  back : ∀ b, Real as' b → used s'.m b = true → new = some b ∨ (Real as b ∧ used s.m b = true)
  /-- If the log said where the arenas are, it still does. -/
  arenas : as.map Arena.span = mapped s.log → as'.map Arena.span = mapped s'.log
  /-- If every arena had a first block near its base, every arena still has one. -/
  fronts : (∀ a ∈ as, a.Fronted) → ∀ a ∈ as', a.Fronted

/-- **Two steps in a row**, whatever each excepts and adds: `out` must cover the blocks used at the
start that either step excepts, and `new` the blocks used at the end that either step adds. -/
theorem Evolves.comp {s₁ s₂ s₃ : State σ} {as₁ as₂ as₃ : List Arena}
    {out out₁ out₂ new new₁ new₂ : Option Addr} (h : Evolves s₁ as₁ s₂ as₂ out₁ new₁)
    (h' : Evolves s₂ as₂ s₃ as₃ out₂ new₂)
    (ho : ∀ b, Real as₁ b → used s₁.m b = true → out ≠ some b → out₁ ≠ some b ∧ out₂ ≠ some b)
    (hn : ∀ b, Real as₃ b → used s₃.m b = true → new₁ = some b ∨ new₂ = some b →
      new = some b ∨ (Real as₁ b ∧ used s₁.m b = true)) :
    Evolves s₁ as₁ s₃ as₃ out new where
  kept b hb hu hb' := by
    obtain ⟨o1, o2⟩ := ho b hb hu hb'
    obtain ⟨r2, u2, z2, w2⟩ := h.kept b hb hu o1
    obtain ⟨r3, u3, z3, w3⟩ := h'.kept b r2 u2 o2
    exact ⟨r3, u3, Nat.le_trans z2 z3, fun w h1 h2 =>
      (w3 w h1 (by dsimp only [Addr] at *; omega)).trans (w2 w h1 h2)⟩
  back b hb hu := by
    rcases h'.back b hb hu with e | ⟨r, u⟩
    · exact hn b hb hu (.inr e)
    · rcases h.back b r u with e | e
      · exact hn b hb hu (.inl e)
      · exact .inr e
  arenas := h'.arenas ∘ h.arenas
  fronts := h'.fronts ∘ h.fronts

/-- A step, then one that only keeps. -/
theorem Evolves.trans {s₁ s₂ s₃ : State σ} {as₁ as₂ as₃ : List Arena} {out new : Option Addr}
    (h : Evolves s₁ as₁ s₂ as₂ out new) (h' : Evolves s₂ as₂ s₃ as₃ none none) :
    Evolves s₁ as₁ s₃ as₃ out new :=
  h.comp h' (fun _ _ _ e => ⟨e, by simp⟩) fun _ _ _ e => e.imp id fun e => by cases e

/-- A step that only keeps, then another. -/
theorem Evolves.after {s₁ s₂ s₃ : State σ} {as₁ as₂ as₃ : List Arena} {out new : Option Addr}
    (h : Evolves s₁ as₁ s₂ as₂ none none) (h' : Evolves s₂ as₂ s₃ as₃ out new) :
    Evolves s₁ as₁ s₃ as₃ out new :=
  h.comp h' (fun _ _ _ e => ⟨by simp, e⟩) fun _ _ _ e => e.elim (fun e => by cases e) .inl

/-- Excepting a block that was not used excepts nothing. -/
theorem Evolves.of_unused {s s' : State σ} {as as' : List Arena} {b : Addr} {new : Option Addr}
    (h : Evolves s as s' as' (some b) new) (hu : used s.m b = false) :
    Evolves s as s' as' none new :=
  ⟨fun c hc hcu _ => h.kept c hc hcu fun e => (by
    rw [Option.some.inj e, hcu] at hu; cases hu), h.back, h.arenas, h.fronts⟩

/-- Steps that change no header, no used block's payload and no arena only keep. -/
theorem Evolves.of_keeps {s s' : State σ} {as : List Arena} {ps : List Addr}
    (hh : KeepsHeaders s.m s'.m as) (hp : KeepsPayloads s.m s'.m as ps)
    (hf : ∀ b ∈ ps, used s.m b = false) (hl : mapped s'.log = mapped s.log) :
    Evolves s as s' as none none where
  kept b hb hu _ := by
    obtain ⟨h1, h2, h3, h4⟩ := UsedKept.of_keeps hh hp hf b hb hu
    exact ⟨h1, h2, by rw [h3]; exact Nat.le_refl _, h4⟩
  back b hb hu := .inr ⟨hb, (hh.fields hb.header).used ▸ hu⟩
  arenas h := h.trans hl.symm
  fronts := id

/-- Editing one arena's blocks changes no span. -/
theorem span_edit {L R : List Arena} {base len : Addr} {xs ys : List Addr} :
    (L ++ ⟨base, len, ys⟩ :: R).map Arena.span = (L ++ ⟨base, len, xs⟩ :: R).map Arena.span := by
  simp [Arena.span]

/-- Editing one arena's blocks, the first one still near the base if it was, keeps every arena's
first block near its base. -/
theorem fronts_edit {L R : List Arena} {base len : Addr} {xs ys : List Addr}
    (hy : Arena.Fronted ⟨base, len, xs⟩ → Arena.Fronted ⟨base, len, ys⟩)
    (h : ∀ a ∈ L ++ ⟨base, len, xs⟩ :: R, a.Fronted) :
    ∀ a ∈ L ++ ⟨base, len, ys⟩ :: R, a.Fronted := by
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · exact h a (by simp [ha])
  · rcases List.mem_cons.1 ha with rfl | ha
    · exact hy (h _ (by simp))
    · exact h a (by simp [ha])

/-- A list with the same first block. -/
theorem Arena.Fronted.head {base len : Addr} {xs ys : List Addr}
    (h : Arena.Fronted ⟨base, len, xs⟩) (e : ys.head? = xs.head?) :
    Arena.Fronted ⟨base, len, ys⟩ := by
  obtain ⟨b, hb, hn⟩ := h
  exact ⟨b, e.trans hb, hn⟩

/-- Editing after a block leaves the first one. -/
theorem head_mid {l r r' : List Addr} {b : Addr} :
    (l ++ b :: r).head? = (l ++ b :: r').head? := by cases l <;> rfl

/-- The blocks in hand are the free ones in no store. -/
theorem Inv.hand_iff {s : State σ} {as : List Arena} {xs hand : List Addr}
    (h : Inv s as xs hand) (c : Addr) :
    c ∈ hand ↔ Real as c ∧ used s.m c = false ∧ c ∉ held s xs [] := by
  have hd := h.once
  have e : held s xs hand = held s xs [] ++ hand := by simp [held]
  rw [e, List.nodup_append] at hd
  rw [← and_assoc, ← h.stored, e, List.mem_append]
  exact ⟨fun hc => ⟨.inr hc, fun hc' => hd.2.2 c hc' c hc rfl⟩,
    fun ⟨hc, hn⟩ => hc.resolve_left hn⟩

/-- **The same free tree in another memory**, for one that keeps the sentinel's words and, for each
stored block, its size word and its payload. -/
theorem Inv.tree_same {s : State σ} {m' : σ} {as : List Arena} {xs hand : List Addr}
    (h : Inv s as xs hand) (h64 : ∀ w, w < 64 → rd m' w = rd s.m w)
    (hst : ∀ b ∈ held s xs [], ∀ w, b + 8 ≤ w → w < b + 16 + (size s.m b).toNat →
      rd m' w = rd s.m w)
    {t : RBNode Addr} {g : Addr → List Addr} (hF : FreeTree s.m t g s.indexed) :
    FreeTree m' t g s.indexed := by
  have hsz := fun b (hb : b ∈ held s xs []) => h.layout.real_size (h.free_stored hb).1
  refine hF.frame (fun a ha w h1 h2 => ?_) fun a ha => ?_
  · rcases List.mem_cons.1 ha with rfl | ha
    · unfold treeHead at h2; exact h64 w (by dsimp only [Addr] at *; omega)
    · obtain ⟨h3, h4⟩ := h.indexed_block ha
      have h5 := hsz _ h4
      rw [mem_eq] at h3
      exact hst _ h4 w (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
  · obtain ⟨h3, h4⟩ := h.indexed_block ha
    have h5 := hsz _ h4
    rw [mem_eq] at h3
    exact hst _ h4 _ (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)

/-- **The stores on a new layout.** If a layout `as'` holds in `s'`, whose cache and indexed nodes
are those of `s`, the sentinels' words are kept, and so are, for each stored block, its size word
and its payload, then the invariant holds with any list of blocks in hand that are the free blocks
in no store, and around which alone two neighbours are free. -/
theorem Inv.relayout {s s' : State σ} {as as' : List Arena} {xs hand hand' : List Addr}
    (h : Inv s as xs hand) (hL : Layout s'.m as') (hC : Counted s' as') (hmr : s'.mr = s.mr)
    (hix : s'.indexed = s.indexed) (h64 : ∀ w, w < 64 → rd s'.m w = rd s.m w)
    (hst : ∀ b ∈ held s xs [], Real as' b ∧
      ∀ w, b + 8 ≤ w → w < b + 16 + (size s.m b).toNat → rd s'.m w = rd s.m w)
    (hh : ∀ c, c ∈ hand' ↔ Real as' c ∧ used s'.m c = false ∧ c ∉ held s xs [])
    (hn : hand'.Nodup) (hc : Coalesced s'.m as' hand') : Inv s' as' xs hand' := by
  have hsz := fun b (hb : b ∈ held s xs []) => h.layout.real_size (h.free_stored hb).1
  have hfld := fun b (hb : b ∈ held s xs []) => hdr_of_rd.2
    ((hst b hb).2 (b + 8) (Nat.le_refl _) (by dsimp only [Addr] at *; omega))
  have hheld : held s' xs hand' = held s xs [] ++ hand' := by simp [held, hmr, hix]
  constructor
  · exact hL
  · exact hC
  · obtain ⟨t, g, hF⟩ := h.tree
    exact ⟨t, g, hix ▸ h.tree_same h64 (fun b hb => (hst b hb).2) hF⟩
  · refine h.list.frame fun x hx => ?_
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h64 _ (by decide), h64 _ (by decide)⟩
    · obtain ⟨h3, h4⟩ := h.listed_block hx
      have h5 := hsz _ h4
      rw [mem_eq] at h3
      exact ⟨(hst _ h4).2 _ (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega),
        (hst _ h4).2 _ (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)⟩
  · intro b
    rw [hheld, List.mem_append, hh]
    constructor
    · rintro (hb | hb)
      · exact ⟨(hst b hb).1, (hfld b hb).2.1.trans (h.free_stored hb).2⟩
      · exact ⟨hb.1, hb.2.1⟩
    · intro hb
      by_cases hm : b ∈ held s xs []
      · exact .inl hm
      · exact .inr ⟨hb.1, hb.2, hm⟩
  · rw [hheld, List.nodup_append]
    refine ⟨?_, hn, fun b hb c hb' e => ((hh c).1 hb').2.2 (e ▸ hb)⟩
    have e : held s xs hand = held s xs [] ++ hand := by simp [held]
    exact (List.nodup_append.1 (e ▸ h.once)).1
  · intro n hn
    rw [hix] at hn
    rw [(hfld _ (h.indexed_block hn).2).1]; exact h.large n hn
  · intro x hx
    rw [(hfld _ (h.listed_block hx).2).1]; exact h.small x hx
  · exact hc

/-! ## The flag writes -/

variable [LawfulWordMem σ]

/-- **`set_used` keeps the invariant**, for a block in hand, which leaves the hand. Nothing but its
flag changes. That it is in hand is needed (`setUsed_inv_needs_hand`). -/
theorem setUsed_inv {s : State σ} {as : List Arena} {xs hand : List Addr} {b : Addr}
    (h : Inv s as xs (b :: hand)) :
    Inv { s with m := setUsed s.m b } as xs hand ∧
      Evolves s as { s with m := setUsed s.m b } as none (some b) := by
  have hL := h.layout
  obtain ⟨hr, -, hns⟩ := (h.hand_iff b).1 List.mem_cons_self
  obtain ⟨a, ha, hb⟩ := id hr
  have h1 := hL.header_bounds hr.header
  have hnd := List.nodup_append.1 h.once
  have fr : ∀ w : Addr, w ≠ b + 8 → rd (setUsed s.m b) w = rd s.m w := fun w hw => by
    unfold setUsed sfAddr; exact rd_wr_of_ne hw
  have hpay : ∀ c, Real as c → ∀ w, c + 16 ≤ w → w < c + 16 + (size s.m c).toNat →
      rd (setUsed s.m b) w = rd s.m w := fun c hc w h2 h3 => by
    have := hL.clear hc hr.header
    exact fr w (by dsimp only [Addr] at *; omega)
  have hbn := (List.nodup_cons.1 hnd.2.1).1
  refine ⟨h.relayout (setUsed_layout hL ha hb) h.counted rfl rfl
    (fun w hw => fr w (by dsimp only [Addr] at *; omega)) (fun c hc => ?_) (fun c => ?_)
    (List.nodup_cons.1 hnd.2.1).2 fun c hc hu hu' => ?_, ?_, ?_, id, id⟩
  · have hne : c ≠ b := fun e => hns (e ▸ hc)
    have hcr := (h.free_stored hc).1
    have h2 := hL.header_bounds hcr.header
    refine ⟨hcr, fun w h3 h4 => ?_⟩
    by_cases hw : w < c + 16
    · exact fr w (by dsimp only [Addr] at *; omega)
    · exact hpay c hcr w (by dsimp only [Addr] at *; omega) h4
  · have := h.hand_iff c
    rw [List.mem_cons] at this
    by_cases e : c = b
    · subst e
      exact ⟨fun hc => absurd hc hbn, fun hc => by
        have := hc.2.1; rw [used_setUsed_self] at this; cases this⟩
    · rw [used_setUsed_ne e, ← this]; simp [e]
  · change used (setUsed s.m b) c = false at hu
    change used (setUsed s.m b) (next (setUsed s.m b) c) = false at hu'
    show c ∈ hand ∨ next (setUsed s.m b) c ∈ hand
    rw [next_setUsed] at hu' ⊢
    have e1 : c ≠ b := fun e => by rw [e, used_setUsed_self] at hu; cases hu
    have e2 : next s.m c ≠ b := fun e => by rw [e, used_setUsed_self] at hu'; cases hu'
    rw [used_setUsed_ne e1] at hu
    rw [used_setUsed_ne e2] at hu'
    simpa [e1, e2] using h.coalesced c hc hu hu'
  · intro c hc hu _
    refine ⟨hc, ?_, Nat.le_of_eq (congrArg BitVec.toNat (size_setUsed s.m b c)).symm, hpay c hc⟩
    by_cases e : c = b
    · rw [e]; exact used_setUsed_self _ _
    · exact (used_setUsed_ne e).trans hu
  · intro c hc hu
    by_cases e : c = b
    · exact .inl (by rw [e])
    · exact .inr ⟨hc, (used_setUsed_ne e).symm.trans hu⟩

/-- **`set_unused` keeps the invariant**, for a used block, which is then in hand. Nothing but its
flag changes. That it is used is needed (`setUnused_inv_needs_used`). -/
theorem setUnused_inv {s : State σ} {as : List Arena} {xs hand : List Addr} {b : Addr}
    (h : Inv s as xs hand) (hr : Real as b) (hu : used s.m b = true) :
    Inv { s with m := setUnused s.m b } as xs (b :: hand) ∧
      Evolves s as { s with m := setUnused s.m b } as (some b) none := by
  have hL := h.layout
  obtain ⟨a, ha, hb⟩ := id hr
  have h1 := hL.header_bounds hr.header
  have hnh : b ∉ held s xs hand := fun hm => by rw [(h.free hm).2] at hu; cases hu
  have hns : b ∉ held s xs [] := fun hm => hnh (held_of_stored hm)
  have hbh : b ∉ hand := fun hm => hnh (List.mem_append_right _ hm)
  have fr : ∀ w : Addr, w ≠ b + 8 → rd (setUnused s.m b) w = rd s.m w := fun w hw => by
    unfold setUnused sfAddr; exact rd_wr_of_ne hw
  have hpay : ∀ c, Real as c → ∀ w, c + 16 ≤ w → w < c + 16 + (size s.m c).toNat →
      rd (setUnused s.m b) w = rd s.m w := fun c hc w h2 h3 => by
    have := hL.clear hc hr.header
    exact fr w (by dsimp only [Addr] at *; omega)
  refine ⟨h.relayout (setUnused_layout hL ha hb) h.counted rfl rfl
    (fun w hw => fr w (by dsimp only [Addr] at *; omega)) (fun c hc => ?_) (fun c => ?_)
    (List.nodup_cons.2 ⟨hbh, (List.nodup_append.1 h.once).2.1⟩) fun c hc hu hu' => ?_,
    ?_, ?_, id, id⟩
  · have hne : c ≠ b := fun e => hns (e ▸ hc)
    have hcr := (h.free_stored hc).1
    have h2 := hL.header_bounds hcr.header
    refine ⟨hcr, fun w h3 h4 => ?_⟩
    by_cases hw : w < c + 16
    · exact fr w (by dsimp only [Addr] at *; omega)
    · exact hpay c hcr w (by dsimp only [Addr] at *; omega) h4
  · rw [List.mem_cons]
    by_cases e : c = b
    · subst e; simp [hr, hns, used_setUnused_self]
    · rw [used_setUnused_ne e, ← h.hand_iff c]; simp [e]
  · change used (setUnused s.m b) c = false at hu
    change used (setUnused s.m b) (next (setUnused s.m b) c) = false at hu'
    show c ∈ b :: hand ∨ next (setUnused s.m b) c ∈ b :: hand
    rw [next_setUnused] at hu' ⊢
    by_cases e1 : c = b
    · exact .inl (by simp [e1])
    by_cases e2 : next s.m c = b
    · exact .inr (by simp [e2])
    rw [used_setUnused_ne e1] at hu
    rw [used_setUnused_ne e2] at hu'
    exact (h.coalesced c hc hu hu').imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
  · intro c hc hu ho
    have e : c ≠ b := fun e => ho (by rw [e])
    exact ⟨hc, (used_setUnused_ne e).trans hu,
      Nat.le_of_eq (congrArg BitVec.toNat (size_setUnused s.m b c)).symm, hpay c hc⟩
  · intro c hc hu
    change used (setUnused s.m b) c = true at hu
    have e : c ≠ b := fun e => by rw [e, used_setUnused_self] at hu; cases hu
    exact .inr ⟨hc, (used_setUnused_ne e).symm.trans hu⟩

/-! ## `split` and `shift` -/

/-- Putting a block into an arena's list adds it alone to the real blocks. -/
theorem real_insert {L R : List Arena} {base len t c : Addr} {l r : List Addr} :
    Real (L ++ ⟨base, len, l ++ t :: r⟩ :: R) c ↔
      c = t ∨ Real (L ++ ⟨base, len, l ++ r⟩ :: R) c := by
  rw [real_mid, real_mid, ← or_assoc]
  simp only [List.mem_append, List.mem_cons, or_left_comm]

/-- **What `split_block` leaves alone**: every word but the new header's two, the size of `b` and
the `prev` of `b`'s old `next`. -/
theorem splitBlock_frame {m : σ} {base len b : Addr} {l r : List Addr} {n : Usize}
    (h : Tiled m base len (l ++ b :: r)) (h16 : n.toNat % 16 = 0)
    (hsz : n.toNat + 56 ≤ (size m b).toNat) {w : Addr} (h1 : w ≠ b + 16 + n.toNat)
    (h2 : w ≠ b + 16 + n.toNat + 8) (h3 : w ≠ next m b) (h4 : w ≠ b + 8) :
    rd (setUnused (linkAfter m (b + (n + BLOCK_HEADER).toNat) b)
      (b + (n + BLOCK_HEADER).toNat)) w = rd m w := by
  have hba := h.aligned b (by simp)
  have hbr := h.real b (by simp)
  have hnb := h.next_bound (x := b) (by simp)
  have hext := h.extent
  have hnw : b + (n + BLOCK_HEADER).toNat = b + 16 + n.toNat := by
    rw [toNat_add_header (by have := (size m b).isLt; dsimp only [Addr] at *; omega)]
    dsimp only [Addr]; omega
  rw [hnw]
  rw [next_eq] at hnb
  rw [← linkAfter_frame m (b + 16 + n.toNat) b (by dsimp only [Addr] at *; omega)
    (by rw [next_eq]; dsimp only [Addr] at *; omega)
    (by rw [next_eq]; dsimp only [Addr] at *; omega)
    (by rw [next_eq]; dsimp only [Addr] at *; omega) h1 h2 h3 h4]
  unfold setUnused sfAddr
  exact rd_wr_of_ne h2

/-- **What `shift_block` leaves alone**: every word but the moved header's two, the size of `b`'s
old `prev` and the `prev` of its `next`. -/
theorem shiftBlock_frame {m : σ} {base len b : Addr} {l r : List Addr} {offs : Usize}
    (h : Tiled m base len (l ++ b :: r)) (h16 : offs.toNat % 16 = 0)
    (ho : offs.toNat + 48 ≤ (size m b).toNat) {w : Addr} (h1 : w ≠ b + offs.toNat)
    (h2 : w ≠ b + offs.toNat + 8) (h3 : w ≠ next m b) (h4 : w ≠ prev m b + 8) :
    rd (setUnused (linkAfter (unlink m b) (b + offs.toNat) (prev m b)) (b + offs.toNat)) w =
      rd m w := by
  obtain ⟨⟨A, hA⟩, npb, -⟩ := h.around
  have hba := h.aligned b (by simp)
  have hbr := h.real b (by simp)
  have hpb := h.prev_bound (x := b) (by simp)
  have hnb := h.next_bound (x := b) (by simp)
  have hext := h.extent
  rw [next_eq] at npb hnb
  have hn1 : next (unlink m b) (prev m b) = next m b := by
    rw [next_eq, next_eq, (unlink_pred h hA).1]; dsimp only [Addr] at *; omega
  have hnx := next_eq m b
  rw [← unlink_frame m b h3 h4, ← linkAfter_frame (unlink m b) (b + offs.toNat) (prev m b)
    (by dsimp only [Addr] at *; omega) (by rw [hn1]; dsimp only [Addr] at *; omega)
    (by rw [hn1]; dsimp only [Addr] at *; omega) (by rw [hn1]; dsimp only [Addr] at *; omega)
    h1 h2 (by rw [hn1]; exact h3) h4]
  unfold setUnused sfAddr
  exact rd_wr_of_ne h2

/-- **`split` keeps the invariant**: the block `b`, used or in hand, keeps `n` bytes, and the new
block after it, unused, is in hand. Every word of `b`'s old payload is the same but the two of the
new header. Under `split_layout`'s conditions. That `b` is in no store is needed
(`split_inv_needs_unstored`). -/
theorem split_inv {s : State σ} {L R : List Arena} {base len b : Addr} {l r xs hand : List Addr}
    {n : Usize} (h : Inv s (L ++ ⟨base, len, l ++ b :: r⟩ :: R) xs hand)
    (hb : used s.m b = true ∨ b ∈ hand)
    (h16 : n.toNat % 16 = 0) (h48 : 48 ≤ n.toNat) (hsz : n.toNat + 56 ≤ (size s.m b).toNat) :
    ∃ s', split b n s = some ((), s') ∧
      Inv s' (L ++ ⟨base, len, l ++ b :: (b + 16 + n.toNat) :: r⟩ :: R) xs
        ((b + 16 + n.toNat) :: hand) ∧
      ((size s'.m b).toNat = n.toNat ∧ used s'.m b = used s.m b ∧
        next s'.m b = b + 16 + n.toNat ∧ next s'.m (b + 16 + n.toNat) = next s.m b ∧
        used s'.m (next s.m b) = used s.m (next s.m b) ∧ prev s'.m b = prev s.m b ∧
        used s'.m (prev s.m b) = used s.m (prev s.m b)) ∧
      (∀ w, b + 16 ≤ w → w < next s.m b → w ≠ b + 16 + n.toNat → w ≠ b + 16 + n.toNat + 8 →
        rd s'.m w = rd s.m w) ∧
      s'.indexed = s.indexed ∧
      Evolves s (L ++ ⟨base, len, l ++ b :: r⟩ :: R) s'
        (L ++ ⟨base, len, l ++ b :: (b + 16 + n.toNat) :: r⟩ :: R) (some b) none := by
  have hL := h.layout
  have ht : Tiled s.m base len (l ++ b :: r) := hL.tiled ⟨base, len, _⟩ (by simp)
  obtain ⟨m', hrun, hL', ⟨hzb, hub, hzc, huc⟩, -⟩ := split_layout hL h16 h48 hsz
  have hm' : _ = m' := Option.some.inj
    (congrArg (fun o => o.map fun x => x.2.m) ((split_run s b n).symm.trans hrun))
  have fr : ∀ w : Addr, w ≠ b + 16 + n.toNat → w ≠ b + 16 + n.toNat + 8 → w ≠ next s.m b →
      w ≠ b + 8 → rd m' w = rd s.m w := fun w h1 h2 h3 h4 => by
    rw [← hm']; exact splitBlock_frame ht h16 hsz h1 h2 h3 h4
  have hbr : Real (L ++ ⟨base, len, l ++ b :: r⟩ :: R) b := real_mid.2 (.inl (by simp))
  have hN := hL.next_header hbr
  have aB := hL.header_bounds hbr.header
  have aN := hL.header_bounds hN
  have hnx := next_eq s.m b
  have hre : ∀ c, Real (L ++ ⟨base, len, l ++ b :: (b + 16 + n.toNat) :: r⟩ :: R) c ↔
      c = b + 16 + n.toNat ∨ Real (L ++ ⟨base, len, l ++ b :: r⟩ :: R) c := fun c => by
    have := real_insert (L := L) (R := R) (base := base) (len := len) (t := b + 16 + n.toNat)
      (c := c) (l := l ++ [b]) (r := r)
    simpa using this
  have hcn : ¬ Header (L ++ ⟨base, len, l ++ b :: r⟩ :: R) (b + 16 + n.toNat) := fun hc => by
    have := hL.clear hbr hc; dsimp only [Addr] at *; omega
  generalize hcd : b + 16 + n.toNat = c at *
  have hfld : ∀ d, Header (L ++ ⟨base, len, l ++ b :: r⟩ :: R) d → d ≠ b →
      size m' d = size s.m d ∧ used m' d = used s.m d ∧ next m' d = next s.m d := by
    intro d hd hne
    have aD := hL.header_bounds hd
    have hdc : d ≠ c := fun e => hcn (e ▸ hd)
    exact hdr_of_rd.2 (fr _ (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
      (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega))
  have hpay : ∀ d, Real (L ++ ⟨base, len, l ++ b :: r⟩ :: R) d → d ≠ b → ∀ w, d + 16 ≤ w →
      w < d + 16 + (size s.m d).toNat → rd m' w = rd s.m w := by
    intro d hd hne w h1 h2
    have c1 := hL.clear hd hN
    have c2 := hL.real_apart hd hbr hne
    exact fr w (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
      (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
  have hbs : b ∉ held s xs [] := fun hm => by
    rcases hb with hb | hb
    · rw [(h.free_stored hm).2] at hb; cases hb
    · exact ((h.hand_iff b).1 hb).2.2 hm
  have hus : ∀ d, Header (L ++ ⟨base, len, l ++ b :: r⟩ :: R) d → used m' d = used s.m d :=
    fun d hd => by
      by_cases e : d = b
      · rw [e]; exact hub
      · exact (hfld d hd e).2.1
  have hnb : next m' b = c := by rw [next_eq]; dsimp only [Addr] at *; omega
  have hcs : c ∉ held s xs [] := fun hm => hcn (h.free_stored hm).1.header
  refine ⟨_, hrun, h.relayout hL' (h.counted.edit rfl) rfl rfl (fun w hw => ?_) (fun d hd => ?_)
    (fun d => ?_) (List.nodup_cons.2 ⟨fun hm => hcn ((h.hand_iff c).1 hm).1.header,
      (List.nodup_append.1 h.once).2.1⟩) fun d hd h1 h2 => ?_,
    ⟨hzb, hub, hnb, ?_, hus _ hN, ?_, hus _ (hL.prev_header hbr)⟩,
    fun w h1 h2 h3 h4 => fr w h3 h4 (Nat.ne_of_lt h2) (by dsimp only [Addr] at *; omega), rfl,
    ?_, ?_,
    fun e => ?_, fronts_edit fun h => h.head head_mid⟩
  · exact fr w (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
      (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
  · have hdr := (h.free_stored hd).1
    have hne : d ≠ b := fun e => hbs (e ▸ hd)
    have hdc : d ≠ c := fun e => hcs (e ▸ hd)
    have aD := hL.header_bounds hdr.header
    refine ⟨(hre d).2 (.inr hdr), fun w h1 h2 => ?_⟩
    by_cases hw : w < d + 16
    · have c1 := hL.real_apart hdr hbr hne
      have c2 := hL.clear hdr hN
      have c3 := hL.clear hbr hdr.header
      exact fr w (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
        (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
    · exact hpay d hdr hne w (by dsimp only [Addr] at *; omega) h2
  · rw [List.mem_cons, hre]
    by_cases e : d = c
    · rw [e]; exact ⟨fun _ => ⟨.inl rfl, huc, hcs⟩, fun _ => .inl rfl⟩
    · rw [h.hand_iff d]
      simp only [e, false_or]
      exact and_congr_right fun hd => by rw [hus d hd.header]
  · change used m' d = false at h1
    change used m' (next m' d) = false at h2
    show d ∈ c :: hand ∨ next m' d ∈ c :: hand
    rcases (hre d).1 hd with e | hd
    · exact .inl (by simp [e])
    by_cases e : d = b
    · exact .inr (by rw [e, hnb]; simp)
    · rw [(hfld d hd.header e).2.2] at h2 ⊢
      rw [hus _ (hL.next_header hd)] at h2
      rw [hus _ hd.header] at h1
      exact (h.coalesced d hd h1 h2).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
  · show next m' c = _
    rw [next_eq]; dsimp only [Addr] at *; omega
  · exact hdr_of_rd.1 (fr b (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
      (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega))
  · intro d hd hu ho
    have hne : d ≠ b := fun e => ho (by rw [e])
    exact ⟨(hre d).2 (.inr hd), (hus d hd.header).trans hu,
      Nat.le_of_eq (congrArg BitVec.toNat (hfld d hd.header hne).1).symm, hpay d hd hne⟩
  · intro d hd hu
    change used m' d = true at hu
    rcases (hre d).1 hd with e | hd
    · rw [e, huc] at hu; cases hu
    · exact .inr ⟨hd, (hus d hd.header).symm.trans hu⟩
  · rw [show mapped (s.log ++ [.split b n]) = mapped s.log from mapped_snoc _ _, ← e]
    exact span_edit

/-- **`shift` keeps the invariant**: the block `b`, in hand, starts `offs` bytes later, still in
hand, and the block before it, used or in hand, is `offs` bytes longer. Every word of `b`'s old
payload is the same but the two of the moved header. Under `shift_layout`'s conditions. That neither
is in a store is needed (`shift_inv_needs_hand`, `shift_inv_needs_prev`). `hfr` is for
`Evolves.fronts` alone, which needs it (`shift_inv_needs_near`). -/
theorem shift_inv {s : State σ} {L R : List Arena} {base len b : Addr} {l r xs hand : List Addr}
    {offs : Usize} (h : Inv s (L ++ ⟨base, len, l ++ b :: r⟩ :: R) xs hand) (hb : b ∈ hand)
    (hp : used s.m (prev s.m b) = true ∨ prev s.m b ∈ hand)
    (h16 : offs.toNat % 16 = 0) (ho : offs.toNat + 48 ≤ (size s.m b).toNat)
    (hfr : Near base b → Near base (b + offs.toNat)) :
    ∃ s', shift b offs s = some (b + offs.toNat, s') ∧
      Inv s' (L ++ ⟨base, len, l ++ (b + offs.toNat) :: r⟩ :: R) xs
        ((b + offs.toNat) :: hand.erase b) ∧
      ((size s'.m (b + offs.toNat)).toNat = (size s.m b).toNat - offs.toNat ∧
        next s'.m (b + offs.toNat) = next s.m b ∧
        used s'.m (next s.m b) = used s.m (next s.m b)) ∧
      (∀ w, b + 16 ≤ w → w < next s.m b → w ≠ b + offs.toNat → w ≠ b + offs.toNat + 8 →
        rd s'.m w = rd s.m w) ∧
      s'.indexed = s.indexed ∧
      Evolves s (L ++ ⟨base, len, l ++ b :: r⟩ :: R) s'
        (L ++ ⟨base, len, l ++ (b + offs.toNat) :: r⟩ :: R) none none := by
  have hL := h.layout
  have ht : Tiled s.m base len (l ++ b :: r) := hL.tiled ⟨base, len, _⟩ (by simp)
  obtain ⟨m', hrun, hL', ⟨hzp, hup, hzc, huc⟩, -⟩ := shift_layout hL h16 ho
  have hm' : _ = m' := Option.some.inj
    (congrArg (fun o => o.map fun x => x.2.m) ((shift_run s b offs).symm.trans hrun))
  have fr : ∀ w : Addr, w ≠ b + offs.toNat → w ≠ b + offs.toNat + 8 → w ≠ next s.m b →
      w ≠ prev s.m b + 8 → rd m' w = rd s.m w := fun w h1 h2 h3 h4 => by
    rw [← hm']; exact shiftBlock_frame ht h16 ho h1 h2 h3 h4
  have hbr : Real (L ++ ⟨base, len, l ++ b :: r⟩ :: R) b := real_mid.2 (.inl (by simp))
  have hub := ((h.hand_iff b).1 hb).2.1
  have hN := hL.next_header hbr
  have hP := hL.prev_header hbr
  have aB := hL.header_bounds hbr.header
  have aN := hL.header_bounds hN
  have aP := hL.header_bounds hP
  have hnx := next_eq s.m b
  have hpb := ht.prev_bound (x := b) (by simp)
  obtain ⟨-, hnp, -, -⟩ := ht.around
  have hnpe := next_eq s.m (prev s.m b)
  have hre : ∀ c, Real (L ++ ⟨base, len, l ++ (b + offs.toNat) :: r⟩ :: R) c ↔
      c = b + offs.toNat ∨ (Real (L ++ ⟨base, len, l ++ b :: r⟩ :: R) c ∧ c ≠ b) := fun c => by
    rw [real_insert, hL.real_erase]
  have hcc : ∀ d, Header (L ++ ⟨base, len, l ++ b :: r⟩ :: R) d → d ≠ b → d ≠ b + offs.toNat :=
    fun d hd hne e => by have := hL.clear hbr hd; dsimp only [Addr] at *; omega
  generalize hcd : b + offs.toNat = c at *
  have hfld : ∀ d, Header (L ++ ⟨base, len, l ++ b :: r⟩ :: R) d → d ≠ b → d ≠ prev s.m b →
      size m' d = size s.m d ∧ used m' d = used s.m d ∧ next m' d = next s.m d := by
    intro d hd hne hnp
    have aD := hL.header_bounds hd
    have hdc := hcc d hd hne
    exact hdr_of_rd.2 (fr _ (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
      (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega))
  have hpay : ∀ d, Real (L ++ ⟨base, len, l ++ b :: r⟩ :: R) d → d ≠ b → ∀ w, d + 16 ≤ w →
      w < d + 16 + (size s.m d).toNat → rd m' w = rd s.m w := by
    intro d hd hne w h1 h2
    have c1 := hL.clear hd hN
    have c2 := hL.real_apart hd hbr hne
    have c3 := hL.clear hd hP
    exact fr w (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
      (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
  have hps : prev s.m b ∉ held s xs [] := fun hm => by
    rcases hp with hp | hp
    · rw [(h.free_stored hm).2] at hp; cases hp
    · exact ((h.hand_iff _).1 hp).2.2 hm
  have hbs := ((h.hand_iff b).1 hb).2.2
  have hus : ∀ d, Header (L ++ ⟨base, len, l ++ b :: r⟩ :: R) d → d ≠ b →
      used m' d = used s.m d := fun d hd hne => by
    by_cases e : d = prev s.m b
    · rw [e]; exact hup
    · exact (hfld d hd hne e).2.1
  have hcs : ∀ d, d ∈ held s xs hand → d ≠ b → d ≠ c := fun d hd hne =>
    hcc d (h.free hd).1.header hne
  have hnh := (List.nodup_append.1 h.once).2.1
  have hNb : next s.m b ≠ b := by dsimp only [Addr] at *; omega
  refine ⟨_, hrun, h.relayout hL' (h.counted.edit rfl) rfl rfl (fun w hw => ?_) (fun d hd => ?_)
    (fun d => ?_) (List.nodup_cons.2 ⟨fun hm => ?_, hnh.erase _⟩) fun d hd h1 h2 => ?_,
    ⟨hzc, ?_, hus _ hN hNb⟩,
    fun w h1 h2 h3 h4 => fr w h3 h4 (Nat.ne_of_lt h2) (by dsimp only [Addr] at *; omega), rfl,
    ?_, ?_, fun e => ?_, fronts_edit fun h => ?_⟩
  · exact fr w (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
      (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
  · have hdr := (h.free_stored hd).1
    have hne : d ≠ b := fun e => hbs (e ▸ hd)
    have hnp : d ≠ prev s.m b := fun e => hps (e ▸ hd)
    have aD := hL.header_bounds hdr.header
    refine ⟨(hre d).2 (.inr ⟨hdr, hne⟩), fun w h1 h2 => ?_⟩
    by_cases hw : w < d + 16
    · have c1 := hL.real_apart hdr hbr hne
      have c2 := hL.clear hdr hN
      exact fr w (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
        (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
    · exact hpay d hdr hne w (by dsimp only [Addr] at *; omega) h2
  · rw [List.mem_cons, hre, hnh.mem_erase_iff]
    by_cases e : d = c
    · rw [e]
      refine ⟨fun _ => ⟨.inl rfl, huc, fun hm => ?_⟩, fun _ => .inl rfl⟩
      exact hcs c (held_of_stored hm) (fun e => hbs (e ▸ hm)) rfl
    · rw [h.hand_iff d]
      simp only [e, false_or]
      constructor
      · rintro ⟨hne, hd, hu, hs⟩
        exact ⟨⟨hd, hne⟩, (hus d hd.header hne).trans hu, hs⟩
      · rintro ⟨⟨hd, hne⟩, hu, hs⟩
        exact ⟨hne, hd, (hus d hd.header hne).symm.trans hu, hs⟩
  · obtain ⟨hne, hm⟩ := hnh.mem_erase_iff.1 hm
    exact hcs c (List.mem_append_right _ hm) hne rfl
  · change used m' d = false at h1
    change used m' (next m' d) = false at h2
    show d ∈ c :: hand.erase b ∨ next m' d ∈ c :: hand.erase b
    rcases (hre d).1 hd with e | ⟨hd, hne⟩
    · exact .inl (by simp [e])
    by_cases e : d = prev s.m b
    · refine .inr ?_
      have : next m' d = c := by rw [e, next_eq]; dsimp only [Addr] at *; omega
      rw [this]; simp
    · have hnb : next s.m d ≠ b := fun e' => e (by
        obtain ⟨a, ha, hda⟩ := hd
        obtain ⟨l', r', e''⟩ := List.append_of_mem hda
        have hta := hL.tiled a ha
        rw [e''] at hta
        obtain ⟨-, -, this, -⟩ := hta.around
        rw [e'] at this; exact this.symm)
      rw [(hfld d hd.header hne e).2.2] at h2 ⊢
      rw [hus _ (hL.next_header hd) hnb] at h2
      rw [hus _ hd.header hne] at h1
      exact (h.coalesced d hd h1 h2).imp
        (fun hm => List.mem_cons_of_mem _ ((List.mem_erase_of_ne hne).2 hm))
        (fun hm => List.mem_cons_of_mem _ ((List.mem_erase_of_ne hnb).2 hm))
  · show next m' c = _
    rw [next_eq]; dsimp only [Addr] at *; omega
  · intro d hd hu _
    have hne : d ≠ b := fun e => by rw [e, hub] at hu; cases hu
    refine ⟨(hre d).2 (.inr ⟨hd, hne⟩), (hus d hd.header hne).trans hu, ?_, hpay d hd hne⟩
    by_cases e : d = prev s.m b
    · rw [e]; show _ ≤ (size m' _).toNat; omega
    · exact Nat.le_of_eq (congrArg BitVec.toNat (hfld d hd.header hne e).1).symm
  · intro d hd hu
    change used m' d = true at hu
    rcases (hre d).1 hd with e | ⟨hd, hne⟩
    · rw [e, huc] at hu; cases hu
    · exact .inr ⟨hd, (hus d hd.header hne).symm.trans hu⟩
  · rw [show mapped (s.log ++ [.shift b offs]) = mapped s.log from mapped_snoc _ _, ← e]
    exact span_edit
  · obtain ⟨d, hd, hn⟩ := h
    cases l with
    | nil => exact ⟨c, rfl, hfr (Option.some.inj hd ▸ hn)⟩
    | cons x l => exact ⟨d, hd, hn⟩

/-! ## `merge` -/

/-- **`merge` joins two consecutive blocks**: `merge_inv`, read on the list `p`, `t`, with what it
does to the used blocks. `t` is in no store (used, or in hand), and so is `p`. Afterwards `p` covers
both, keeps its flag, and no word of either payload nor any other size has changed. A used `t` is
used no more, which `out` must say. -/
theorem join_inv {s : State σ} {L R : List Arena} {base len p t : Addr} {l r xs hand : List Addr}
    {out : Option Addr} (h : Inv s (L ++ ⟨base, len, l ++ p :: t :: r⟩ :: R) xs hand)
    (ht : used s.m t = true ∨ t ∈ hand) (hp : used s.m p = true ∨ p ∈ hand)
    (ho : used s.m t = true → out = some t) :
    ∃ s', merge t s = some ((), s') ∧
      Inv s' (L ++ ⟨base, len, l ++ p :: r⟩ :: R) xs (hand.erase t) ∧
      (next s'.m p = next s.m t ∧ used s'.m p = used s.m p ∧
        (size s'.m p).toNat = (size s.m p).toNat + 16 + (size s.m t).toNat ∧
        prev s'.m p = prev s.m p ∧ used s'.m (prev s.m p) = used s.m (prev s.m p) ∧
        used s'.m (next s.m t) = used s.m (next s.m t)) ∧
      (∀ b, Real (L ++ ⟨base, len, l ++ p :: t :: r⟩ :: R) b → ∀ w, b + 16 ≤ w →
        w < b + 16 + (size s.m b).toNat → rd s'.m w = rd s.m w) ∧
      (∀ c, Header (L ++ ⟨base, len, l ++ p :: t :: r⟩ :: R) c → c ≠ p →
        size s'.m c = size s.m c) ∧
      s'.indexed = s.indexed ∧ s'.mr = s.mr ∧
      Evolves s (L ++ ⟨base, len, l ++ p :: t :: r⟩ :: R) s'
        (L ++ ⟨base, len, l ++ p :: r⟩ :: R) out none := by
  have hL := h.layout
  have hT : Tiled s.m base len (l ++ p :: t :: r) := hL.tiled ⟨base, len, _⟩ (by simp)
  obtain ⟨-, -, hpp, B, hB⟩ := hT.around
  have hnp : next s.m p = t := (List.cons.inj hB).1.symm
  rw [hnp] at hpp
  have e : l ++ p :: t :: r = (l ++ [p]) ++ t :: r := by simp
  have e' : l ++ p :: r = (l ++ [p]) ++ r := by simp
  have hpr : Real (L ++ ⟨base, len, l ++ p :: t :: r⟩ :: R) p := real_mid.2 (.inl (by simp))
  have htr : Real (L ++ ⟨base, len, l ++ p :: t :: r⟩ :: R) t := real_mid.2 (.inl (by simp))
  have hre : ∀ c, Real (L ++ ⟨base, len, l ++ p :: r⟩ :: R) c ↔
      Real (L ++ ⟨base, len, l ++ p :: t :: r⟩ :: R) c ∧ c ≠ t := fun c => by
    rw [e']; rw [e] at hL ⊢; exact hL.real_erase c
  obtain ⟨m', run, hI, ⟨hn, hu⟩, hk, hw⟩ := merge_inv (e ▸ h) ht (by rw [hpp]; exact hp)
  rw [← e] at hk hw
  rw [← e'] at hI
  rw [hpp] at hn hu
  have n1 := next_eq s.m p
  have n2 := next_eq s.m t
  have n3 := next_eq m' p
  have hz : (size m' p).toNat = (size s.m p).toNat + 16 + (size s.m t).toNat := by
    rw [hn, n2] at n3; rw [hnp] at n1; dsimp only [Addr] at *; omega
  refine ⟨_, run, hI, ⟨hn, hu, hz, (hk p hpr.header).prev ?_, (hk _ (hL.prev_header hpr)).used,
    (hk _ (hL.next_header htr)).used⟩, hw, fun c hc hcp => (hk c hc).size (by rw [hpp]; exact hcp),
    rfl, rfl, ?_, ?_, fun hm => ?_, fronts_edit fun h => h.head head_mid⟩
  · rw [n2]; rw [hnp] at n1; dsimp only [Addr] at *; omega
  · intro d hd hdu hdo
    have hne : d ≠ t := fun e => hdo (by rw [e]; exact ho (e ▸ hdu))
    refine ⟨(hre d).2 ⟨hd, hne⟩, (hk d hd.header).used.trans hdu, ?_, hw d hd⟩
    by_cases hdp : d = p
    · rw [hdp]; show _ ≤ (size m' p).toNat; omega
    · exact Nat.le_of_eq (congrArg BitVec.toNat
        ((hk d hd.header).size (by rw [hpp]; exact hdp))).symm
  · intro d hd hdu
    have hd := ((hre d).1 hd).1
    exact .inr ⟨hd, (hk d hd.header).used.symm.trans hdu⟩
  · rw [show mapped (s.log ++ [.merge t]) = mapped s.log from mapped_snoc _ _, ← hm]
    exact span_edit

/-! ## `grow` -/

/-- **What the OS may answer** to a request for `bytes`, given the regions mapped so far
(`docs/memory-layer.md`, §2): a page other than the first, a region that ends below `2^63` and
overlaps none of them. -/
structure OsAnswer (base bytes : Nat) (regions : List (Nat × Nat)) : Prop where
  page : 65536 ≤ base ∧ base % 65536 = 0
  high : base + bytes < 2 ^ 63
  apart : ∀ x ∈ regions, ArenaDisjoint (base, bytes) x

/-- **`grow` keeps the invariant**: the new arena's one block, of at least `sz` bytes, between two
used fences, is in hand. Under `grow_spec`'s conditions. -/
theorem grow_inv {s : State σ} {as : List Arena} {xs hand : List Addr} (fuel : Nat) {base : Addr}
    {sz : Usize} (h : Inv s as xs hand) (hsz : sz.toNat ≤ MAX_ALLOCATION.toNat + 16)
    (ho : OsAnswer base (growSize sz).toNat (as.map Arena.span)) :
    ∃ s', grow fuel (some base) sz s = some (some (base + 16), s') ∧
      Inv s' (⟨base, (growSize sz).toNat, [base + 16]⟩ :: as) xs ((base + 16) :: hand) ∧
      sz.toNat ≤ (size s'.m (base + 16)).toNat ∧
      used s'.m (prev s'.m (base + 16)) = true ∧ used s'.m (next s'.m (base + 16)) = true ∧
      s'.indexed = s.indexed ∧
      Evolves s as s' (⟨base, (growSize sz).toNat, [base + 16]⟩ :: as) none none := by
  have hL := h.layout
  obtain ⟨m', hrun, hL', hC', hz, hfit, hun, hfr⟩ := grow_spec fuel hL h.counted hsz ho.page.1
    ho.page.2 ho.high fun a ha => ho.apart _ (List.mem_map_of_mem ha)
  have ht : Tiled m' base (growSize sz).toNat ([] ++ (base + 16) :: []) :=
    hL'.tiled ⟨base, _, _⟩ (by simp)
  obtain ⟨⟨A, hA⟩, -, -, B, hB⟩ := ht.around
  have hP : prev m' (base + 16) = base := by
    cases A with
    | nil => exact (List.cons.inj hA).1.symm
    | cons _ A => have := congrArg List.length hA; simp at this
  have hN : next m' (base + 16) = endFence base (growSize sz).toNat := (List.cons.inj hB).1.symm
  have hins : ∀ {c w : Addr}, Header as c → c ≤ w →
      (w < c + 16 ∨ (Real as c ∧ w < c + 16 + (size s.m c).toNat)) → rd m' w = rd s.m w := by
    intro c w ⟨a, ha, hc⟩ h1 h2
    have hta := hL.tiled a ha
    have b1 := hta.bounds c hc
    have hd := ho.apart _ (List.mem_map_of_mem ha)
    unfold ArenaDisjoint Arena.span at hd
    refine hfr w ?_
    rcases h2 with h2 | ⟨⟨a', ha', hc'⟩, h2⟩
    · dsimp only [Addr] at *; omega
    · have b2 := (hL.tiled a' ha').bounds c (by simp [hc'])
      have := hL.arena_unique ha ha' (w := c) (by dsimp only [Addr] at *; omega)
        (by dsimp only [Addr] at *; omega)
      subst this
      have b3 := hta.next_bound hc'
      rw [next_eq] at b3
      dsimp only [Addr] at *; omega
  have hfld : ∀ c, Header as c →
      size m' c = size s.m c ∧ used m' c = used s.m c ∧ next m' c = next s.m c := fun c hc =>
    hdr_of_rd.2 (hins hc (by dsimp only [Addr] at *; omega)
      (.inl (by dsimp only [Addr] at *; omega)))
  have hre : ∀ c, Real (⟨base, (growSize sz).toNat, [base + 16]⟩ :: as) c ↔
      c = base + 16 ∨ Real as c := fun c => by unfold Real; simp
  have hnh : ¬ Header as (base + 16) := fun ⟨a, ha, hc⟩ => by
    have b1 := (hL.tiled a ha).bounds _ hc
    have hd := ho.apart _ (List.mem_map_of_mem ha)
    unfold ArenaDisjoint Arena.span at hd
    obtain ⟨-, -, g1, -⟩ := growSize_spec sz hsz
    dsimp only [Addr] at *; omega
  refine ⟨_, hrun, h.relayout hL' hC' rfl rfl
    (fun w hw => hfr w (.inl (by have := ho.page; dsimp only [Addr] at *; omega)))
    (fun c hc => ?_) (fun c => ?_)
    (List.nodup_cons.2 ⟨fun hm => hnh ((h.hand_iff _).1 hm).1.header,
      (List.nodup_append.1 h.once).2.1⟩) fun c hc h1 h2 => ?_,
    hfit, ?_, ?_, rfl, ?_, ?_, fun e => ?_, fun hb a ha => ?_⟩
  · have hcr := (h.free_stored hc).1
    exact ⟨(hre c).2 (.inr hcr), fun w h1 h2 => hins hcr.header
      (by dsimp only [Addr] at *; omega) (.inr ⟨hcr, h2⟩)⟩
  · rw [List.mem_cons, hre]
    by_cases e : c = base + 16
    · rw [e]
      exact ⟨fun _ => ⟨.inl rfl, hun, fun hm => hnh (h.free_stored hm).1.header⟩, fun _ => .inl rfl⟩
    · rw [h.hand_iff c]
      simp only [e, false_or]
      exact and_congr_right fun hc => by rw [(hfld c hc.header).2.1]
  · change used m' c = false at h1
    change used m' (next m' c) = false at h2
    show c ∈ (base + 16) :: hand ∨ next m' c ∈ (base + 16) :: hand
    rcases (hre c).1 hc with e | hc
    · exact .inl (by simp [e])
    · have f := hfld c hc.header
      rw [f.2.2] at h2 ⊢
      rw [(hfld _ (hL.next_header hc)).2.1] at h2
      rw [f.2.1] at h1
      exact (h.coalesced c hc h1 h2).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
  · show used m' (prev m' (base + 16)) = true
    rw [hP]; exact ht.front.2.1
  · show used m' (next m' (base + 16)) = true
    rw [hN]; exact ht.back.1
  · intro c hc hu _
    have f := hfld c hc.header
    exact ⟨(hre c).2 (.inr hc), f.2.1.trans hu, Nat.le_of_eq (congrArg BitVec.toNat f.1).symm,
      fun w h1 h2 => hins hc.header (by dsimp only [Addr] at *; omega) (.inr ⟨hc, h2⟩)⟩
  · intro c hc hu
    change used m' c = true at hu
    rcases (hre c).1 hc with e | hc
    · rw [e, hun] at hu; cases hu
    · exact .inr ⟨hc, (hfld c hc.header).2.1.symm.trans hu⟩
  · show _ = mapped (s.log ++ [.map base (growSize sz)])
    rw [mapped_snoc, ← e]; rfl
  · rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, rfl, .inl rfl⟩
    · exact hb a ha

/-! ## The program's write -/

/-- **A program that writes inside a used block's payload does not disturb `tree.rs`**: the
invariant holds after it, no header changes, and no other used block's word. That the block is
real and that it is used are both needed (`write_inv_needs_real`, `write_inv_needs_used`). -/
theorem write_inv {s : State σ} {as : List Arena} {xs hand : List Addr} {a b : Addr} {v : Word}
    (h : Inv s as xs hand) (hr : Real as b) (hu : used s.m b = true) (h1 : b + 16 ≤ a)
    (h2 : a < b + 16 + (size s.m b).toNat) :
    ∃ s', write a v s = some ((), s') ∧ Inv s' as xs hand ∧ KeepsHeaders s.m s'.m as ∧
      rd s'.m a = v ∧ (∀ w, w ≠ a → rd s'.m w = rd s.m w) ∧ s'.indexed = s.indexed ∧
      Evolves s as s' as (some b) none := by
  have hL := h.layout
  have hB := hL.header_bounds hr.header
  have fr : ∀ w, w ≠ a → rd (wr s.m a v) w = rd s.m w := fun w hw => rd_wr_of_ne hw
  have hns : b ∉ held s xs [] := fun hm => by rw [(h.free_stored hm).2] at hu; cases hu
  have hp : PayloadsOnly s.m (wr s.m a v) [b] := fun w _ hw => fr w (by
    have := hw b (by simp); dsimp only [Addr] at *; omega)
  have hk := hp.headers hL (by simpa using hr)
  have hpay := hp.payloads hL (by simpa using hr)
  refine ⟨_, rfl, h.relayout (hL.frame_headers hk) h.counted rfl rfl
    (fun w hw => fr w (by dsimp only [Addr] at *; omega)) (fun c hc => ?_) (fun c => ?_)
    (List.nodup_append.1 h.once).2.1 (h.coalesced.congr hL hk), hk, LawfulWordMem.rd_wr_self _ _ _,
    fr, rfl, fun c hc hcu ho => ?_, fun c hc hcu => .inr ⟨hc, (hk.fields hc.header).used ▸ hcu⟩, id,
    id⟩
  · obtain ⟨hcr, -⟩ := h.free_stored hc
    have hne : c ≠ b := fun e => hns (e ▸ hc)
    have h3 := hL.real_apart hcr hr hne
    exact ⟨hcr, fun w h4 h5 => fr w (by dsimp only [Addr] at *; omega)⟩
  · rw [h.hand_iff c]
    exact and_congr_right fun hc => by rw [(hk.fields hc.header).used]
  · have f := hk.fields hc.header
    exact ⟨hc, f.used.trans hcu, Nat.le_of_eq (congrArg BitVec.toNat f.size).symm,
      hpay c hc fun hm => ho (by rw [List.mem_singleton.1 hm])⟩

/-! ## A write outside everything that is mapped -/

omit [LawfulWordMem σ] in
/-- **What is outside the sentinels and the arenas does not matter**: a memory that agrees on their
words keeps the invariant, and every allocation with its data. -/
theorem Inv.elsewhere {s : State σ} {m' : σ} {as : List Arena} {xs hand : List Addr}
    (h : Inv s as xs hand) (h64 : ∀ w, w < 64 → rd m' w = rd s.m w)
    (hm : ∀ a ∈ as, ∀ w, a.base ≤ w → w < a.base + a.len → rd m' w = rd s.m w) :
    Inv { s with m := m' } as xs hand ∧ Evolves s as { s with m := m' } as none none := by
  have hL := h.layout
  have hk : KeepsHeaders s.m m' as := fun c ⟨a, ha, hc⟩ => by
    have := (hL.tiled a ha).bounds c hc
    refine ⟨hm a ha c ?_ ?_, hm a ha (c + 8) ?_ ?_⟩ <;> (dsimp only [Addr] at *; omega)
  have hpay : ∀ c, Real as c → ∀ w, c ≤ w → w < c + 16 + (size s.m c).toNat →
      rd m' w = rd s.m w := fun c ⟨a, ha, hc⟩ w h1 h2 => by
    have h3 := (hL.tiled a ha).next_bound hc
    have h4 := (hL.tiled a ha).bounds c (by simp [hc])
    rw [next_eq] at h3
    exact hm a ha w (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
  refine ⟨h.relayout (hL.frame_headers hk) h.counted rfl rfl h64 (fun c hc => ?_) (fun c => ?_)
    (List.nodup_append.1 h.once).2.1 (h.coalesced.congr hL hk), .of_keeps (ps := []) hk
    (fun c hc _ w h1 h2 => hpay c hc w (by dsimp only [Addr] at *; omega) h2) (by simp) rfl⟩
  · have hc := (h.free_stored hc).1
    exact ⟨hc, fun w h1 h2 => hpay c hc w (by dsimp only [Addr] at *; omega) h2⟩
  · rw [h.hand_iff c]
    exact and_congr_right fun hc => by rw [(hk.fields hc.header).used]

/-! ## A copy into a block -/

omit [LawfulWordMem σ] in
/-- One more word. -/
theorem copyWords_succ (m : σ) (dst src n : Nat) : copyWords m dst src (n + 1) =
    wr (copyWords m dst src n) (dst + 8 * n) (rd (copyWords m dst src n) (src + 8 * n)) := by
  unfold copyWords; rw [List.range_succ, List.foldl_append]; rfl

/-- A copy changes no word but those it writes, whatever the order of the ranges. -/
theorem copyWords_frame (m : σ) {dst src n w : Nat} (hw : ∀ i, i < n → w ≠ dst + 8 * i) :
    rd (copyWords m dst src n) w = rd m w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copyWords_succ, rd_wr_of_ne (hw n (Nat.lt_succ_self n))]
    exact ih fun i hi => hw i (Nat.lt_succ_of_lt hi)

/-- **What a copy of `n` words brings**: the words of the source, as they were before it, if it goes
down, or between ranges that do not overlap. That order of the ranges is needed
(`copyWords_rd_needs_order`). -/
theorem copyWords_rd (m : σ) {dst src n : Nat} (h : dst ≤ src ∨ src + 8 * n ≤ dst) {i : Nat}
    (hi : i < n) : rd (copyWords m dst src n) (dst + 8 * i) = rd m (src + 8 * i) := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    rw [copyWords_succ]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e | rfl
    · have hne : dst + 8 * i ≠ dst + 8 * n := by omega
      rw [rd_wr_of_ne hne, ih (by omega) e]
    · rw [LawfulWordMem.rd_wr_self]
      exact copyWords_frame m fun j hj => by omega

/-- **A copy into a used block's payload does not disturb `tree.rs`**, whatever the source: each of
its writes is one that `write_inv` allows. -/
theorem copyWords_inv {s : State σ} {as : List Arena} {xs hand : List Addr} {b : Addr}
    {dst src n : Nat} (h : Inv s as xs hand) (hr : Real as b) (hu : used s.m b = true)
    (h1 : b + 16 ≤ dst) (h2 : dst + 8 * n ≤ b + 16 + (size s.m b).toNat) :
    Inv { s with m := copyWords s.m dst src n } as xs hand ∧
      KeepsHeaders s.m (copyWords s.m dst src n) as ∧
      Evolves s as { s with m := copyWords s.m dst src n } as (some b) none := by
  induction n with
  | zero =>
    exact ⟨h, fun _ _ => ⟨rfl, rfl⟩, fun c hc hcu _ => ⟨hc, hcu, Nat.le_refl _, fun _ _ _ => rfl⟩,
      fun c hc hcu => .inr ⟨hc, hcu⟩, id, id⟩
  | succ n ih =>
    obtain ⟨hI, hk, hE⟩ := ih (by omega)
    have f := hk.fields hr.header
    obtain ⟨s', e, hI', hk', -, -, -, hE'⟩ := write_inv (a := dst + 8 * n)
      (v := rd (copyWords s.m dst src n) (src + 8 * n)) hI hr (f.used.trans hu)
      (by dsimp only [Addr] at *; omega)
      (by show _ < b + 16 + (size (copyWords s.m dst src n) b).toNat
          rw [f.size]; dsimp only [Addr] at *; omega)
    have e' := (congrArg Prod.snd (Option.some.inj e)).symm
    subst e'
    rw [copyWords_succ]
    refine ⟨hI', fun c hc => ⟨(hk' c hc).1.trans (hk c hc).1, (hk' c hc).2.trans (hk c hc).2⟩,
      hE.comp hE' (fun c _ _ hne => ⟨hne, hne⟩) fun c _ _ hc => ?_⟩
    rcases hc with hc | hc <;> cases hc

/-! ## Each condition is needed

The conditions on sizes and offsets are those of `splitBlock_tiled` and `shiftBlock_tiled`, whose
`_needs_` theorems are in `Mem/Tiled.lean`. `grow_inv`'s are `grow_spec`'s: `Mem/Layout.lean` shows
its size and its disjoint answer needed, and says why the answer's page and bound have none. Below
are the conditions on the stores, and on the order of a copy. `copyWords_inv`'s conditions are
`write_inv`'s, for each word. -/

/-- Words for `copyWords_rd_needs_order`: 1 at address 0, 2 at address 8. -/
private noncomputable def cexWords : Mem := fun a => if a = 0 then 1 else if a = 8 then 2 else 0

/-- **`copyWords_rd` needs the order of the ranges**: copying two words one word up, the first write
overwrites the second word before it is read. -/
theorem copyWords_rd_needs_order :
    ¬ ((8 : Nat) ≤ 0 ∨ 0 + 8 * 2 ≤ 8) ∧
      rd (copyWords cexWords 8 0 2) (8 + 8 * 1) ≠ rd cexWords (0 + 8 * 1) :=
  ⟨by decide, by decide +kernel⟩

/-- `split_inv_needs_unstored`'s state before its one `attach`: 65552 (size 304), free and cached;
the rest used. -/
private noncomputable def cexBig : State Mem :=
  { cexCut [304] [65872] with mr := some 65552 }

/-- `split_inv_needs_unstored`'s state: as `cexBig`, with 65552 moved to the tree. -/
private noncomputable def cexTreed : State Mem :=
  match attach 1 none cexBig with
  | some (_, s) => s
  | none => State.empty

/-- **`split_inv` needs the block in no store.** Cutting 65552, which is in the tree, leaves it
there with 48 bytes, where `detach` would look for it in the list. (The list and the cache also take
blocks of 48 bytes: it is the tree that a smaller size leaves.) -/
theorem split_inv_needs_unstored :
    (∃ xs, Inv cexTreed [⟨65536, 65536, [65552, 65872]⟩] xs []) ∧
    ¬ (used cexTreed.m 65552 = true ∨ 65552 ∈ ([] : List Addr)) ∧
    (48 : Usize).toNat % 16 = 0 ∧ 48 ≤ (48 : Usize).toNat ∧
    (48 : Usize).toNat + 56 ≤ (size cexTreed.m 65552).toNat ∧
    ∃ s', split 65552 48 cexTreed = some ((), s') ∧
      ¬ ∃ xs, Inv s' [⟨65536, 65536, [65552, 65616, 65872]⟩] xs [65616] := by
  have h : Inv cexBig [⟨65536, 65536, [65552, 65872]⟩] [] [] := Checks.inv (by decide +kernel)
  obtain ⟨s', xs, hrun, hI, -⟩ := attach_spec (bl := none) (fuel := 1) h h.coalesced
    (by decide +kernel)
  have e : cexTreed = s' := by unfold cexTreed; rw [hrun]
  refine ⟨⟨xs, e ▸ hI⟩, by decide +kernel, by decide, by decide, by decide +kernel, _, rfl,
    fun ⟨xs, hI⟩ => ?_⟩
  exact absurd (hI.large 65568 (by decide +kernel)) (by decide +kernel)

/-- `shift_inv_needs_prev`'s state: 65552 (size 240), free and listed; 65808 (size 96), free; the
rest used. -/
private noncomputable def cexBefore : State Mem := cexPush (cexCut [240, 96] [65920]) 65552

/-- **`shift_inv` needs the block before in no store.** Shifting 65808 by 32 lengthens 65552, which
is in the list, to 272 bytes: above `MAX_SMALL_ALLOCATION` and still in the list. -/
theorem shift_inv_needs_prev :
    Inv cexBefore [⟨65536, 65536, [65552, 65808, 65920]⟩] [65568] [65808] ∧
    ¬ (used cexBefore.m (prev cexBefore.m 65808) = true ∨
      prev cexBefore.m 65808 ∈ [(65808 : Addr)]) ∧
    (32 : Usize).toNat % 16 = 0 ∧ (32 : Usize).toNat + 48 ≤ (size cexBefore.m 65808).toNat ∧
    (Near 65536 65808 → Near 65536 (65808 + (32 : Usize).toNat)) ∧
    ∃ s', shift 65808 32 cexBefore = some (65840, s') ∧
      ¬ ∃ xs, Inv s' [⟨65536, 65536, [65552, 65840, 65920]⟩] xs [65840] := by
  refine ⟨Checks.inv (by decide +kernel), by decide +kernel, by decide, by decide +kernel,
    fun h => absurd h (by unfold Near; decide), _, rfl, fun ⟨xs, hI⟩ => ?_⟩
  have hm := hI.list.last_mem (by decide +kernel) (by decide +kernel)
  exact absurd (hI.small _ hm) (by decide +kernel)

/-- The state of `shift_inv_needs_hand`, `setUsed_inv_needs_hand` and `setUnused_inv_needs_used`:
65808 (size 96), free and listed; the rest used. -/
private noncomputable def cexInList : State Mem :=
  cexPush (cexCut [240, 96] [65552, 65920]) 65808

/-- `cexInList` satisfies the invariant, with nothing in hand. -/
private theorem cexInList_inv :
    Inv cexInList [⟨65536, 65536, [65552, 65808, 65920]⟩] [65824] [] :=
  Checks.inv (by decide +kernel)

/-- **`shift_inv` needs the block in hand.** Shifting 65808, which is in the list, leaves in the
list a node that is no block's any more. -/
theorem shift_inv_needs_hand :
    Inv cexInList [⟨65536, 65536, [65552, 65808, 65920]⟩] [65824] [] ∧
    (65808 : Addr) ∉ ([] : List Addr) ∧ used cexInList.m (prev cexInList.m 65808) = true ∧
    (32 : Usize).toNat % 16 = 0 ∧ (32 : Usize).toNat + 48 ≤ (size cexInList.m 65808).toNat ∧
    (Near 65536 65808 → Near 65536 (65808 + (32 : Usize).toNat)) ∧
    ∃ s', shift 65808 32 cexInList = some (65840, s') ∧
      ¬ ∃ xs, Inv s' [⟨65536, 65536, [65552, 65840, 65920]⟩] xs [65840] := by
  refine ⟨cexInList_inv, by simp, by decide +kernel, by decide, by decide +kernel,
    fun h => absurd h (by unfold Near; decide), _, rfl, fun ⟨xs, hI⟩ => ?_⟩
  have hm := hI.list.last_mem (by decide +kernel) (by decide +kernel)
  exact absurd (real_iff.1 (hI.free_stored (hI.listed_block hm).2).1) (by decide +kernel)

/-- `shift_inv_needs_near`'s state: 65552 (size 240), the first block of its arena, free; the rest
used. -/
private noncomputable def cexFirst : State Mem := cexCut [240] [65808]

/-- **`shift_inv`'s last clause needs its last condition.** Shifting 65552, the first block of the
arena at 65536, by 16 bytes leaves it 32 bytes after the base, where no first block should be. -/
theorem shift_inv_needs_near :
    Inv cexFirst [⟨65536, 65536, [65552, 65808]⟩] [] [65552] ∧
    (65552 : Addr) ∈ [65552] ∧ used cexFirst.m (prev cexFirst.m 65552) = true ∧
    (16 : Usize).toNat % 16 = 0 ∧ (16 : Usize).toNat + 48 ≤ (size cexFirst.m 65552).toNat ∧
    ¬ (Near 65536 65552 → Near 65536 (65552 + (16 : Usize).toNat)) ∧
    ∃ s', shift 65552 16 cexFirst = some (65568, s') ∧
      ¬ Evolves cexFirst [⟨65536, 65536, [65552, 65808]⟩] s'
        [⟨65536, 65536, [65568, 65808]⟩] none none := by
  refine ⟨Checks.inv (by decide +kernel), by simp, by decide +kernel, by decide, by decide +kernel,
    by unfold Near; decide, _, rfl, fun h => ?_⟩
  obtain ⟨b, hb, hn⟩ := h.fronts (fun a ha => by
    rw [List.mem_singleton.1 ha]; exact ⟨_, rfl, .inl rfl⟩) _ (List.mem_singleton.2 rfl)
  rw [← Option.some.inj hb] at hn
  exact absurd hn (by unfold Near; decide)

/-- **`setUsed_inv` needs the block in hand.** `set_used` on 65808, which is in the list, leaves a
used block there. -/
theorem setUsed_inv_needs_hand :
    Inv cexInList [⟨65536, 65536, [65552, 65808, 65920]⟩] [65824] [] ∧
    (¬ ∃ xs, Inv cexInList [⟨65536, 65536, [65552, 65808, 65920]⟩] xs [65808]) ∧
    ¬ ∃ xs, Inv { cexInList with m := setUsed cexInList.m 65808 }
      [⟨65536, 65536, [65552, 65808, 65920]⟩] xs [] := by
  refine ⟨cexInList_inv, fun ⟨xs, hI⟩ => ?_, fun ⟨xs, hI⟩ => ?_⟩
  · have hm := hI.list.last_mem (by decide +kernel) (by decide +kernel)
    exact (hI.distinct.2.2 65808 (by simp)).2.2
      (List.mem_map.2 ⟨_, hm, by decide +kernel⟩)
  · have hm := hI.list.last_mem (by decide +kernel) (by decide +kernel)
    exact absurd (hI.free_stored (hI.listed_block hm).2).2 (by decide +kernel)

/-- **`setUnused_inv` needs the block used.** On 65808, free and in the list, `set_unused` changes
nothing, and the block cannot be in hand as well. This is the first step of a second `free` of the
same pointer. -/
theorem setUnused_inv_needs_used :
    Inv cexInList [⟨65536, 65536, [65552, 65808, 65920]⟩] [65824] [] ∧
    Real [⟨65536, 65536, [65552, 65808, 65920]⟩] 65808 ∧ used cexInList.m 65808 = false ∧
    ¬ ∃ xs, Inv { cexInList with m := setUnused cexInList.m 65808 }
      [⟨65536, 65536, [65552, 65808, 65920]⟩] xs [65808] := by
  refine ⟨cexInList_inv, real_iff.2 (by decide +kernel), by decide +kernel, fun ⟨xs, hI⟩ => ?_⟩
  have hm := hI.list.last_mem (by decide +kernel) (by decide +kernel)
  exact (hI.distinct.2.2 65808 (by simp)).2.2 (List.mem_map.2 ⟨_, hm, by decide +kernel⟩)

/-- **`setUnused_inv` needs a real block.** The front fence, 65536, is a used header but no block:
once unused, it is in no arena's list, so no list gives the invariant with it in hand. -/
theorem setUnused_inv_needs_real :
    Inv cexInList [⟨65536, 65536, [65552, 65808, 65920]⟩] [65824] [] ∧
    ¬ Real [⟨65536, 65536, [65552, 65808, 65920]⟩] 65536 ∧ used cexInList.m 65536 = true ∧
    ¬ ∃ xs, Inv { cexInList with m := setUnused cexInList.m 65536 }
      [⟨65536, 65536, [65552, 65808, 65920]⟩] xs [65536] :=
  ⟨cexInList_inv, fun h => absurd (real_iff.1 h) (by decide +kernel), by decide +kernel,
    fun ⟨_, h⟩ => absurd (real_iff.1 (h.free (b := 65536) (by simp [held])).1) (by decide +kernel)⟩

/-- A list whose one element must be 65824 is `[65824]`. For the two theorems below. -/
private theorem eq_single {s : State Mem} {xs : List Addr}
    (h : Inv s [⟨65536, 65536, [65552, 65808, 65920]⟩] xs [])
    (h1 : used s.m 65552 = true) (h2 : used s.m 65920 = true) (h3 : 65824 ∈ xs) :
    xs = [65824] := by
  have hall : ∀ x ∈ xs, x = 65824 := fun x hx => by
    obtain ⟨e, hs⟩ := h.listed_block hx
    obtain ⟨hr, hu⟩ := h.free_stored hs
    have := real_iff.1 hr
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at this
    rcases this with e' | e' | e' <;> rw [e'] at hu e
    · rw [h1] at hu; cases hu
    · exact e.symm
    · rw [h2] at hu; cases hu
  have hn : xs.Nodup := by
    have := h.once
    unfold held at this
    exact (List.pairwise_map.1 (List.nodup_append.1 (List.nodup_append.1 this).1).2.1).imp
      fun h e => h (congrArg headerOf e)
  cases xs with
  | nil => simp at h3
  | cons x l =>
    cases l with
    | nil => rw [hall x (by simp)]
    | cons y l =>
      rw [hall x (by simp), hall y (by simp)] at hn
      simp at hn

/-- **`write_inv` needs the block used.** Writing in the payload of 65808, which is in the list,
overwrites its link, and no list goes through it any more: a write after `free`. -/
theorem write_inv_needs_used :
    Inv cexInList [⟨65536, 65536, [65552, 65808, 65920]⟩] [65824] [] ∧
    Real [⟨65536, 65536, [65552, 65808, 65920]⟩] 65808 ∧ ¬ used cexInList.m 65808 = true ∧
    65808 + 16 ≤ 65824 ∧ 65824 < 65808 + 16 + (size cexInList.m 65808).toNat ∧
    ∃ s', write 65824 1 cexInList = some ((), s') ∧
      ¬ ∃ xs, Inv s' [⟨65536, 65536, [65552, 65808, 65920]⟩] xs [] := by
  refine ⟨cexInList_inv, real_iff.2 (by decide +kernel), by decide +kernel, by decide,
    by decide +kernel, _, rfl, fun ⟨xs, hI⟩ => ?_⟩
  have hm := hI.list.last_mem (by decide +kernel) (by decide +kernel)
  have e := eq_single hI (by decide +kernel) (by decide +kernel)
    (by rwa [show linkPrev (wr cexInList.m 65824 1) listHead = 65824 by decide +kernel] at hm)
  subst e
  exact absurd hI.list (by decide +kernel)

/-- `write_inv_needs_real`'s state: `cexInList`, after the program wrote, in the payload of the used
block 65552, a word that reads as the header of a used block of 1024 bytes at 65568. -/
private noncomputable def cexFake : State Mem :=
  { cexInList with m := wr cexInList.m 65576 1025 }

/-- **`write_inv` needs a real block.** At 65568, inside a payload, the program's own data reads as
a used block's header; a write in the payload it claims lands in the list, as in
`write_inv_needs_used`. -/
theorem write_inv_needs_real :
    Inv cexFake [⟨65536, 65536, [65552, 65808, 65920]⟩] [65824] [] ∧
    ¬ Real [⟨65536, 65536, [65552, 65808, 65920]⟩] 65568 ∧ used cexFake.m 65568 = true ∧
    65568 + 16 ≤ 65824 ∧ 65824 < 65568 + 16 + (size cexFake.m 65568).toNat ∧
    ∃ s', write 65824 1 cexFake = some ((), s') ∧
      ¬ ∃ xs, Inv s' [⟨65536, 65536, [65552, 65808, 65920]⟩] xs [] := by
  refine ⟨Checks.inv (by decide +kernel), fun h => absurd (real_iff.1 h) (by decide +kernel),
    by decide +kernel, by decide, by decide +kernel, _, rfl, fun ⟨xs, hI⟩ => ?_⟩
  have hm := hI.list.last_mem (by decide +kernel) (by decide +kernel)
  have e := eq_single hI (by decide +kernel) (by decide +kernel)
    (by rwa [show linkPrev (wr cexFake.m 65824 1) listHead = 65824 by decide +kernel] at hm)
  subst e
  exact absurd hI.list (by decide +kernel)

end Oris.Mem
