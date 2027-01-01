-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.FreeTree
import Oris.Mem.Ring

/-!
# The memory layer: the three stores of free blocks

Step 4b of the memory layer (`Lean/docs/memory-layer.md`, §3, theorem 4 of §4, and §15), over
any memory with the two laws: the facts that let the tree, the list and the block headers share one
memory, and the invariant they keep together.

- **Separation.** No header lies inside a real block, in any arena (`Layout.clear`), and two real
  blocks do not overlap (`Layout.real_apart`). So a layout depends on its header words only
  (`Layout.frame_headers`), the list on its nodes' words only (`ListRing.frame`), and the list's
  operations write in nodes only (`pushBack_outside`, `unlinkNode_outside`).
-/

namespace Oris.Mem

open Oris.Arith (ArenaDisjoint)
open Oris.RB.Heap (Addr null exists_concat_of_ne_nil)

variable {σ : Type} [WordMem σ]

/-! ## Separation -/

/-- `b` is a real block of one of the arenas (not a fence). -/
def Real (as : List Arena) (b : Addr) : Prop := ∃ a ∈ as, b ∈ a.blocks

/-- `c` is a header of one of the arenas: a real block's, or a fence's. -/
def Header (as : List Arena) (c : Addr) : Prop :=
  ∃ a ∈ as, c ∈ a.base :: a.blocks ++ [endFence a.base a.len]

/-- A real block is a header. -/
theorem Real.header {as : List Arena} {b : Addr} (h : Real as b) : Header as b :=
  let ⟨a, ha, hb⟩ := h
  ⟨a, ha, by simp [hb]⟩

/-- **The chain around a real block**: its `prev` is the last header before it, its `next` the
first one after it, and each of the two points back to it. -/
theorem Tiled.around {m : σ} {base len b : Addr} {l r : List Addr}
    (h : Tiled m base len (l ++ b :: r)) :
    (∃ A, base :: l = A ++ [prev m b]) ∧ next m (prev m b) = b ∧ prev m (next m b) = b ∧
      ∃ B, r ++ [endFence base len] = next m b :: B := by
  obtain ⟨A, p, hA⟩ := exists_concat_of_ne_nil (List.cons_ne_nil base l)
  obtain ⟨q, B, hB⟩ := exists_head_cons r (endFence base len)
  have hch := h.chain
  rw [chain_around (t := b) hA hB] at hch
  obtain ⟨n1, p1, h2⟩ := hdrLinked_cons_cons.1 ((hdrLinked_append_iff A p _).1 hch).2
  obtain ⟨n2, p2, -⟩ := hdrLinked_cons_cons.1 h2
  subst p1 n2
  exact ⟨⟨A, hA⟩, n1, p2, B, hB⟩

/-- **No header inside a block**: every header of a tiled arena, fences included, is at or before a
real block, or at or after its end. -/
theorem Tiled.clear {m : σ} {base len b c : Addr} {xs : List Addr} (h : Tiled m base len xs)
    (hb : b ∈ xs) (hc : c ∈ base :: xs ++ [endFence base len]) : c ≤ b ∨ next m b ≤ c := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hb
  obtain ⟨-, -, -, B, hB⟩ := h.around
  have hs := h.sorted
  have e : base :: (l ++ b :: r) ++ [endFence base len] =
      (base :: l) ++ b :: (r ++ [endFence base len]) := by simp
  rw [e, hB] at hs hc
  rw [List.pairwise_append] at hs
  rcases List.mem_append.1 hc with hc | hc
  · have := hs.2.2 c hc b List.mem_cons_self
    left; dsimp only [Addr] at *; omega
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact .inl (Nat.le_refl _)
    · right
      rcases List.mem_cons.1 hc with rfl | hc
      · exact Nat.le_refl _
      · have := (List.pairwise_cons.1 (List.pairwise_cons.1 hs.2.1).2).1 c hc
        dsimp only [Addr] at *; omega

/-- Every header is past the first page (so past both sentinels), a multiple of 16, and ends below
`2^63`. -/
theorem Layout.header_bounds {m : σ} {as : List Arena} (h : Layout m as) {c : Addr}
    (hc : Header as c) : 65536 ≤ c ∧ c % 16 = 0 ∧ c + 16 < 2 ^ 63 := by
  obtain ⟨a, ha, hc⟩ := hc
  have h1 := (h.tiled a ha).bounds c hc
  have h2 := (h.tiled a ha).aligned c hc
  have h3 := (h.placed a ha).1
  have h4 := (h.tiled a ha).extent.2
  dsimp only [Addr] at *; omega

/-- **No header inside a block, in any arena**: every header of a layout is at or before a real
block, or at or after its end. -/
theorem Layout.clear {m : σ} {as : List Arena} (h : Layout m as) {b c : Addr} (hb : Real as b)
    (hc : Header as c) : c ≤ b ∨ b + 16 + (size m b).toNat ≤ c := by
  obtain ⟨a, ha, hb⟩ := hb
  obtain ⟨a', ha', hc⟩ := hc
  have hta := h.tiled a ha
  by_cases e : a' = a
  · subst e
    have := hta.clear hb hc
    rwa [next_eq] at this
  · have h1 := hta.bounds b (by simp [hb])
    have h2 := (h.tiled a' ha').bounds c hc
    have h3 := hta.next_bound hb
    rw [next_eq] at h3
    have hpw := List.pairwise_map.1 h.disjoint
    rcases pairwise_mem (fun h => arenaDisjoint_symm h) hpw ha ha' with hd | hd
    · exact absurd hd.symm e
    · unfold ArenaDisjoint Arena.span at hd
      dsimp only [Addr] at *; omega

/-- A real block holds at least 48 bytes and ends below `2^63`. -/
theorem Layout.real_size {m : σ} {as : List Arena} (h : Layout m as) {b : Addr}
    (hb : Real as b) : 48 ≤ (size m b).toNat ∧ b + 16 + (size m b).toNat < 2 ^ 63 := by
  obtain ⟨a, ha, hb⟩ := hb
  have h1 := ((h.tiled a ha).real b hb).1
  have h3 := (h.tiled a ha).next_bound hb
  have h4 := (h.tiled a ha).extent.2
  rw [next_eq] at h3
  exact ⟨h1, by dsimp only [Addr] at *; omega⟩

/-- **Two real blocks do not overlap**, whether they share an arena or not. -/
theorem Layout.real_apart {m : σ} {as : List Arena} (h : Layout m as) {b c : Addr}
    (hb : Real as b) (hc : Real as c) (hne : b ≠ c) :
    b + 16 + (size m b).toNat ≤ c ∨ c + 16 + (size m c).toNat ≤ b := by
  have h1 := h.clear hb hc.header
  have h2 := h.clear hc hb.header
  dsimp only [Addr] at *; omega

/-! ## Frames -/

/-- `m'` has the two words of every header of `m`'s arenas. -/
def KeepsHeaders (m m' : σ) (as : List Arena) : Prop :=
  ∀ c, Header as c → rd m' c = rd m c ∧ rd m' (sfAddr c) = rd m (sfAddr c)

/-- `m'` has every word of the payloads that are used in `m`. -/
def KeepsUsed (m m' : σ) (as : List Arena) : Prop :=
  ∀ b, Real as b → used m b = true → ∀ w, b + 16 ≤ w → w < b + 16 + (size m b).toNat →
    rd m' w = rd m w

/-- **A tiling depends on its header words only**: a memory that agrees on the two words of every
header is tiled by the same list (`Tiled.frame` asks for the whole arena). -/
theorem Tiled.frame_headers {m m' : σ} {base len : Addr} {xs : List Addr}
    (h : Tiled m base len xs)
    (hm : ∀ c ∈ base :: xs ++ [endFence base len],
      rd m' c = rd m c ∧ rd m' (sfAddr c) = rd m (sfAddr c)) : Tiled m' base len xs := by
  have hpv : ∀ c ∈ base :: xs ++ [endFence base len], prev m' c = prev m c :=
    fun c hc => hdr_of_rd.1 (hm c hc).1
  have hsf := fun c hc => hdr_of_rd.2 (hm c hc).2
  have hb : base ∈ base :: xs ++ [endFence base len] := by simp
  have he : endFence base len ∈ base :: xs ++ [endFence base len] := by simp
  refine ⟨h.chain.congr (fun x hx => (hsf x (List.dropLast_subset _ hx)).2.2)
    (fun y hy => hpv y (List.mem_of_mem_tail hy)), h.extent, ?_, ?_, fun x hx => ?_⟩
  · rw [hpv _ hb, (hsf _ hb).1, (hsf _ hb).2.1]; exact h.front
  · rw [(hsf _ he).1, (hsf _ he).2.1]; exact h.back
  · rw [(hsf x (by simp [hx])).1]; exact h.real x hx

/-- **A layout depends on its header words only.** -/
theorem Layout.frame_headers {m m' : σ} {as : List Arena} (h : Layout m as)
    (hk : KeepsHeaders m m' as) : Layout m' as :=
  ⟨fun a ha => (h.tiled a ha).frame_headers fun c hc => hk c ⟨a, ha, hc⟩, h.placed, h.disjoint⟩

/-- **The list's state depends on its own words only**: a memory that agrees on the two words of
the sentinel and of each element holds the same list. -/
theorem ListRing.frame {m m' : σ} {xs : List Addr} (h : ListRing m xs)
    (hm : ∀ x ∈ listHead :: xs, rd m' x = rd m x ∧ rd m' (x + 8) = rd m (x + 8)) :
    ListRing m' xs := by
  have hp : ∀ x ∈ listHead :: xs, linkPrev m' x = linkPrev m x := fun x hx => by
    unfold linkPrev; rw [(hm x hx).1]
  have hn : ∀ x ∈ listHead :: xs, linkNext m' x = linkNext m x := fun x hx => by
    unfold linkNext linkNextAddr; rw [(hm x hx).2]
  refine ⟨h.ring.imp (fun ⟨e, h0⟩ => ⟨e, (hp _ List.mem_cons_self).trans h0⟩) fun hr => ?_,
    h.apart, h.arena⟩
  refine RingLinked.congr hr (fun x hx => hn x ?_) fun x hx => hp x ?_
  · rwa [List.dropLast_concat] at hx
  · simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx ⊢
    exact hx.symm

/-- The sentinel's `prev` is on the ring: the last element, or the sentinel itself. -/
theorem Ring.last_mem {m : σ} {xs : List Addr} (h : Ring m listHead xs) :
    linkPrev m listHead ∈ listHead :: xs := by
  obtain ⟨A, q, hA⟩ := exists_concat_of_ne_nil (List.cons_ne_nil listHead xs)
  rw [(h.prev_head hA).2, hA]; simp

/-- **What `push_back` leaves alone, on a list**: every word outside the two-word nodes of the
sentinel, the new element and the old ones. -/
theorem pushBack_outside [LawfulWordMem σ] {m : σ} {xs : List Addr} {node : Addr}
    (h : ListRing m xs) {w : Addr}
    (hw : ∀ x ∈ listHead :: node :: xs, w < x ∨ x + 16 ≤ w) :
    rd (pushBack m node) w = rd m w := by
  have h1 := hw listHead (by simp)
  have h2 := hw node (by simp)
  have hq := Ring.last_mem (listHeadPtr_ring h)
  have h3 : w < linkPrev (listHeadPtr m) listHead ∨
      linkPrev (listHeadPtr m) listHead + 16 ≤ w := by
    rcases List.mem_cons.1 hq with e | e
    · rw [e]; exact h1
    · exact hw _ (by simp [e])
  apply pushBack_frame <;> (dsimp only [Addr] at *; omega)

/-- **What `unlink_node` leaves alone, on a list**: every word outside the two-word nodes of the
sentinel and the elements. -/
theorem unlinkNode_outside [LawfulWordMem σ] {m : σ} {l₁ l₂ : List Addr} {node : Addr}
    (h : ListRing m (l₁ ++ node :: l₂)) {w : Addr}
    (hw : ∀ x ∈ listHead :: (l₁ ++ node :: l₂), w < x ∨ x + 16 ≤ w) :
    rd (unlinkNode m node) w = rd m w := by
  have hr : Ring m listHead (l₁ ++ node :: l₂) := by
    rcases h.ring with ⟨e, -⟩ | hr
    · simp at e
    · exact hr
  obtain ⟨A, p, hA⟩ := exists_concat_of_ne_nil (List.cons_ne_nil listHead l₁)
  obtain ⟨q, B, hB⟩ := exists_head_cons l₂ listHead
  have e : listHead :: (l₁ ++ node :: l₂) ++ [listHead] = A ++ p :: node :: q :: B := by
    rw [← hB, ← List.singleton_append (x := p), ← List.append_assoc, ← hA]; simp
  unfold Ring at hr
  rw [e, ringLinked_append_iff] at hr
  obtain ⟨-, hp, hr⟩ := ringLinked_cons_cons.1 hr.2
  have hn := (ringLinked_cons_cons.1 hr).1
  have mp : p ∈ listHead :: (l₁ ++ node :: l₂) := by
    have : p ∈ listHead :: l₁ := by rw [hA]; simp
    rcases List.mem_cons.1 this with h | h <;> simp [h]
  have mq : q ∈ listHead :: (l₁ ++ node :: l₂) := by
    have : q ∈ l₂ ++ [listHead] := by rw [hB]; simp
    rcases List.mem_append.1 this with h | h
    · simp [h]
    · simp [List.mem_singleton.1 h]
  have h1 := hw p mp
  have h2 := hw q mq
  apply unlinkNode_frame
  · rw [hn]; dsimp only [Addr] at *; omega
  · rw [hp]; dsimp only [Addr] at *; omega

end Oris.Mem
