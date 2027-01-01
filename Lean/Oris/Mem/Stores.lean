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
- **The invariant** (`Inv`): each free block is in exactly one of four places, the cached block,
  the tree, the list, or *in hand* (`held`), and no two neighbours are both free unless one is in
  hand (`Coalesced`). Blocks in hand are needed in mid-operation: `alloc` attaches the remainder
  of a split while the block it will return is still free. `Tree::new()` satisfies it
  (`inv_empty`), and moving blocks between the places keeps it (`Inv.move`).
- **Theorem 4, `attach`** (`attach_spec`).
- **Theorem 4, `detach`** (`detach_spec`).
- **The specs need the block where they say it is**: `attach_spec_needs_hand` and
  `detach_spec_needs_stored`, in `Mem/Coalesce.lean`, with the checker they share.
-/

namespace Oris.Mem

open Oris.Arith (ArenaDisjoint)
open Oris.RB (InsertKind EraseKind)
open Oris.RB.Heap (Addr null exists_concat_of_ne_nil inOrder mem_inOrder)
open RBTree (RBNode)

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

/-- `m'` has every word of the payloads of the real blocks that are not in `ps`. -/
def KeepsPayloads (m m' : σ) (as : List Arena) (ps : List Addr) : Prop :=
  ∀ b, Real as b → b ∉ ps → ∀ w, b + 16 ≤ w → w < b + 16 + (size m b).toNat → rd m' w = rd m w

/-- `m'` has every word past the sentinels and outside every arena. -/
def KeepsOutside (m m' : σ) (as : List Arena) : Prop :=
  ∀ w, 64 ≤ w → (∀ a ∈ as, w < a.base ∨ a.base + a.len ≤ w) → rd m' w = rd m w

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

/-! ## Neighbours -/

/-- A real block's `next` is a header of its arena. -/
theorem Tiled.next_header {m : σ} {base len b : Addr} {xs : List Addr} (h : Tiled m base len xs)
    (hb : b ∈ xs) : next m b ∈ base :: xs ++ [endFence base len] := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hb
  obtain ⟨-, -, -, B, hB⟩ := h.around
  have : next m b ∈ r ++ [endFence base len] := by rw [hB]; simp
  rcases List.mem_append.1 this with h | h
  · simp [h]
  · simp [List.mem_singleton.1 h]

/-- An unused header is a real block's: both fences are used. -/
theorem Tiled.real_of_unused {m : σ} {base len c : Addr} {xs : List Addr}
    (h : Tiled m base len xs) (hc : c ∈ base :: xs ++ [endFence base len])
    (hu : used m c = false) : c ∈ xs := by
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | hc | rfl
  · rw [h.front.2.1] at hu; cases hu
  · exact hc
  · rw [h.back.1] at hu; cases hu

/-- A real block's `next` is a header. -/
theorem Layout.next_header {m : σ} {as : List Arena} (h : Layout m as) {b : Addr}
    (hb : Real as b) : Header as (next m b) := by
  obtain ⟨a, ha, hb⟩ := hb
  exact ⟨a, ha, (h.tiled a ha).next_header hb⟩

/-- A real block's `prev` is a header. -/
theorem Layout.prev_header {m : σ} {as : List Arena} (h : Layout m as) {b : Addr}
    (hb : Real as b) : Header as (prev m b) := by
  obtain ⟨a, ha, hb⟩ := hb
  have := (h.tiled a ha).bounds b (by simp [hb])
  have h2 := (h.tiled a ha).prev_bound hb
  exact ⟨a, ha, ((h.tiled a ha).prev_header (by simp [hb])
    (by dsimp only [Addr] at *; omega)).1⟩

/-- An unused header is a real block's. -/
theorem Layout.real_of_unused {m : σ} {as : List Arena} (h : Layout m as) {c : Addr}
    (hc : Header as c) (hu : used m c = false) : Real as c :=
  let ⟨a, ha, hc⟩ := hc
  ⟨a, ha, (h.tiled a ha).real_of_unused hc hu⟩

/-! ## The invariant -/

/-- **The free blocks, by their headers**: the cached one, the tree's, the list's, and those *in
hand*, which the running operation holds and no store does (ghost state). -/
def held (s : State σ) (xs hand : List Addr) : List Addr :=
  s.mr.toList ++ s.indexed.map headerOf ++ xs.map headerOf ++ hand

/-- **No two neighbours are both free**, except around a block in hand. -/
def Coalesced (m : σ) (as : List Arena) (hand : List Addr) : Prop :=
  ∀ b, Real as b → used m b = false → used m (next m b) = false → b ∈ hand ∨ next m b ∈ hand

/-- **The invariant of the free blocks.** The arenas `as` are tiled; the tree is a free tree on
`s.indexed`, the list a ring through `xs`; and every unused real block is in exactly one place: the
cache, the tree if its size is above `MAX_SMALL_ALLOCATION`, the list if not, or `hand`. Between
two public operations `hand` is empty (`run_good`). `as`, `xs` and `hand` are ghost state. -/
structure Inv (s : State σ) (as : List Arena) (xs hand : List Addr) : Prop where
  layout : Layout s.m as
  counted : Counted s as
  tree : ∃ t g, FreeTree s.m t g s.indexed
  list : ListRing s.m xs
  stored : ∀ b, b ∈ held s xs hand ↔ Real as b ∧ used s.m b = false
  once : (held s xs hand).Nodup
  large : ∀ n ∈ s.indexed, MAX_SMALL_ALLOCATION < size s.m (headerOf n)
  small : ∀ x ∈ xs, size s.m (headerOf x) ≤ MAX_SMALL_ALLOCATION
  coalesced : Coalesced s.m as hand

/-- The header of a block's payload is the block. -/
theorem headerOf_mem (b : Addr) : headerOf (mem b) = b := by
  rw [mem_eq]; show b + 16 - 16 = b; dsimp only [Addr] at *; omega

/-- The payload of a node's header is the node, past the first page. -/
theorem mem_headerOf {n : Addr} (h : 65536 ≤ n) : mem (headerOf n) = n := by
  rw [mem_eq]; show n - 16 + 16 = n; dsimp only [Addr] at *; omega

/-- A held block is a real block, unused. -/
theorem Inv.free {s : State σ} {as : List Arena} {xs hand : List Addr}
    (h : Inv s as xs hand) {b : Addr} (hb : b ∈ held s xs hand) :
    Real as b ∧ used s.m b = false := (h.stored b).1 hb

omit [WordMem σ] in
/-- The blocks in the stores, `held s xs []`, are held, whatever is in hand. -/
theorem held_of_stored {s : State σ} {xs hand : List Addr} {b : Addr}
    (hb : b ∈ held s xs []) : b ∈ held s xs hand := by
  unfold held at hb ⊢
  rw [List.append_nil] at hb
  exact List.mem_append_left _ hb

omit [WordMem σ] in
/-- How often an address is held: in each of the four places. It proves that two states hold the
same blocks (`List.perm_iff_count`). -/
theorem count_held (s : State σ) (xs hand : List Addr) (a : Addr) :
    (held s xs hand).count a = s.mr.toList.count a + (s.indexed.map headerOf).count a +
      (xs.map headerOf).count a + hand.count a := by
  unfold held; simp only [List.count_append]

/-- A block in a store is a real block, unused. -/
theorem Inv.free_stored {s : State σ} {as : List Arena} {xs hand : List Addr}
    (h : Inv s as xs hand) {b : Addr} (hb : b ∈ held s xs []) :
    Real as b ∧ used s.m b = false := h.free (held_of_stored hb)

/-- A node of the tree is the payload of a stored block. -/
theorem Inv.indexed_block {s : State σ} {as : List Arena} {xs hand : List Addr}
    (h : Inv s as xs hand) {n : Addr} (hn : n ∈ s.indexed) :
    mem (headerOf n) = n ∧ headerOf n ∈ held s xs [] := by
  obtain ⟨t, g, hF⟩ := h.tree
  refine ⟨mem_headerOf (hF.arena n hn).page, ?_⟩
  unfold held; simp only [List.mem_append]
  exact .inl (.inl (.inr (List.mem_map_of_mem hn)))

/-- An element of the list is the payload of a stored block. -/
theorem Inv.listed_block {s : State σ} {as : List Arena} {xs hand : List Addr}
    (h : Inv s as xs hand) {x : Addr} (hx : x ∈ xs) :
    mem (headerOf x) = x ∧ headerOf x ∈ held s xs [] := by
  refine ⟨mem_headerOf (h.list.arena x hx).1, ?_⟩
  unfold held; simp only [List.mem_append]
  exact .inl (.inr (List.mem_map_of_mem hx))

/-- **The stores share no block**: what `once` says, store by store. -/
theorem Inv.distinct {s : State σ} {as : List Arena} {xs hand : List Addr}
    (h : Inv s as xs hand) :
    (∀ b, s.mr = some b → b ∉ s.indexed.map headerOf ∧ b ∉ xs.map headerOf) ∧
      (∀ b ∈ s.indexed.map headerOf, b ∉ xs.map headerOf) ∧
      ∀ b ∈ hand, s.mr ≠ some b ∧ b ∉ s.indexed.map headerOf ∧ b ∉ xs.map headerOf := by
  have hnd := h.once
  unfold held at hnd
  obtain ⟨h1, -, h3⟩ := List.nodup_append.1 hnd
  obtain ⟨h1, -, h5⟩ := List.nodup_append.1 h1
  obtain ⟨-, -, h6⟩ := List.nodup_append.1 h1
  refine ⟨fun b hb => ⟨fun hm => h6 b (by simp [hb]) b hm rfl,
      fun hm => h5 b (by simp [hb]) b hm rfl⟩,
    fun b hb hm => h5 b (List.mem_append_right _ hb) b hm rfl,
    fun b hb => ⟨fun e => h3 b (by simp [e]) b hb rfl,
      fun hm => h3 b (List.mem_append_left _ (List.mem_append_right _ hm)) b hb rfl,
      fun hm => h3 b (List.mem_append_right _ hm) b hb rfl⟩⟩

/-- **A real block's payload is a fit place for a node**, apart from every other block's: what
`treeInsert_spec` asks of a node. -/
theorem Inv.node {s : State σ} {as : List Arena} {xs hand : List Addr}
    (h : Inv s as xs hand) {b : Addr} (hb : Real as b) :
    NodeAt (mem b) ∧ ∀ c, Real as c → b ≠ c → NodesApart (mem b) (mem c) := by
  have h1 := h.layout.header_bounds hb.header
  have h2 := h.layout.real_size hb
  refine ⟨⟨?_, ?_, ?_⟩, fun c hc hne => ?_⟩
  · rw [mem_eq]; dsimp only [Addr] at *; omega
  · rw [mem_eq]; dsimp only [Addr] at *; omega
  · rw [mem_eq]; dsimp only [Addr] at *; omega
  · have h3 := h.layout.real_apart hb hc hne
    have h4 := h.layout.real_size hc
    unfold NodesApart; rw [mem_eq, mem_eq]; dsimp only [Addr] at *; omega

/-! ## Its frame -/

/-- The header `c` reads the same in `m'` as in `m`. -/
structure SameHeader (m m' : σ) (c : Addr) : Prop where
  /-- Its predecessor. -/
  prev : prev m' c = prev m c
  /-- Its size. -/
  size : size m' c = size m c
  /-- Its flag. -/
  used : used m' c = used m c
  /-- Its successor. -/
  next : next m' c = next m c

/-- Where the header words are kept, so is every field read from them. -/
theorem KeepsHeaders.fields {m m' : σ} {as : List Arena} (h : KeepsHeaders m m' as) {c : Addr}
    (hc : Header as c) : SameHeader m m' c :=
  have ⟨h1, h2, h3⟩ := hdr_of_rd.2 (h c hc).2
  ⟨hdr_of_rd.1 (h c hc).1, h1, h2, h3⟩

/-- Keeping the payloads composes, when the first step changes no header. -/
theorem KeepsPayloads.trans {m₁ m₂ m₃ : σ} {as : List Arena} {ps : List Addr}
    (h₁ : KeepsPayloads m₁ m₂ as ps) (hk : KeepsHeaders m₁ m₂ as)
    (h₂ : KeepsPayloads m₂ m₃ as ps) : KeepsPayloads m₁ m₃ as ps := fun b hb hp w h1 h2 =>
  (h₂ b hb hp w h1 ((hk.fields hb.header).size ▸ h2)).trans (h₁ b hb hp w h1 h2)

/-- Keeping the headers composes. -/
theorem KeepsHeaders.trans {m₁ m₂ m₃ : σ} {as : List Arena} (h₁ : KeepsHeaders m₁ m₂ as)
    (h₂ : KeepsHeaders m₂ m₃ as) : KeepsHeaders m₁ m₃ as := fun c hc =>
  ⟨(h₂ c hc).1.trans (h₁ c hc).1, (h₂ c hc).2.trans (h₁ c hc).2⟩

/-- Past the two sentinels (which end at 64), `m'` differs from `m` only in the payloads of `ps`.
-/
def PayloadsOnly (m m' : σ) (ps : List Addr) : Prop :=
  ∀ w, 64 ≤ w → (∀ b ∈ ps, w < b + 16 ∨ b + 16 + (size m b).toNat ≤ w) → rd m' w = rd m w

/-- Writing in payloads changes no header. -/
theorem PayloadsOnly.headers {m m' : σ} {as : List Arena} {ps : List Addr}
    (hw : PayloadsOnly m m' ps) (h : Layout m as) (hp : ∀ b ∈ ps, Real as b) :
    KeepsHeaders m m' as := by
  intro c hc
  have h1 := h.header_bounds hc
  have key : ∀ d : Nat, d = 0 ∨ d = 8 → rd m' (c + d) = rd m (c + d) := fun d hd =>
    hw _ (by dsimp only [Addr] at *; omega) fun b hb => by
      have h2 := h.clear (hp b hb) hc
      have h3 := h.header_bounds (hp b hb).header
      dsimp only [Addr] at *; omega
  exact ⟨key 0 (.inl rfl), key 8 (.inr rfl)⟩

/-- Writing in the payloads of some real blocks changes no other real block's payload. -/
theorem PayloadsOnly.payloads {m m' : σ} {as : List Arena} {ps : List Addr}
    (hw : PayloadsOnly m m' ps) (h : Layout m as) (hp : ∀ b ∈ ps, Real as b) :
    KeepsPayloads m m' as ps := by
  intro b hb hn w h1 h2
  have h3 := h.header_bounds hb.header
  refine hw w (by dsimp only [Addr] at *; omega) fun c hc => ?_
  have h4 := h.real_apart hb (hp c hc) fun e => hn (e ▸ hc)
  dsimp only [Addr] at *; omega

/-- `Coalesced` depends on the header words only. -/
theorem Coalesced.congr {m m' : σ} {as : List Arena} {hand : List Addr}
    (hc : Coalesced m as hand) (h : Layout m as) (hk : KeepsHeaders m m' as) :
    Coalesced m' as hand := by
  intro b hb h1 h2
  have e := hk.fields hb.header
  rw [e.next] at h2 ⊢
  rw [(hk.fields (h.next_header hb)).used] at h2
  exact hc b hb (e.used ▸ h1) h2

/-- **Writing in the nodes of stored blocks changes no header and no other payload**: not a used
block's, and not that of a block in hand. It changes nothing outside the arenas either. -/
theorem Inv.keeps {s : State σ} {m' : σ} {as : List Arena} {xs hand ns : List Addr}
    (h : Inv s as xs hand) (hn : ∀ n ∈ ns, ∃ b ∈ held s xs [], n = mem b)
    (hw : ∀ w : Addr, 64 ≤ w → (∀ n ∈ ns, w < n ∨ n + 40 ≤ w) → rd m' w = rd s.m w) :
    KeepsHeaders s.m m' as ∧ KeepsPayloads s.m m' as (held s xs []) ∧ KeepsOutside s.m m' as := by
  have hp : PayloadsOnly s.m m' (held s xs []) := fun w h64 hb => by
    refine hw w h64 fun n hn' => ?_
    obtain ⟨b, hbp, rfl⟩ := hn n hn'
    have h1 := hb b hbp
    have h2 := h.layout.real_size (h.free_stored hbp).1
    rw [mem_eq]; dsimp only [Addr] at *; omega
  refine ⟨hp.headers h.layout fun b hb => (h.free_stored hb).1,
    hp.payloads h.layout fun b hb => (h.free_stored hb).1, fun w h64 ho => hp w h64 fun b hb => ?_⟩
  obtain ⟨a, ha, hba⟩ := (h.free_stored hb).1
  have h1 := (h.layout.tiled a ha).bounds b (by simp [hba])
  have h2 := (h.layout.tiled a ha).next_bound hba
  have h3 := ho a ha
  rw [next_eq] at h2
  dsimp only [Addr] at *; omega

/-- **Writing in the tree's nodes keeps the list**: the tree's sentinel and the records of blocks
that are not in the list share no word with it. -/
theorem Inv.list_kept {s : State σ} {m' : σ} {as : List Arena} {xs hand ns : List Addr}
    (h : Inv s as xs hand) (hn : ∀ n ∈ ns, ∃ b, Real as b ∧ b ∉ xs.map headerOf ∧ n = mem b)
    (hw : ∀ w, (∀ a ∈ treeHead :: ns, w < a ∨ a + 40 ≤ w) → rd m' w = rd s.m w) :
    ListRing m' xs := by
  have key : ∀ x ∈ listHead :: xs, ∀ d : Nat, d < 16 → rd m' (x + d) = rd s.m (x + d) := by
    intro x hx d hd
    refine hw _ fun a ha => ?_
    rcases List.mem_cons.1 hx with rfl | hx
    · rcases List.mem_cons.1 ha with rfl | ha
      · unfold listHead treeHead; dsimp only [Addr] at *; omega
      · obtain ⟨b, hb, -, rfl⟩ := hn a ha
        have := (h.layout.header_bounds hb.header).1
        rw [mem_eq]; unfold listHead; dsimp only [Addr] at *; omega
    · have h1 := (h.list.arena x hx).1
      rcases List.mem_cons.1 ha with rfl | ha
      · unfold treeHead; dsimp only [Addr] at *; omega
      · obtain ⟨b, hb, hbx, rfl⟩ := hn a ha
        have h2 := h.listed_block hx
        have h3 := (h.node hb).2 _ (h.free_stored h2.2).1
          fun e => hbx (e ▸ List.mem_map_of_mem hx)
        rw [h2.1] at h3
        unfold NodesApart at h3; dsimp only [Addr] at *; omega
  exact h.list.frame fun x hx => ⟨key x hx 0 (by decide), key x hx 8 (by decide)⟩

/-- **Writing in the list's nodes keeps the free tree**: the list's sentinel and the nodes of
blocks that are not indexed share no word with the tree's records, nor with the sizes of its
blocks. -/
theorem Inv.tree_kept {s : State σ} {m' : σ} {as : List Arena} {xs hand ns : List Addr}
    (h : Inv s as xs hand)
    (hn : ∀ n ∈ ns, ∃ b, Real as b ∧ b ∉ s.indexed.map headerOf ∧ n = mem b)
    (hw : ∀ w, (∀ a ∈ listHead :: ns, w < a ∨ a + 16 ≤ w) → rd m' w = rd s.m w)
    {t : RBNode Addr} {g : Addr → List Addr} (hF : FreeTree s.m t g s.indexed) :
    FreeTree m' t g s.indexed := by
  refine hF.frame (fun a ha w h1 h2 => hw w fun n hn' => ?_) fun a ha => hw _ fun n hn' => ?_
  · rcases List.mem_cons.1 ha with rfl | ha
    · rcases List.mem_cons.1 hn' with rfl | hn'
      · unfold listHead; unfold treeHead at h1 h2; dsimp only [Addr] at *; omega
      · obtain ⟨b, hb, -, rfl⟩ := hn n hn'
        have := (h.layout.header_bounds hb.header).1
        rw [mem_eq]; unfold treeHead at h1 h2; dsimp only [Addr] at *; omega
    · have h3 := (hF.arena a ha).page
      rcases List.mem_cons.1 hn' with rfl | hn'
      · unfold listHead; dsimp only [Addr] at *; omega
      · obtain ⟨b, hb, hbx, rfl⟩ := hn n hn'
        have h4 := h.indexed_block ha
        have h5 := (h.node hb).2 _ (h.free_stored h4.2).1
          fun e => hbx (e ▸ List.mem_map_of_mem ha)
        rw [h4.1] at h5
        unfold NodesApart at h5; dsimp only [Addr] at *; omega
  · have h3 := (hF.arena a ha).page
    rcases List.mem_cons.1 hn' with rfl | hn'
    · unfold listHead; dsimp only [Addr] at *; omega
    · obtain ⟨b, hb, hbx, rfl⟩ := hn n hn'
      have h4 := h.indexed_block ha
      have h5 := (h.node hb).2 _ (h.free_stored h4.2).1
        fun e => hbx (e ▸ List.mem_map_of_mem ha)
      rw [h4.1] at h5
      unfold NodesApart at h5; dsimp only [Addr] at *; omega

/-- **Moving blocks between the stores keeps the invariant**: from a state with the same headers
and counter, whose tree and list are well formed, and which holds the same blocks, each on its
size's side, `Inv` follows for any `hand'` that `Coalesced` allows. -/
theorem Inv.move {s s' : State σ} {as : List Arena} {xs xs' hand hand' : List Addr}
    (h : Inv s as xs hand) (hk : KeepsHeaders s.m s'.m as) (ha : s'.allocated = s.allocated)
    (ht : ∃ t g, FreeTree s'.m t g s'.indexed) (hl : ListRing s'.m xs')
    (hp : (held s' xs' hand').Perm (held s xs hand))
    (hlg : ∀ n ∈ s'.indexed, MAX_SMALL_ALLOCATION < size s.m (headerOf n))
    (hsm : ∀ x ∈ xs', size s.m (headerOf x) ≤ MAX_SMALL_ALLOCATION)
    (hc : Coalesced s.m as hand') : Inv s' as xs' hand' where
  layout := h.layout.frame_headers hk
  counted := by unfold Counted; rw [ha]; exact h.counted
  tree := ht
  list := hl
  stored := fun b => by
    rw [hp.mem_iff, h.stored]
    exact and_congr_right fun hb => by rw [(hk.fields hb.header).used]
  once := hp.nodup_iff.2 h.once
  large := fun n hn => by
    have : headerOf n ∈ held s' xs' hand' := by
      unfold held; simp only [List.mem_append]
      exact .inl (.inl (.inr (List.mem_map_of_mem hn)))
    rw [(hk.fields (h.free (hp.mem_iff.1 this)).1.header).size]; exact hlg n hn
  small := fun x hx => by
    have : headerOf x ∈ held s' xs' hand' := by
      unfold held; simp only [List.mem_append]
      exact .inl (.inr (List.mem_map_of_mem hx))
    rw [(hk.fields (h.free (hp.mem_iff.1 this)).1.header).size]; exact hsm x hx
  coalesced := hc.congr h.layout hk

/-- **`Tree::new()` satisfies the invariant**, with no arena and nothing in hand. -/
theorem inv_empty [LawfulWordMem σ] : Inv (State.empty : State σ) [] [] [] where
  layout := layout_empty.1
  counted := layout_empty.2
  tree := ⟨.nil, fun _ => [], .inl ⟨by
    show toAddr (rd WordMem.empty _) = null
    rw [LawfulWordMem.rd_empty]; rfl, rfl⟩,
    fun x => by simp [Oris.RB.Heap.Stored, State.empty], .nil, by simp [State.empty]⟩
  list := ⟨.inl ⟨rfl, by
    show toAddr (rd WordMem.empty _) = null
    rw [LawfulWordMem.rd_empty]; rfl⟩, .nil, by simp⟩
  stored := fun b => by simp [held, State.empty, Real]
  once := by simp [held, State.empty]
  large := by simp [State.empty]
  small := by simp
  coalesced := fun b hb => by simp [Real] at hb

/-! ## `attach` -/

/-- **What `attach` logs before `mr`**: nothing if no block was cached; otherwise the cached
block's `tree+` (at most two rotations, none when it joined an equal-size group) or `list+`, by its
size. -/
inductive Attached (s : State σ) : List Event → Prop
  | empty : s.mr = none → Attached s []
  | tree {last : Addr} {kind : InsertKind} {rot : Nat} : s.mr = some last →
      MAX_SMALL_ALLOCATION < size s.m last → rot ≤ 2 → (kind = .chain → rot = 0) →
      Attached s [.treeInsert last (size s.m last) kind rot]
  | list {last : Addr} : s.mr = some last → size s.m last ≤ MAX_SMALL_ALLOCATION →
      Attached s [.listPush last (size s.m last)]

/-- `attach` with an empty cache. -/
theorem attach_none {s : State σ} (fuel : Nat) (bl : Option Addr) (h : s.mr = none) :
    attach fuel bl s = some ((), { s with mr := bl, log := s.log ++ [.mr bl] }) := by
  cases s; cases h; rfl

/-- `attach` when the cached block goes to the tree. -/
theorem attach_tree {s : State σ} {fuel : Nat} {last : Addr} {m' : σ} {kind : InsertKind}
    {rot : Nat} (bl : Option Addr) (h : s.mr = some last)
    (hsz : MAX_SMALL_ALLOCATION < size s.m last)
    (hi : treeInsert fuel s.m s.indexed (mem last) = some (m', kind, rot)) :
    attach fuel bl s = some ((), { s with
      m := m', mr := bl, indexed := mem last :: s.indexed,
      log := s.log ++ [.treeInsert last (size s.m last) kind rot] ++ [.mr bl] }) := by
  unfold attach
  simp [h, hsz, hi, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, set, StateT.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, emit,
    getMem, liftOpt]

/-- `attach` when the cached block goes to the list. -/
theorem attach_list {s : State σ} {fuel : Nat} {last : Addr} (bl : Option Addr)
    (h : s.mr = some last) (hsz : ¬ MAX_SMALL_ALLOCATION < size s.m last) :
    attach fuel bl s = some ((), { s with
      m := pushBack s.m (mem last), mr := bl,
      log := s.log ++ [.listPush last (size s.m last)] ++ [.mr bl] }) := by
  unfold attach
  simp [h, hsz, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, emit, withMem, getMem]

/-- **Theorem 4, `attach`.** With `bl` in hand (or `None`), and no two free neighbours outside what
stays in hand, `attach(bl)` succeeds, moves the block cached so far to the tree or to the list, and
caches `bl`, which is no longer in hand. No header changes, no word of the payload of a block that
was in no store, used or in hand, and no word outside the arenas but the sentinels'. The fuel is one
more than the number of indexed nodes. That `bl` is in hand is needed (`attach_spec_needs_hand`);
`Coalesced` for what stays in hand is part of the conclusion, where no header has changed, so it
cannot be dropped. -/
theorem attach_spec [LawfulWordMem σ] {s : State σ} {as : List Arena} {xs hand : List Addr}
    {bl : Option Addr}
    {fuel : Nat} (h : Inv s as xs (bl.toList ++ hand)) (hc : Coalesced s.m as hand)
    (hf : s.indexed.length + 1 ≤ fuel) :
    ∃ s' xs', attach fuel bl s = some ((), s') ∧ Inv s' as xs' hand ∧ s'.mr = bl ∧
      s'.indexed.length ≤ s.indexed.length + 1 ∧
      KeepsHeaders s.m s'.m as ∧ KeepsPayloads s.m s'.m as (held s xs []) ∧
      KeepsOutside s.m s'.m as ∧
      ∃ es, Attached s es ∧ s'.log = s.log ++ es ++ [.mr bl] := by
  cases hmr : s.mr with
  | none =>
    refine ⟨_, xs, attach_none fuel bl hmr, ?_, rfl, Nat.le_succ _,
      fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl, [], .empty hmr, by simp⟩
    refine h.move (fun _ _ => ⟨rfl, rfl⟩) rfl h.tree h.list ?_ h.large h.small hc
    refine List.perm_iff_count.2 fun a => ?_
    simp only [count_held, hmr, Option.toList_none, List.count_nil, List.count_append]; omega
  | some last =>
    have hlast : last ∈ held s xs [] := by simp [held, hmr]
    obtain ⟨hr, hu⟩ := h.free_stored hlast
    obtain ⟨hnode, hap⟩ := h.node hr
    obtain ⟨hni, hnl⟩ := h.distinct.1 last hmr
    by_cases hsz : MAX_SMALL_ALLOCATION < size s.m last
    · obtain ⟨t, g, hF⟩ := h.tree
      obtain ⟨m', kind, rot, t', g', hi, hF', hrot, hch, hw⟩ :=
        treeInsert_spec (fuel := fuel) hF hnode (fun n hn => by
          have h1 := h.indexed_block hn
          have := hap _ (h.free_stored h1.2).1 fun e => hni (e ▸ List.mem_map_of_mem hn)
          rwa [h1.1] at this) hf
      have hk := h.keeps (ns := mem last :: s.indexed) (fun n hn => by
          rcases List.mem_cons.1 hn with rfl | hn
          · exact ⟨last, hlast, rfl⟩
          · exact ⟨_, (h.indexed_block hn).2, (h.indexed_block hn).1.symm⟩)
        fun w h64 hn => hw w fun a ha => by
          rcases List.mem_cons.1 ha with rfl | ha
          · exact .inr h64
          · exact hn a ha
      have hl := h.list_kept (ns := mem last :: s.indexed) (fun n hn => by
          rcases List.mem_cons.1 hn with rfl | hn
          · exact ⟨last, hr, hnl, rfl⟩
          · have h1 := h.indexed_block hn
            exact ⟨_, (h.free_stored h1.2).1, h.distinct.2.1 _ (List.mem_map_of_mem hn),
              h1.1.symm⟩) hw
      refine ⟨_, xs, attach_tree bl hmr hsz hi, ?_, rfl, Nat.le_refl _, hk.1, hk.2.1, hk.2.2, _,
        .tree hmr hsz hrot hch, rfl⟩
      refine h.move hk.1 rfl ⟨t', g', hF'⟩ hl ?_ (fun n hn => ?_) h.small hc
      · refine List.perm_iff_count.2 fun a => ?_
        simp only [count_held, hmr, Option.toList_some, List.count_append, List.count_cons,
          List.count_nil, List.map_cons, headerOf_mem]; omega
      · rcases List.mem_cons.1 hn with rfl | hn
        · rw [headerOf_mem]; exact hsz
        · exact h.large n hn
    · have hl : ListRing (pushBack s.m (mem last)) (xs ++ [mem last]) := by
        refine pushBack_spec h.list ⟨hnode.page, ?_⟩ fun x hx => ?_
        · have := hnode.fits; dsimp only [Addr] at *; omega
        · have h1 := h.listed_block hx
          have := hap _ (h.free_stored h1.2).1 fun e => hnl (e ▸ List.mem_map_of_mem hx)
          rw [h1.1] at this
          unfold NodesApart at this; unfold LinkApart; dsimp only [Addr] at *; omega
      have hw := fun w => pushBack_outside (node := mem last) h.list (w := w)
      have hk := h.keeps (ns := mem last :: xs) (fun n hn => by
          rcases List.mem_cons.1 hn with rfl | hn
          · exact ⟨last, hlast, rfl⟩
          · exact ⟨_, (h.listed_block hn).2, (h.listed_block hn).1.symm⟩)
        fun w h64 hn => hw w fun a ha => by
          rcases List.mem_cons.1 ha with rfl | ha
          · unfold listHead; dsimp only [Addr] at *; omega
          · have := hn a ha; dsimp only [Addr] at *; omega
      have ht := fun t g => h.tree_kept (t := t) (g := g) (ns := mem last :: xs) (fun n hn => by
          rcases List.mem_cons.1 hn with rfl | hn
          · exact ⟨last, hr, hni, rfl⟩
          · have h1 := h.listed_block hn
            exact ⟨_, (h.free_stored h1.2).1, fun e => h.distinct.2.1 _ e (List.mem_map_of_mem hn),
              h1.1.symm⟩) hw
      obtain ⟨t, g, hF⟩ := h.tree
      refine ⟨_, xs ++ [mem last], attach_list bl hmr hsz, ?_, rfl, Nat.le_succ _, hk.1, hk.2.1,
        hk.2.2, _, .list hmr (BitVec.not_lt.1 hsz), rfl⟩
      refine h.move hk.1 rfl ⟨t, g, ht _ _ hF⟩ hl ?_ h.large (fun x hx => ?_) hc
      · refine List.perm_iff_count.2 fun a => ?_
        simp only [count_held, hmr, Option.toList_some, List.count_append, List.count_cons,
          List.count_nil, List.map_append, List.map_cons, List.map_nil, headerOf_mem]; omega
      · rcases List.mem_append.1 hx with hx | hx
        · exact h.small x hx
        · rw [List.mem_singleton.1 hx, headerOf_mem]; exact BitVec.not_lt.1 hsz

/-! ## `detach` -/

/-- **What `detach` logs**: `mr -` for the cached block; otherwise `tree-` (at most three
rotations, none when the block had equal-size companions) or `list-`, by its size. -/
inductive Detached (s : State σ) (b : Addr) : Event → Prop
  | cached : s.mr = some b → Detached s b (.mr none)
  | tree {kind : EraseKind} {rot : Nat} : s.mr ≠ some b → MAX_SMALL_ALLOCATION < size s.m b →
      rot ≤ 3 → (kind ≠ .node → rot = 0) → Detached s b (.treeErase b (size s.m b) kind rot)
  | list : s.mr ≠ some b → size s.m b ≤ MAX_SMALL_ALLOCATION →
      Detached s b (.listErase b (size s.m b))

/-- `detach` of the cached block. -/
theorem detach_cached {s : State σ} {b : Addr} (fuel : Nat) (h : s.mr = some b) :
    detach fuel b s = some ((), { s with mr := none, log := s.log ++ [.mr none] }) := by
  unfold detach
  simp [h, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, modify,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, emit]

/-- `detach` of a block of the tree. -/
theorem detach_tree {s : State σ} {fuel : Nat} {b : Addr} {m' : σ} {kind : EraseKind}
    {rot : Nat} (h : s.mr ≠ some b) (hsz : MAX_SMALL_ALLOCATION < size s.m b)
    (hi : treeErase fuel s.m s.indexed (mem b) = some (m', kind, rot)) :
    detach fuel b s = some ((), { s with
      m := m', indexed := s.indexed.erase (mem b),
      log := s.log ++ [.treeErase b (size s.m b) kind rot] }) := by
  unfold detach
  simp [h, hsz, hi, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
    StateT.pure, set, StateT.set, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, emit,
    getMem, liftOpt]

/-- `detach` of a block of the list. -/
theorem detach_list {s : State σ} {b : Addr} (fuel : Nat) (h : s.mr ≠ some b)
    (hsz : ¬ MAX_SMALL_ALLOCATION < size s.m b) :
    detach fuel b s = some ((), { s with
      m := unlinkNode s.m (mem b), log := s.log ++ [.listErase b (size s.m b)] }) := by
  unfold detach
  simp [h, hsz, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, emit, withMem, getMem]

/-- **Theorem 4, `detach`.** A block in one of the three stores leaves it, and is in hand
afterwards. No header changes, no word of the payload of a block that was in no store, used or in
hand, and no word outside the arenas but the sentinels'. The walk of the tree loses the block's
node, if it had one, and keeps its order. The fuel is the number of indexed nodes. That the block is
in a store is needed (`detach_spec_needs_stored`). -/
theorem detach_spec [LawfulWordMem σ] {s : State σ} {as : List Arena} {xs hand : List Addr}
    {b : Addr}
    {fuel : Nat} (h : Inv s as xs hand) (hb : b ∈ held s xs []) (hf : s.indexed.length ≤ fuel) :
    ∃ s' xs' e, detach fuel b s = some ((), s') ∧ Inv s' as xs' (b :: hand) ∧
      (∀ c, s'.mr = some c ↔ s.mr = some c ∧ c ≠ b) ∧
      s'.indexed.length ≤ s.indexed.length ∧
      KeepsHeaders s.m s'.m as ∧ KeepsPayloads s.m s'.m as (held s xs []) ∧
      Detached s b e ∧ s'.log = s.log ++ [e] ∧
      (∀ t g, FreeTree s.m t g s.indexed → ∃ t' g', FreeTree s'.m t' g' s'.indexed ∧
        inOrder t' g' = (inOrder t g).erase (mem b)) ∧
      KeepsOutside s.m s'.m as := by
  have hno : mem b ∉ s.indexed → ∀ t g, FreeTree s.m t g s.indexed →
      (inOrder t g).erase (mem b) = inOrder t g := fun hn t g hF =>
    List.erase_of_not_mem fun hm => hn ((hF.stored _).1 (mem_inOrder.1 hm))
  have hc : Coalesced s.m as (b :: hand) := fun c h1 h2 h3 =>
    (h.coalesced c h1 h2 h3).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
  by_cases hmr : s.mr = some b
  · refine ⟨_, xs, _, detach_cached fuel hmr, ?_, fun c => ?_, Nat.le_refl _,
      fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ => rfl, .cached hmr, rfl,
      fun t g hF => ⟨t, g, hF, (hno (fun hn => (h.distinct.1 b hmr).1 (by
        rw [← headerOf_mem b]; exact List.mem_map_of_mem hn)) t g hF).symm⟩, fun _ _ _ => rfl⟩
    · refine h.move (fun _ _ => ⟨rfl, rfl⟩) rfl h.tree h.list ?_ h.large h.small hc
      refine List.perm_iff_count.2 fun a => ?_
      simp only [count_held, hmr, Option.toList_some, Option.toList_none, List.count_cons,
        List.count_nil]; omega
    · simp only [hmr, Option.some.injEq]
      exact ⟨fun e => (by cases e), fun ⟨e, h⟩ => absurd e.symm h⟩
  · have hmr' : ∀ c, s.mr = some c ↔ s.mr = some c ∧ c ≠ b :=
      fun c => ⟨fun e => ⟨e, fun e' => hmr (e' ▸ e)⟩, And.left⟩
    have hin : b ∈ s.indexed.map headerOf ∨ b ∈ xs.map headerOf := by
      simp only [held, List.append_nil, List.mem_append] at hb
      rcases hb with (hb | hb) | hb
      · exact absurd (by simpa using hb) hmr
      · exact .inl hb
      · exact .inr hb
    by_cases hsz : MAX_SMALL_ALLOCATION < size s.m b
    · have hn : mem b ∈ s.indexed := by
        rcases hin with hb | hb
        · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hb
          rwa [(h.indexed_block hn).1]
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
          exact absurd hsz (BitVec.not_lt.2 (h.small x hx))
      obtain ⟨t, g, hF⟩ := h.tree
      obtain ⟨m', kind, rot, t', g', hi, hF', -, hrot, hch, hw⟩ :=
        treeErase_spec (fuel := fuel) hF hn hf
      have hwalk : ∀ t g, FreeTree s.m t g s.indexed →
          ∃ t' g', FreeTree m' t' g' (s.indexed.erase (mem b)) ∧
            inOrder t' g' = (inOrder t g).erase (mem b) := fun t g hF => by
        obtain ⟨m₂, kind₂, rot₂, t₂, g₂, hi₂, hF₂, hio, -⟩ := treeErase_spec (fuel := fuel) hF hn hf
        rw [hi] at hi₂; cases hi₂
        exact ⟨t₂, g₂, hF₂, hio⟩
      have hk := h.keeps (ns := s.indexed)
        (fun n hn => ⟨_, (h.indexed_block hn).2, (h.indexed_block hn).1.symm⟩)
        fun w h64 hn => hw w fun a ha => by
          rcases List.mem_cons.1 ha with rfl | ha
          · exact .inr h64
          · exact hn a ha
      have hl := h.list_kept (ns := s.indexed) (fun n hn => by
          have h1 := h.indexed_block hn
          exact ⟨_, (h.free_stored h1.2).1, h.distinct.2.1 _ (List.mem_map_of_mem hn),
            h1.1.symm⟩) hw
      refine ⟨_, xs, _, detach_tree hmr hsz hi, ?_, hmr',
        List.erase_sublist.length_le, hk.1, hk.2.1, .tree hmr hsz hrot hch, rfl, hwalk, hk.2.2⟩
      refine h.move hk.1 rfl ⟨t', g', hF'⟩ hl ?_ (fun n hn => h.large n (List.mem_of_mem_erase hn))
        h.small hc
      have hp := (List.perm_cons_erase hn).map headerOf
      refine List.perm_iff_count.2 fun a => ?_
      have := hp.count_eq a
      simp only [count_held, List.map_cons, List.count_cons, headerOf_mem] at this ⊢; omega
    · have hn : mem b ∈ xs := by
        rcases hin with hb | hb
        · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hb
          exact absurd (h.large n hn) hsz
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
          rwa [(h.listed_block hx).1]
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hn
      have hw := fun w => unlinkNode_outside h.list (w := w)
      have hk := h.keeps (ns := l₁ ++ mem b :: l₂)
        (fun n hn => ⟨_, (h.listed_block hn).2, (h.listed_block hn).1.symm⟩)
        fun w h64 hn => hw w fun a ha => by
          rcases List.mem_cons.1 ha with rfl | ha
          · unfold listHead; dsimp only [Addr] at *; omega
          · have := hn a ha; dsimp only [Addr] at *; omega
      have ht := fun t g => h.tree_kept (t := t) (g := g) (ns := l₁ ++ mem b :: l₂) (fun n hn => by
          have h1 := h.listed_block hn
          exact ⟨_, (h.free_stored h1.2).1, fun e => h.distinct.2.1 _ e (List.mem_map_of_mem hn),
              h1.1.symm⟩) hw
      refine ⟨_, l₁ ++ l₂, _, detach_list fuel hmr hsz, ?_, hmr', Nat.le_refl _, hk.1, hk.2.1,
        .list hmr (BitVec.not_lt.1 hsz), rfl,
        fun t g hF => ⟨t, g, ht _ _ hF, (hno (fun hn => hsz (by
          have := h.large _ hn; rwa [headerOf_mem] at this)) t g hF).symm⟩, hk.2.2⟩
      obtain ⟨t, g, hF⟩ := h.tree
      refine h.move hk.1 rfl ⟨t, g, ht _ _ hF⟩ (unlinkNode_spec h.list) ?_ h.large
        (fun x hx => h.small x ?_) hc
      · refine List.perm_iff_count.2 fun a => ?_
        simp only [count_held, List.map_append, List.map_cons, List.count_append, List.count_cons,
          headerOf_mem]; omega
      · rcases List.mem_append.1 hx with hx | hx <;> simp [hx]

end Oris.Mem
