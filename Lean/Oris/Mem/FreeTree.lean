-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Layout
import Oris.Mem.WriteBack
import Oris.RB.Heap.Multi

/-!
# The memory layer: the free tree

Step 4a of the memory layer (`Lean/docs/memory-layer.md`, §14): `tree.rs`'s free tree, whose
nodes are the payloads of free blocks, in the same memory as the headers that hold its keys.

- `FreeTree m t g L`: memory `m` holds the multi-tree (`Heap/Multi.lean`) of the nodes `L`, keyed
  by their blocks' sizes; the nodes are far enough apart that no record covers another's record
  or size (`NodesApart`).
- `FreeTree.frame`: it depends on the sentinel's and the nodes' records and sizes only.
- `FreeTree.touch`: `head_ptr`'s first touch keeps it.
- §2's obligation 1: a counted operation changes only the records its write-back covers
  (`insertWritesWithin`, `eraseWritesWithin`).
- `treeInsert_spec`: `insert_counted` keeps the free tree, and writes nowhere else.
- `treeErase_spec`: `erase_counted` keeps the free tree, and writes nowhere else.
- **The two specs need each hypothesis about the starting state**: `treeInsert_spec_needs_apart`,
  `_needs_fresh`, `_needs_page`, `_needs_aligned`, `_needs_fits`, `_needs_freeTree`;
  `treeErase_spec_needs_member`, `_needs_freeTree`. `FreeTree.frame` needs the sizes
  (`FreeTree.frame_needs_sizes`); that it needs the records, which hold the tree itself, is not
  shown, nor is the need for the hypotheses of `insertWritesWithin` and `eraseWritesWithin`.
-/

namespace Oris.Mem
open Oris.Arith (Usize)
open RBTree (RBNode)
open Oris.RB (Side InsertKind EraseKind)
open Oris.RB.Heap

/-- Nodes at `a` and `b` are at least 48 bytes apart: neither's 40-byte record covers the other's
record, or the 8 bytes before it, which hold its block's size, its key. The headers of real blocks
are at least 64 bytes apart (`Tiled`). -/
def NodesApart (a b : Addr) : Prop := a + 48 ≤ b ∨ b + 48 ≤ a

/-- Where a node may be: a multiple of 8, past the first page (so clear of the two sentinels), its
record ending at most at `2^63`. -/
structure NodeAt (a : Addr) : Prop where
  /-- The node is past the first page. -/
  page : 65536 ≤ a
  /-- The node is a multiple of 8. -/
  aligned : a % 8 = 0
  /-- The node's record ends at most at `2^63`. -/
  fits : a + 40 ≤ 2 ^ 63

/-- **The free tree in memory**: the memory `m` holds, at `treeHead`, the multi-tree with attached
nodes `t` and equal-size groups `g`, whose nodes are exactly `L`, keyed by the sizes of their
blocks. Before the first touch (`treeHeadPtr`), which a null right child word marks, the tree is
empty. -/
structure FreeTree {σ : Type} [WordMem σ] (m : σ) (t : RBNode Addr) (g : Addr → List Addr)
    (L : List Addr) : Prop where
  /-- The sentinel is fresh and the tree empty, or memory holds the multi-tree. -/
  state : (toAddr (rd m (childAddr treeHead .right)) = null ∧ t = .nil) ∨
    MultiTree cmpWord (key m) (nodes m) treeHead t g
  /-- `L` lists exactly the stored nodes. -/
  stored : ∀ x, Stored t g x ↔ x ∈ L
  /-- No node's record covers another's record or size word. -/
  apart : L.Pairwise NodesApart
  /-- Every node is where a node may be. -/
  arena : ∀ a ∈ L, NodeAt a

/-- `usize`'s order is transitive. -/
instance : Std.TransCmp cmpWord := transCmp_comap (cmp := (compare : Nat → Nat → Ordering)) _

/-- Nodes apart are distinct. -/
theorem nodup_of_nodesApart {L : List Addr} (h : L.Pairwise NodesApart) : L.Nodup :=
  h.imp fun {a b} hab e => by
    subst e; unfold NodesApart at hab; dsimp only [Addr] at *; omega

/-- The records the write-back covers, the sentinel's and the nodes', share no word. -/
theorem recordsApart_of_nodes {L : List Addr} (h : L.Pairwise NodesApart)
    (ha : ∀ a ∈ L, NodeAt a) : (treeHead :: L).Pairwise RecordsApart := by
  refine List.pairwise_cons.2 ⟨fun a hm => ?_, h.imp fun {a b} hab => ?_⟩
  · have := (ha a hm).page
    unfold RecordsApart treeHead; dsimp only [Addr] at *; omega
  · unfold NodesApart at hab; unfold RecordsApart; dsimp only [Addr] at *; omega

variable {σ : Type} [WordMem σ]

/-- A node's key depends on the 8 bytes before it alone. -/
theorem key_congr {m m' : σ} {a : Addr} (ha : 16 ≤ a) (h : rd m' (a - 8) = rd m (a - 8)) :
    key m' a = key m a := by
  have e : sfAddr (headerOf a) = a - 8 := by
    show a - 16 + 8 = a - 8
    dsimp only [Addr] at *; omega
  unfold key size; rw [e, h]

/-- A tree is at most as deep as the number of stored nodes. -/
theorem depth_le_of_stored {t : RBNode Addr} {g : Addr → List Addr} {L : List Addr}
    (hnd : t.toList.Nodup) (hS : ∀ x, Stored t g x ↔ x ∈ L) : t.depth ≤ L.length := by
  have hd : ∀ t : RBNode Addr, t.depth ≤ t.toList.length := fun t => by
    induction t with
    | nil => exact Nat.zero_le _
    | node c l v r ihl ihr =>
      simp only [RBNode.depth, RBNode.toList_node, List.length_append, List.length_cons]; omega
  exact Nat.le_trans (hd t) (hnd.length_le_of_subset fun x hx => (hS x).1 (.inl hx))

/-- The free tree is at most as deep as the number of indexed nodes: what bounds the fuel. -/
theorem FreeTree.depth_le {m : σ} {t : RBNode Addr} {g : Addr → List Addr} {L : List Addr}
    (hF : FreeTree m t g L) : t.depth ≤ L.length := by
  refine depth_le_of_stored ?_ hF.stored
  rcases hF.state with ⟨-, rfl⟩ | hM
  · exact List.nodup_nil
  · exact hM.tree.1.nodup

/-- **The free tree depends on its own words only**: a memory that agrees on the records of the
sentinel and the nodes, and on the nodes' size words, holds the same free tree. -/
theorem FreeTree.frame {m m' : σ} {t : RBNode Addr} {g : Addr → List Addr} {L : List Addr}
    (hF : FreeTree m t g L)
    (hr : ∀ a ∈ treeHead :: L, ∀ x, a ≤ x → x < a + 40 → rd m' x = rd m x)
    (hk : ∀ a ∈ L, rd m' (a - 8) = rd m (a - 8)) : FreeTree m' t g L := by
  refine ⟨?_, hF.stored, hF.apart, hF.arena⟩
  rcases hF.state with ⟨h0, rfl⟩ | hM
  · exact .inl ⟨by rw [hr treeHead List.mem_cons_self _ (by decide) (by decide)]; exact h0, rfl⟩
  · refine .inr (hM.congr (readRec_congr (hr _ List.mem_cons_self)) (fun x hx => ?_)
      fun x hx => ?_)
    · exact readRec_congr (hr x (List.mem_cons_of_mem _ ((hF.stored x).1 hx)))
    · have hx := (hF.stored x).1 hx
      have := (hF.arena x hx).page
      exact key_congr (by dsimp only [Addr] at *; omega) (hk x hx)

/-- Writing only addresses that are below `2^64` and multiples of 4 keeps records encodable. -/
theorem encodable_of_writes {V : Addr → Prop} {h H : Heap} (hW : Writes V h H)
    (hV : ∀ v, V v → v < 2 ^ 64 ∧ v % 4 = 0) {a : Addr} (he : Encodable (h a)) :
    Encodable (H a) where
  left := (hW.left a).elim (fun e => e ▸ he.left) fun e => (hV _ e).1
  right := (hW.right a).elim (fun e => e ▸ he.right) fun e => (hV _ e).1
  prev := (hW.prev a).elim (fun e => e ▸ he.prev) fun e => (hV _ e).1
  next := (hW.next a).elim (fun e => e ▸ he.next) fun e => (hV _ e).1
  parent := (hW.parent a).elim (fun e => e ▸ he.parent) fun e => hV _ e

/-- Every address the tree may write (`StoredOr`) fits a word and leaves the tag bits free. -/
theorem FreeTree.values {m : σ} {t : RBNode Addr} {g : Addr → List Addr} {L : List Addr}
    (hF : FreeTree m t g L) {v : Addr} (hv : StoredOr treeHead t g v) :
    v < 2 ^ 64 ∧ v % 4 = 0 := by
  rcases hv with rfl | rfl | hv
  · decide
  · decide
  · have h := hF.arena v ((hF.stored v).1 hv)
    have h1 := h.fits
    have h2 := h.aligned
    dsimp only [Addr] at *; omega

/-- Once memory holds the multi-tree, `head_ptr` changes nothing. -/
theorem treeHeadPtr_of_multi {m : σ} {t : RBNode Addr} {g : Addr → List Addr}
    (hM : MultiTree cmpWord (key m) (nodes m) treeHead t g) : treeHeadPtr m = m := by
  have h1 : toAddr (rd m (childAddr treeHead .right)) = treeHead := hM.tree.2.1
  unfold treeHeadPtr; rw [h1]; rfl

variable [LawfulWordMem σ]

/-- **The first touch**: after `head_ptr`, memory holds the same multi-tree with its sentinel
initialised, and no word outside the sentinel's record has changed. -/
theorem FreeTree.touch {m : σ} {t : RBNode Addr} {g : Addr → List Addr} {L : List Addr}
    (hF : FreeTree m t g L) :
    MultiTree cmpWord (key (treeHeadPtr m)) (nodes (treeHeadPtr m)) treeHead t g ∧
      ∀ x : Addr, x < treeHead ∨ treeHead + 40 ≤ x → rd (treeHeadPtr m) x = rd m x := by
  rcases hF.state with ⟨h0, rfl⟩ | hM
  · have e : treeHeadPtr m = writeRec m treeHead
        ⟨treeHead, treeHead, treeHead, treeHead, treeHead, false, .left⟩ := by
      unfold treeHeadPtr; rw [h0]; rfl
    rw [e]
    have hr : nodes _ treeHead = _ := readRec_writeRec m treeHead
      (r := ⟨treeHead, treeHead, treeHead, treeHead, treeHead, false, .left⟩)
      ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    exact ⟨.nil ⟨by rw [hr]; exact .nil, by rw [hr], by rw [hr]⟩,
      fun x hx => writeRec_frame m _ hx⟩
  · rw [treeHeadPtr_of_multi hM]; exact ⟨hM, fun _ _ => rfl⟩

/-- The first touch keeps the free tree. -/
theorem FreeTree.touched {m : σ} {t : RBNode Addr} {g : Addr → List Addr} {L : List Addr}
    (hF : FreeTree m t g L) : FreeTree (treeHeadPtr m) t g L :=
  ⟨.inr hF.touch.1, hF.stored, hF.apart, hF.arena⟩

/-- **The write-back carries a multi-tree to memory**: when a heap holds a multi-tree for the keys
in memory, writing back a list `W` of apart nodes that includes the stored ones gives a memory that
holds the same free tree. The keys survive because no record covers a size word. -/
theorem freeTree_writeBack {m : σ} {H : Heap} {t : RBNode Addr} {g : Addr → List Addr}
    {W L : List Addr} (hM : MultiTree cmpWord (key m) H treeHead t g)
    (hS : ∀ x, Stored t g x ↔ x ∈ L) (hsub : L.Sublist W) (hap : W.Pairwise NodesApart)
    (har : ∀ a ∈ W, NodeAt a) (he : ∀ a, Encodable (H a)) :
    FreeTree (writeBack m (treeHead :: W) H) t g L := by
  have hn := nodes_writeBack (treeHead :: W) m H (recordsApart_of_nodes hap har) fun a _ => he a
  have hmem := fun {x} (hx : Stored t g x) => hsub.subset ((hS x).1 hx)
  refine ⟨.inr (hM.congr (hn _ List.mem_cons_self) (fun x hx => hn x (List.mem_cons_of_mem _
    (hmem hx))) fun x hx => ?_), hS, hap.sublist hsub, fun a ha => har a (hsub.subset ha)⟩
  have hxW := hmem hx
  have hp := (har x hxW).page
  refine key_congr (by dsimp only [Addr] at *; omega) (writeBack_frame _ m H fun a ha => ?_)
  rcases List.mem_cons.1 ha with rfl | ha
  · unfold treeHead; dsimp only [Addr] at *; omega
  · have hxa := pairwise_mem (fun {_ _} (h : NodesApart _ _) => Or.symm h) hap hxW ha
    unfold NodesApart at hxa; dsimp only [Addr] at *; omega

/-- **§2's obligation 1, for `insert_counted`**: on the free tree, after the first touch, inserting
a real address that is neither the sentinel nor indexed changes no record but the sentinel's, the
node's and the indexed nodes'. -/
theorem insertWritesWithin {m : σ} {t : RBNode Addr} {g : Addr → List Addr} {L : List Addr}
    {node : Addr} {fuel : Nat} (hF : FreeTree m t g L) (hnh : node ≠ treeHead)
    (hn0 : node ≠ null) (hnL : node ∉ L) (hf : L.length + 1 ≤ fuel) :
    InsertWritesWithin fuel (treeHeadPtr m) L node := by
  intro H kind rot hH a ha
  have hM := hF.touch.1
  have hd := hF.depth_le
  obtain ⟨H', _, _, _, _, hH', -, -, -, -, hoff, -⟩ :=
    hM.insert (fuel := fuel) hnh hn0 (fun h => hnL ((hF.stored node).1 h)) (by omega)
  obtain rfl : H = H' := congrArg Prod.fst (Option.some.inj (hH.symm.trans hH'))
  simp only [List.mem_cons, not_or] at ha
  exact hoff a ha.1 ha.2.1 fun h => ha.2.2 ((hF.stored a).1 h)

/-- **§2's obligation 1, for `erase_counted`**: on the free tree, after the first touch, erasing an
indexed node changes no record but the sentinel's and the indexed nodes'. -/
theorem eraseWritesWithin {m : σ} {t : RBNode Addr} {g : Addr → List Addr} {L : List Addr}
    {node : Addr} {fuel : Nat} (hF : FreeTree m t g L) (hn : node ∈ L) (hf : L.length ≤ fuel) :
    EraseWritesWithin fuel (treeHeadPtr m) L node := by
  intro H kind rot hH a ha
  obtain ⟨H', _, _, _, _, hH', -, -, -, -, -, hoff, -⟩ := hF.touch.1.erase (fuel := fuel)
    (by decide) ((hF.stored node).2 hn) (Nat.le_trans hF.depth_le hf)
  obtain rfl : H = H' := congrArg Prod.fst (Option.some.inj (hH.symm.trans hH'))
  simp only [List.mem_cons, not_or] at ha
  exact hoff a ha.1 fun h => ha.2 ((hF.stored a).1 h)

/-- **`insert_counted` keeps the free tree**: inserting a node apart from every indexed one, with
fuel at least the number of indexed nodes plus one, succeeds; memory then holds the free tree of
the old nodes and the new one; it took at most two rotations, none when the node joined an
equal-size group; and no word outside the records of the sentinel, the node and the indexed nodes
has changed. -/
theorem treeInsert_spec {m : σ} {t : RBNode Addr} {g : Addr → List Addr} {L : List Addr}
    {node : Addr} {fuel : Nat} (hF : FreeTree m t g L) (hn : NodeAt node)
    (hap : ∀ b ∈ L, NodesApart node b) (hf : L.length + 1 ≤ fuel) :
    ∃ m' kind rot t' g', treeInsert fuel m L node = some (m', kind, rot) ∧
      FreeTree m' t' g' (node :: L) ∧ rot ≤ 2 ∧ (kind = .chain → rot = 0) ∧
      ∀ x, (∀ a ∈ treeHead :: node :: L, x < a ∨ a + 40 ≤ x) → rd m' x = rd m x := by
  obtain ⟨hM, h0⟩ := hF.touch
  have hpage := hn.page
  have hnh : node ≠ treeHead := by unfold treeHead; dsimp only [Addr] at *; omega
  have hn0 : node ≠ null := by unfold null; dsimp only [Addr] at *; omega
  have hfresh : ¬ Stored t g node := fun h => by
    have := hap node ((hF.stored node).1 h)
    unfold NodesApart at this; dsimp only [Addr] at *; omega
  have hd := hF.depth_le
  obtain ⟨H, kind, rot, t', g', hH, hM', hS', hr, hc, -, hW⟩ :=
    hM.insert (fuel := fuel) hnh hn0 hfresh (by omega)
  refine ⟨writeBack (treeHeadPtr m) (treeHead :: node :: L) H, kind, rot, t', g',
    by unfold treeInsert; simp only [hH, Option.map_some], ?_, hr, hc, fun x hx => ?_⟩
  · refine freeTree_writeBack hM' (fun x => ?_) (List.Sublist.refl _)
      (List.pairwise_cons.2 ⟨hap, hF.apart⟩) (fun a ha => ?_) fun a =>
      encodable_of_writes hW (fun v hv => ?_) (encodable_readRec _ a)
    · rw [hS', List.mem_cons, hF.stored]
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact hn
      · exact hF.arena a ha
    · rcases hv with rfl | hv
      · have h1 := hn.fits
        have h2 := hn.aligned
        dsimp only [Addr] at *; omega
      · exact hF.values hv
  · rw [writeBack_frame _ _ H hx]; exact h0 x (hx _ List.mem_cons_self)

/-- **`erase_counted` keeps the free tree**: erasing an indexed node, with fuel at least the number
of indexed nodes, succeeds; memory then holds the free tree of the others, walked in the same order;
it took at most three rotations, none when the node had equal-size companions (`Link`, `Promote`);
and no word outside the records of the sentinel and the indexed nodes has changed. -/
theorem treeErase_spec {m : σ} {t : RBNode Addr} {g : Addr → List Addr} {L : List Addr}
    {node : Addr} {fuel : Nat} (hF : FreeTree m t g L) (hn : node ∈ L) (hf : L.length ≤ fuel) :
    ∃ m' kind rot t' g', treeErase fuel m L node = some (m', kind, rot) ∧
      FreeTree m' t' g' (L.erase node) ∧ inOrder t' g' = (inOrder t g).erase node ∧
      rot ≤ 3 ∧ (kind ≠ .node → rot = 0) ∧
      ∀ x, (∀ a ∈ treeHead :: L, x < a ∨ a + 40 ≤ x) → rd m' x = rd m x := by
  obtain ⟨hM, h0⟩ := hF.touch
  obtain ⟨H, kind, rot, t', g', hH, hM', hS', hio, hr, hc, -, hW⟩ :=
    hM.erase (fuel := fuel) (by decide) ((hF.stored node).2 hn) (Nat.le_trans hF.depth_le hf)
  refine ⟨writeBack (treeHeadPtr m) (treeHead :: L) H, kind, rot, t', g',
    by unfold treeErase; simp only [hH, Option.map_some], ?_, hio, hr, hc, fun x hx => ?_⟩
  · refine freeTree_writeBack hM' (fun x => ?_) List.erase_sublist hF.apart hF.arena fun a =>
      encodable_of_writes hW (fun v hv => hF.values hv) (encodable_readRec _ a)
    rw [hS', hF.stored, (nodup_of_nodesApart hF.apart).mem_erase_iff]
  · rw [writeBack_frame _ _ H hx]; exact h0 x (hx _ List.mem_cons_self)

/-! ## Each hypothesis is needed

The starting memories that hold a free tree are runs of the model from a memory holding sizes
alone, so that `treeInsert_spec` and `treeErase_spec` prove they hold it. The two that hold none
(`cexStaleKey`, `cexThreeStale`) are such runs with one size overwritten. What fails after an
insert or an erase is `Holds`, shown by the kernel refuting a decidable consequence of it
(`looksLike`). -/

/-- A subtree's nodes in order, read from a heap at a slot, checking each node's `parent` and side;
`none` when one is wrong or the fuel runs out. Used by the `_needs_` theorems below. -/
private noncomputable def inorder (h : Heap) (head : Addr) :
    Nat → Addr → Addr → Side → Option (List Addr)
  | 0, a, _, _ => if a = head then some [] else none
  | n + 1, a, p, s =>
    if a = head then some []
    else if (h a).parent = p ∧ (h a).side = s then
      match inorder h head n (h a).left a .left, inorder h head n (h a).right a .right with
      | some l, some r => some (l ++ a :: r)
      | _, _ => none
    else none

/-- On a heap that represents a tree, `inorder` reads its nodes. -/
private theorem inorder_of_rep {h : Heap} {head a p : Addr} {s : Side} {t : RBNode Addr}
    (hr : Rep h head a p s t) : ∀ {n}, t.depth ≤ n → inorder h head n a p s = some t.toList := by
  induction hr with
  | nil => intro n _; cases n <;> simp [inorder]
  | @node a p s c l r ha _ hp hs _ _ _ ihl ihr =>
    intro n hn
    cases n with
    | zero => simp [RBNode.depth] at hn
    | succ n =>
      simp only [RBNode.depth] at hn
      simp [inorder, ha, hp, hs, ihl (n := n) (by omega), ihr (n := n) (by omega)]

/-- A decidable consequence of `Holds` (`looksLike_of`): the nodes read in order have increasing
keys, and every node of `L` is among them or has a null `parent`, as a group's members do. The
`_needs_` theorems refute it. -/
private noncomputable def looksLike (m : Mem) (L : List Addr) : Bool :=
  match inorder (nodes m) treeHead L.length (nodes m treeHead).left treeHead .left with
  | none => false
  | some l => decide (l.Pairwise fun a b => (key m a).toNat < (key m b).toNat) &&
      L.all fun x => decide (x ∈ l) || decide ((nodes m x).parent = null)

/-- A memory that holds the free tree of `L` looks like it. -/
private theorem looksLike_of {m : Mem} {t : RBNode Addr} {g : Addr → List Addr} {L : List Addr}
    (hM : MultiTree cmpWord (key m) (nodes m) treeHead t g) (hS : ∀ x, Stored t g x ↔ x ∈ L) :
    looksLike m L = true := by
  have hd : t.depth ≤ L.length := depth_le_of_stored hM.tree.1.nodup hS
  unfold looksLike
  rw [inorder_of_rep hM.tree.1 hd]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  constructor
  · have := transCmp_comap (cmp := cmpWord) (key m)
    refine (RBNode.ordered_iff.1 hM.ordered).imp fun {a b} h => ?_
    have h := RBNode.cmpLT_iff.1 h
    exact Nat.compare_eq_lt.1 h
  · intro x hx
    rcases (hS x).2 hx with h | ⟨a, ha, h⟩
    · exact .inl h
    · exact .inr (hM.groups.detached a ha x h)

/-- The memory after an insert, for the counterexamples. -/
private noncomputable def ins (m : Mem) (L : List Addr) (node : Addr) : Mem :=
  match treeInsert (L.length + 1) m L node with
  | some (m, _) => m
  | none => m

/-- `ins` keeps the free tree: how the counterexamples' starting memories are built. -/
private theorem freeTree_ins {m : Mem} {L : List Addr} {node : Addr} (h : ∃ t g, FreeTree m t g L)
    (hn : NodeAt node) (hap : ∀ b ∈ L, NodesApart node b) :
    ∃ t g, FreeTree (ins m L node) t g (node :: L) := by
  obtain ⟨t, g, h⟩ := h
  obtain ⟨m', _, _, t', g', e, h', -⟩ := treeInsert_spec h hn hap (Nat.le_refl _)
  exact ⟨t', g', by unfold ins; rw [e]; exact h'⟩

/-- The memory holding only the given nodes' sizes, each in the word before its node. -/
private noncomputable def sizes (l : List (Addr × Nat)) : Mem :=
  l.foldl (fun m p => wr m (p.1 - 8) (ofAddr p.2)) (WordMem.empty : Mem)


/-- The memory after an erase, for the counterexamples. -/
private noncomputable def del (m : Mem) (L : List Addr) (node : Addr) : Mem :=
  match treeErase L.length m L node with
  | some (m, _) => m
  | none => m

/-- `del` keeps the free tree. -/
private theorem freeTree_del {m : Mem} {L : List Addr} {node : Addr} (h : ∃ t g, FreeTree m t g L)
    (hn : node ∈ L) : ∃ t g, FreeTree (del m L node) t g (L.erase node) := by
  obtain ⟨t, g, h⟩ := h
  obtain ⟨m', _, _, t', g', e, h', -⟩ := treeErase_spec h hn (Nat.le_refl _)
  exact ⟨t', g', by unfold del; rw [e]; exact h'⟩

/-- Memory holds a valid multi-tree whose nodes are exactly `L`: `FreeTree` without what it says of
`L` itself, so that the `_needs_` theorems falsify more than a restated hypothesis. -/
def Holds (m : Mem) (L : List Addr) : Prop :=
  ∃ t g, MultiTree cmpWord (key m) (nodes m) treeHead t g ∧ ∀ x, Stored t g x ↔ x ∈ L

/-- What does not look like the free tree of `L` does not hold it. -/
private theorem not_holds {m : Mem} {L : List Addr} (h : looksLike m L = false) : ¬ Holds m L :=
  fun ⟨_, _, hM, hS⟩ => by rw [looksLike_of hM hS] at h; cases h

/-- An insert whose memory does not look like the free tree does not keep it. -/
private theorem not_insert {m : Mem} {L : List Addr} {node : Addr}
    (h : looksLike (ins m L node) (node :: L) = false) :
    ¬ ∃ m' kind rot, treeInsert (L.length + 1) m L node = some (m', kind, rot) ∧
      Holds m' (node :: L) := by
  rintro ⟨m', kind, rot, e, h'⟩
  refine not_holds h ?_
  unfold ins; rw [e]; exact h'

/-- An erase whose memory does not look like the free tree does not keep it. -/
private theorem not_erase {m : Mem} {L : List Addr} {node : Addr}
    (h : looksLike (del m L node) (L.erase node) = false) :
    ¬ ∃ m' kind rot, treeErase L.length m L node = some (m', kind, rot) ∧
      Holds m' (L.erase node) := by
  rintro ⟨m', kind, rot, e, h'⟩
  refine not_holds h ?_
  unfold del; rw [e]; exact h'

/-- An initialised sentinel whose tree does not look like `L`'s is not its free tree. -/
private theorem not_freeTree {m : Mem} {L : List Addr} (h0 : rd m (treeHead + 8) ≠ 0)
    (h : looksLike m L = false) : ¬ ∃ t g, FreeTree m t g L := by
  rintro ⟨t, g, hF⟩
  rcases hF.state with ⟨e, -⟩ | hM
  · exact h0 (BitVec.eq_of_toNat_eq e)
  · exact not_holds h ⟨t, g, hM, hF.stored⟩

/-- Before any insert, the free tree is empty. -/
private theorem freeTree_sizes (l : List (Addr × Nat)) (h : rd (sizes l) (treeHead + 8) = 0) :
    ∃ t g, FreeTree (sizes l) t g [] :=
  ⟨.nil, fun _ => [], .inl ⟨congrArg toAddr h, rfl⟩, fun x => by simp [Stored], .nil,
    fun a ha => by simp at ha⟩

/-- A free tree of one node, `65600`, of size `s`, with the sizes of nodes to come. Used by
`cexCovered` and `cexTwoNodes`. -/
private noncomputable def cexOneNode (s : Nat) (l : List (Addr × Nat)) : Mem :=
  ins (sizes ((65600, s) :: l)) [] 65600

/-- `cexOneNode` holds the free tree of its node. -/
private theorem cexOneNode_freeTree (s : Nat) (l : List (Addr × Nat))
    (h : rd (sizes ((65600, s) :: l)) (treeHead + 8) = 0) :
    ∃ t g, FreeTree (cexOneNode s l) t g [65600] :=
  freeTree_ins (freeTree_sizes _ h) ⟨by decide, by decide, by decide⟩ (by simp)

/-- A free tree of two nodes, `65600` (size 64) and `65728` (size 128), and the sizes of two more:
the memory of `treeInsert_spec_needs_fresh`, `_needs_aligned` and `FreeTree.frame_needs_sizes`. -/
private noncomputable def cexTwoNodes : Mem :=
  ins (cexOneNode 64 [(65728, 128), (65824, 96), (65826, 96)]) [65600] 65728

/-- `cexTwoNodes` holds the free tree of its two nodes. -/
private theorem cexTwoNodes_freeTree : ∃ t g, FreeTree cexTwoNodes t g [65728, 65600] :=
  freeTree_ins (cexOneNode_freeTree _ _ (by decide +kernel)) ⟨by decide, by decide, by decide⟩
    (by unfold NodesApart; decide)

/-- `treeInsert_spec_needs_apart`'s memory: the node `65600` (size 64) indexed, and a size 128
before `65560`. -/
private noncomputable def cexCovered : Mem := cexOneNode 64 [(65560, 128)]

/-- **`treeInsert_spec` needs the node's record clear of the others' sizes**: `65560`'s record ends
where `65600`'s begins, so the two share no word, but its `parent` word is `65600`'s size. The
insert gives `65600` a size larger than 128, and the tree is out of order. -/
theorem treeInsert_spec_needs_apart :
    (∃ t g, FreeTree cexCovered t g [65600]) ∧ NodeAt 65560 ∧
      (¬ ∀ b ∈ [65600], NodesApart 65560 b) ∧ (∀ b ∈ [65600], RecordsApart 65560 b) ∧
      ¬ ∃ m' kind rot, treeInsert 2 cexCovered [65600] 65560 = some (m', kind, rot) ∧
        Holds m' [65560, 65600] :=
  ⟨cexOneNode_freeTree _ _ (by decide +kernel), ⟨by decide, by decide, by decide⟩,
    by unfold NodesApart; decide, by unfold RecordsApart; decide, not_insert (by decide +kernel)⟩

/-- **`treeInsert_spec` needs the node not indexed already**, which the same hypothesis asks (no
node is apart from itself): inserting `65600` a second time chains it to itself, and its tree is
lost. -/
theorem treeInsert_spec_needs_fresh :
    (∃ t g, FreeTree cexTwoNodes t g [65728, 65600]) ∧ NodeAt 65600 ∧
      (¬ ∀ b ∈ [65728, 65600], NodesApart 65600 b) ∧
      ¬ ∃ m' kind rot, treeInsert 3 cexTwoNodes [65728, 65600] 65600 = some (m', kind, rot) ∧
        Holds m' [65728, 65600] := by
  refine ⟨cexTwoNodes_freeTree, ⟨by decide, by decide, by decide⟩,
    by unfold NodesApart; decide, ?_⟩
  rintro ⟨m', kind, rot, e, h'⟩
  have h : looksLike (ins cexTwoNodes [65728, 65600] 65600) [65728, 65600] = false := by
    decide +kernel
  have hi : ins cexTwoNodes [65728, 65600] 65600 = m' := by
    show (match treeInsert 3 cexTwoNodes [65728, 65600] 65600 with
      | some (m, _) => m
      | none => cexTwoNodes) = m'
    rw [e]
  exact not_holds h (hi ▸ h')

/-- **`treeInsert_spec` needs the node past the first page**: at `16`, the node's right child word
is the sentinel's left, its root, which the write-back then overwrites, and the node is lost. The
run shows that some bound is needed; the first page's end is where arenas may start (`Layout`). -/
theorem treeInsert_spec_needs_page :
    (∃ t g, FreeTree (WordMem.empty : Mem) t g []) ∧
      (¬ 65536 ≤ (16 : Addr)) ∧ (16 : Addr) % 8 = 0 ∧ (16 : Addr) + 40 ≤ 2 ^ 63 ∧
      ¬ ∃ m' kind rot, treeInsert 1 (WordMem.empty : Mem) [] 16 = some (m', kind, rot) ∧
        Holds m' [16] :=
  ⟨freeTree_sizes [] rfl, by decide, by decide, by decide, not_insert (by decide +kernel)⟩

/-- **`treeInsert_spec` needs the node aligned**: `65826` is not a multiple of 4. A rotation puts
it at the root, and its children's `parent` words, whose two low bits are the colour and the side,
cannot hold it. (The encoding asks for a multiple of 4: `Encodable`.) -/
theorem treeInsert_spec_needs_aligned :
    (∃ t g, FreeTree cexTwoNodes t g [65728, 65600]) ∧
      65536 ≤ (65826 : Addr) ∧ (¬ (65826 : Addr) % 8 = 0) ∧ (65826 : Addr) + 40 ≤ 2 ^ 63 ∧
      (∀ b ∈ [65728, 65600], NodesApart 65826 b) ∧
      ¬ ∃ m' kind rot, treeInsert 3 cexTwoNodes [65728, 65600] 65826 = some (m', kind, rot) ∧
        Holds m' [65826, 65728, 65600] :=
  ⟨cexTwoNodes_freeTree, by decide, by decide, by decide, by unfold NodesApart; decide,
    not_insert (by decide +kernel)⟩

/-- **`treeInsert_spec` needs the node's address to fit**: `2^64 + 65536` is stored as `65536`, and
the root's record is not where the sentinel says. (The encoding asks for an address below `2^64`:
`Encodable`.) -/
theorem treeInsert_spec_needs_fits :
    (∃ t g, FreeTree (WordMem.empty : Mem) t g []) ∧
      65536 ≤ (2 ^ 64 + 65536 : Addr) ∧ (2 ^ 64 + 65536 : Addr) % 8 = 0 ∧
      (¬ (2 ^ 64 + 65536 : Addr) + 40 ≤ 2 ^ 63) ∧
      ¬ ∃ m' kind rot, treeInsert 1 (WordMem.empty : Mem) [] (2 ^ 64 + 65536) =
          some (m', kind, rot) ∧ Holds m' [2 ^ 64 + 65536] :=
  ⟨freeTree_sizes [] rfl, by decide, by decide, by decide, not_insert (by decide +kernel)⟩

/-- `cexTwoNodes` after the size of its root, `65600`, was overwritten with 256: the memory of
`treeInsert_spec_needs_freeTree` and `FreeTree.frame_needs_sizes`. -/
private noncomputable def cexStaleKey : Mem := wr cexTwoNodes (65600 - 8) 256

/-- **`treeInsert_spec` needs the free tree to start from**: with an indexed block's size changed
in place, the tree is out of order, and stays so after an insert. -/
theorem treeInsert_spec_needs_freeTree :
    (¬ ∃ t g, FreeTree cexStaleKey t g [65728, 65600]) ∧ NodeAt 65824 ∧
      (∀ b ∈ [65728, 65600], NodesApart 65824 b) ∧
      ¬ ∃ m' kind rot, treeInsert 3 cexStaleKey [65728, 65600] 65824 = some (m', kind, rot) ∧
        Holds m' [65824, 65728, 65600] :=
  ⟨not_freeTree (by decide +kernel) (by decide +kernel), ⟨by decide, by decide, by decide⟩,
    by unfold NodesApart; decide, not_insert (by decide +kernel)⟩

/-- `treeErase_spec_needs_freeTree`'s memory: three nodes, then the size of `65600` overwritten
with 256. -/
private noncomputable def cexThreeStale : Mem :=
  wr (ins cexTwoNodes [65728, 65600] 65824) (65600 - 8) 256

/-- **`treeErase_spec` needs the free tree to start from**: with an indexed block's size changed in
place, the tree of the other nodes is out of order after an erase. -/
theorem treeErase_spec_needs_freeTree :
    (¬ ∃ t g, FreeTree cexThreeStale t g [65824, 65728, 65600]) ∧
      65824 ∈ [65824, 65728, 65600] ∧
      ¬ ∃ m' kind rot, treeErase 3 cexThreeStale [65824, 65728, 65600] 65824 =
          some (m', kind, rot) ∧ Holds m' ([65824, 65728, 65600].erase 65824) :=
  ⟨not_freeTree (by decide +kernel) (by decide +kernel), by decide,
    not_erase (by decide +kernel)⟩

/-- `treeErase_spec_needs_member`'s memory: `65728` erased from `cexTwoNodes`, then `65824`
inserted where it was. -/
private noncomputable def cexErased : Mem :=
  ins (del cexTwoNodes [65728, 65600] 65728) [65600] 65824

/-- **`treeErase_spec` needs the node indexed**: erasing `65728` again, through the links its
record still holds, cuts `65824` off the tree. -/
theorem treeErase_spec_needs_member :
    (∃ t g, FreeTree cexErased t g [65824, 65600]) ∧ 65728 ∉ [65824, 65600] ∧
      ¬ ∃ m' kind rot, treeErase 2 cexErased [65824, 65600] 65728 = some (m', kind, rot) ∧
        Holds m' ([65824, 65600].erase 65728) :=
  ⟨freeTree_ins (freeTree_del cexTwoNodes_freeTree (by decide)) ⟨by decide, by decide, by decide⟩
      (by unfold NodesApart; decide), by decide, not_erase (by decide +kernel)⟩

/-- **`FreeTree.frame` needs the nodes' size words kept**: overwriting one changes no record, and
the tree is out of order. -/
theorem FreeTree.frame_needs_sizes :
    (∃ t g, FreeTree cexTwoNodes t g [65728, 65600]) ∧
      (∀ a ∈ treeHead :: [65728, 65600], ∀ x, a ≤ x → x < a + 40 →
        rd cexStaleKey x = rd cexTwoNodes x) ∧
      (¬ ∀ a ∈ [65728, 65600], rd cexStaleKey (a - 8) = rd cexTwoNodes (a - 8)) ∧
      ¬ ∃ t g, FreeTree cexStaleKey t g [65728, 65600] := by
  refine ⟨cexTwoNodes_freeTree, fun a ha x h1 h2 => rd_wr_of_ne ?_, by decide +kernel,
    not_freeTree (by decide +kernel) (by decide +kernel)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  unfold treeHead at ha
  dsimp only [Addr] at *; omega

end Oris.Mem
