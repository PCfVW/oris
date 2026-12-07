-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.RB.Heap.CachedRoot

/-!
# Step 4a: the descents and the `Node` branches

`Lean/docs/heap-layer.md`, §4, theorem 6, first part (§7, decision 7). `rbtree.rs`'s
`insert_counted` and `erase_counted`, as `Heap/Model.lean` transcribes them, perform the zipper
operations of `Oris/RB/Fixup.lean`:

- **The descents.** `insertDescent_refines`: `insert_counted`'s descent performs the library's
  `zoom`, stopping at the node with an equal key or at the empty hole where the key belongs.
  `successorDescent_refines`: `erase_counted`'s descent to the in-order successor performs
  `leftmost`. Each states the fuel that suffices: the depth of the subtree it walks, plus one.
- **`insert_counted`, whole** (`insertCounted_refines`): in a tree with a black root, it performs
  `Oris.RB.insert`, the same kind, rotation count and tree. In the `Chain` branch the tree is
  unchanged: `link_into_chain` writes only chain links, besides the new node's own record, which
  is not in the tree (`linkIntoChain_links`), and the abstraction relation does not read chain
  links (`Tree.frame_links`); what it does to the chains is step 4b's `insertCounted_groups`
  (`Heap/Chains.lean`).
- **`erase_counted`'s `Node` branch** (`eraseCounted_refines`): for a located node that is not
  chained (`!chained h node`), it performs `eraseAt` at the node's location, given what
  `erase_fixup`'s theorem takes at the hole `eraseAt` hands `delFix` (`EraseAtClean`, a black
  root). The hole invariant is not a hypothesis: `substitute_with` and `switch_with` establish it.
  One theorem per way the Rust finds the node it splices out (`eraseCounted_splice_left`,
  `_splice_right`, `eraseCounted_successor`).
- **What step 4b needs**: `insertCounted_refines_frame` and `eraseCounted_refines_frame`, the
  cores of the two theorems, add what each branch writes: in `insert_counted`'s `Chain` branch,
  `link_into_chain`'s heap; in the `Node` branches, the footprint (`Heap/Footprint.lean`).

The descents' theorems settle the fuel departure of `Heap/Model.lean` for the descents, as
`insertFixup_refines_depth` and `eraseFixup_refines_depth` settle it for the fix-ups. The counted
operations' theorems settle it for `insert_counted` (the tree's depth plus one, on a tree with a
black root) and for `erase_counted`'s `Node` branch (the tree's depth, under that theorem's
hypotheses).

**The two-child erase.** The descent records the successor `m`'s path below the erased node;
`eraseAt` builds it below `m`, which takes the node's place. The steps are the same: `leftmost`'s
path is a `graft` of its own steps onto the path it starts from (`leftmost_snd_graft`). The proof
climbs from `m`'s old place to the node after `substitute_with` (`Located.up_graft`), applies
`switch_with` there, and descends again (`Located.down_graft`). The hole invariant then comes from
`switch_with` if `m` was the node's right child (it writes the sentinel's scratch `parent` word as
`(m, Right)`), and from `substitute_with` otherwise (`switch_with` leaves the sentinel's `parent`
word alone: `switchWith_apply`).

**Each hypothesis is needed**: the black root (`insertCounted_refines_needs_blackRoot`,
`eraseCounted_refines_needs_blackRoot`), `!chained` (`eraseCounted_refines_needs_notChained`)
and `EraseAtClean` (`eraseCounted_refines_needs_eraseAtClean`), each by a concrete heap checked
by the kernel. Step 4c will derive the black root and `EraseAtClean` from a valid tree; step 4b
derives `!chained` from the chains' relation (`Groups.not_chained`, in `eraseCounted_node`).
-/

namespace Oris.RB

namespace Heap

open RBTree (RBNode RBColor)
open RBTree.RBNode (Path zoom)

/-! ## The descents -/

/-- **`insert_counted`'s descent performs `zoom`.** From a located subtree, with `P` and `S` (the
Rust's `last` and `s`) the slot it hangs in, the descent stops where the library's `zoom` stops,
with the cut `insert_counted` compares with (`cmp (key node) (key cur)`): at the node with an
equal key (`inl`), or at the empty hole where the key belongs, returning the hole's slot (`inr`).
Fuel at least the subtree's depth plus one is enough: one unit per node passed, and one for the
final test. -/
theorem insertDescent_refines {α : Type _} {cmp : α → α → Ordering} {key : Addr → α} {h : Heap}
    {head node : Addr} {t : RBNode Addr} :
    ∀ {fuel : Nat} {cur P : Addr} {S : Side} {path : Path Addr},
    Located h head cur P S t path → t.depth + 1 ≤ fuel →
    ∃ a P' S', Located h head a P' S' (zoom (fun b => cmp (key node) (key b)) t path).1
        (zoom (fun b => cmp (key node) (key b)) t path).2 ∧
      insertDescent cmp key h head node fuel P cur S =
        some (if a = head then .inr (P', S') else .inl a) := by
  induction t with
  | nil =>
    intro fuel cur P S path hl hf
    obtain rfl := hl.1.nil_inv
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    exact ⟨cur, P, S, hl, by simp [insertDescent]⟩
  | node c l v r ihl ihr =>
    intro fuel cur P S path hl hf
    obtain ⟨rfl, hv, -, -, -, -, -, -⟩ := hl.1.node_inv
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [RBNode.depth] at hf
    cases hc : cmp (key node) (key cur) with
    | lt =>
      have e : zoom (fun b => cmp (key node) (key b)) (.node c l cur r) path =
          zoom (fun b => cmp (key node) (key b)) l (.left c path cur r) := by
        simp only [zoom, hc]
      rw [e]
      have hd : insertDescent cmp key h head node (f + 1) P cur S =
          insertDescent cmp key h head node f cur (h cur).left .left := by
        simp [insertDescent, hv, hc, childAt]
      rw [hd]
      exact ihl hl.down_left (by have := Nat.le_max_left l.depth r.depth; omega)
    | gt =>
      have e : zoom (fun b => cmp (key node) (key b)) (.node c l cur r) path =
          zoom (fun b => cmp (key node) (key b)) r (.right c l cur path) := by
        simp only [zoom, hc]
      rw [e]
      have hd : insertDescent cmp key h head node (f + 1) P cur S =
          insertDescent cmp key h head node f cur (h cur).right .right := by
        simp [insertDescent, hv, hc, childAt]
      rw [hd]
      exact ihr hl.down_right (by have := Nat.le_max_right l.depth r.depth; omega)
    | eq =>
      have e : zoom (fun b => cmp (key node) (key b)) (.node c l cur r) path =
          (.node c l cur r, path) := by
        simp only [zoom, hc]
      rw [e]
      exact ⟨cur, P, S, hl, by simp [insertDescent, hv, hc]⟩

/-- **`erase_counted`'s descent to the in-order successor performs `leftmost`.** From a located
node `v`, the descent that starts at `v` and its left child ends at the address of the node
`leftmost` finds, located at the path `leftmost` builds. Fuel at least the depth of `v`'s left
subtree plus one is enough. -/
theorem successorDescent_refines {h : Heap} {head : Addr} {l : RBNode Addr} :
    ∀ {fuel : Nat} {v P : Addr} {S : Side} {c : RBColor} {r : RBNode Addr} {path : Path Addr},
    Located h head v P S (.node c l v r) path → l.depth + 1 ≤ fuel →
    ∃ m P' S', Located h head m P' S' (leftmost (.node c l v r) path).1
        (leftmost (.node c l v r) path).2 ∧
      successorDescent h head fuel v (childAt h v .left) = some m := by
  induction l with
  | nil =>
    intro fuel v P S c r path hl hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hleft : childAt h v .left = head := hl.1.node_inv.left.nil_inv
    exact ⟨v, P, S, hl, by simp [successorDescent, hleft]⟩
  | node cl ll lv lr ihl _ =>
    intro fuel v P S c r path hl hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hd := hl.down_left
    obtain ⟨e, hlv, -, -, -, -, -, -⟩ := hd.1.node_inv
    rw [e] at hd
    have hs : successorDescent h head (f + 1) v (childAt h v .left) =
        successorDescent h head f lv (childAt h lv .left) := by
      simp [successorDescent, childAt, e, hlv]
    rw [hs]
    simp only [leftmost]
    simp only [RBNode.depth] at hf
    exact ihl hd (by have := Nat.le_max_left ll.depth lr.depth; omega)

/-! ## `insert_counted` -/

/-- **`insert_counted` performs `Oris.RB.insert`, and what it writes**: what
`insertCounted_refines` says, and, per branch, what step 4b's theorems about the equal-key chains
need. In the `Chain` branch, the tree is unchanged and the heap is `link_into_chain`'s, linking
the node to an element of the tree whose key compares equal to its own. In the `Node` branch, the
tree holds the node and the old tree's addresses, and from `attach_to`'s heap (the node attached
at a slot whose node is the sentinel or in the tree) `insert_fixup` keeps its footprint
(`Footprint`). -/
theorem insertCounted_refines_frame {α : Type _} {cmp : α → α → Ordering} {key : Addr → α}
    {fuel : Nat} {h : Heap} {head node : Addr} {T : RBNode Addr} (hT : Tree h head T)
    (hn : node ≠ head) (hn0 : node ≠ null) (hfresh : node ∉ T.toList) (hroot : red? T = false)
    (hf : T.depth + 1 ≤ fuel) :
    ∃ H, insertCounted cmp key fuel h head node =
        some (H, (insert (fun a b => cmp (key a) (key b)) T node).2) ∧
      Tree H head (insert (fun a b => cmp (key a) (key b)) T node).1 ∧
      (((insert (fun a b => cmp (key a) (key b)) T node).2.1 = .chain ∧
          (insert (fun a b => cmp (key a) (key b)) T node).1 = T ∧
          ∃ a ∈ T.toList, cmp (key node) (key a) = .eq ∧ H = linkIntoChain h node a) ∨
        ((insert (fun a b => cmp (key a) (key b)) T node).2.1 = .node ∧
          (∀ x, x ∈ (insert (fun a b => cmp (key a) (key b)) T node).1.toList ↔
            x = node ∨ x ∈ T.toList) ∧
          ∃ last s, (last = head ∨ last ∈ T.toList) ∧
            Footprint head (insert (fun a b => cmp (key a) (key b)) T node).1.toList
              (attachTo h node last s) H)) := by
  obtain ⟨a, P', S', hz, hd⟩ :=
    insertDescent_refines (cmp := cmp) (key := key) (node := node) (tree_iff_located.1 hT) hf
  have hd' : insertDescent cmp key h head node fuel head (childAt h head .left) .left =
      some (if a = head then .inr (P', S') else .inl a) := hd
  unfold insertCounted insert
  rw [hd']
  dsimp only
  rcases e : zoom (fun b => cmp (key node) (key b)) T with ⟨_ | ⟨c, l, x, r⟩, path'⟩
  · -- The empty hole: `attach_to`, then `insert_fixup`.
    rw [e] at hz
    dsimp only at hz
    have ha : head = a := hz.1.nil_inv.symm
    subst ha
    have hpf : path'.fill .nil = T := (RBTree.RBNode.Path.zoom_fill e).symm
    have hfr : node ∉ path'.listL ++ path'.listR := fun hx => hfresh (by
      rw [← hpf, RBTree.RBNode.Path.fill_toList]
      simp only [List.mem_append] at hx ⊢
      rcases hx with hx | hx <;> simp [hx])
    have hdepth := pathDepth_add_depth_le path' .nil
    rw [hpf] at hdepth
    obtain ⟨H, hH, hT', hF⟩ := insertFixup_refines_frame (fuel := fuel)
      (attachTo_refines hz.2 hn hn0 hfr) hn (rootColour_ne_red_of_fill (by rw [hpf]; exact hroot))
      (by simp only [RBNode.depth] at hdepth; omega)
    have hmem : ∀ y, y ∈ (insFix path' (.node .red .nil node .nil)).1.toList ↔
        y = node ∨ y ∈ T.toList := fun y => by
      rw [insFix_toList, ← hpf]
      simp only [RBTree.RBNode.Path.fill_toList, RBNode.toList_node, RBNode.toList_nil,
        List.nil_append, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false]
      constructor
      · rintro ((hy | rfl) | hy)
        · exact .inr (.inl hy)
        · exact .inl rfl
        · exact .inr (.inr hy)
      · rintro (rfl | hy | hy)
        · exact .inl (.inr rfl)
        · exact .inl (.inl hy)
        · exact .inr hy
    have hlast : P' = head ∨ P' ∈ T.toList := by
      rcases hz.2.slot with hp | hp
      · exact .inl hp
      · refine .inr ?_
        rw [← hpf, RBTree.RBNode.Path.fill_toList]
        simp only [List.mem_append] at hp ⊢
        rcases hp with hp | hp
        · exact .inl (.inl hp)
        · exact .inr hp
    refine ⟨H, by simp [hH], hT', .inr ⟨rfl, hmem, P', S', hlast, ?_⟩⟩
    rw [insFix_toList]
    exact hF
  · -- An equal key: `link_into_chain`, the tree unchanged.
    rw [e] at hz
    dsimp only at hz
    obtain ⟨rfl, hx, -, -, -, -, -, -⟩ := hz.1.node_inv
    have hfill : path'.fill (.node c l a r) = T := (RBTree.RBNode.Path.zoom_fill e).symm
    have haT : a ∈ T.toList := by
      rw [← hfill, RBTree.RBNode.Path.fill_toList]
      simp
    refine ⟨linkIntoChain h node a, by simp [hx], ?_,
      .inl ⟨rfl, rfl, a, haT, RBTree.RBNode.Path.zoom_zoomed₁ e, rfl⟩⟩
    obtain ⟨e₁, e₂, -, -, e₃⟩ := linkIntoChain_links h node a (Ne.symm hn)
    refine hT.frame_links (fun y hy => linkIntoChain_links h node a ?_) e₁ e₂ e₃
    rintro rfl; exact hfresh hy

/-- **`insert_counted` performs `Oris.RB.insert`.** In a tree with a black root, inserting a node
that is not in it (a real address, neither the sentinel nor null) returns the kind and the
rotation count `Oris.RB.insert` returns, for the order `insert_counted` compares with, and a heap
that represents `Oris.RB.insert`'s tree. In the `Node` branch, that is the tree after `attach_to`
and `insert_fixup` (steps 3a and 3b); in the `Chain` branch, the tree is unchanged, since
`link_into_chain` writes only chain links, besides the new node's own record (what it does to the
chains: step 4b's `insertCounted_groups`). Fuel at least the tree's depth plus one is enough, for
the descent and for `insert_fixup` alike. -/
theorem insertCounted_refines {α : Type _} {cmp : α → α → Ordering} {key : Addr → α}
    {fuel : Nat} {h : Heap} {head node : Addr} {T : RBNode Addr} (hT : Tree h head T)
    (hn : node ≠ head) (hn0 : node ≠ null) (hfresh : node ∉ T.toList) (hroot : red? T = false)
    (hf : T.depth + 1 ≤ fuel) :
    ∃ H, insertCounted cmp key fuel h head node =
        some (H, (insert (fun a b => cmp (key a) (key b)) T node).2) ∧
      Tree H head (insert (fun a b => cmp (key a) (key b)) T node).1 :=
  let ⟨H, hH, hT', _⟩ := insertCounted_refines_frame hT hn hn0 hfresh hroot hf
  ⟨H, hH, hT'⟩

/-! ## `erase_counted`'s `Node` branch

One theorem per way the Rust finds the node `repl` to splice out (`right == end`, `left == end`,
and two children), then `eraseCounted_refines`. -/

/-- `erase_counted`'s `Node` branch when the node has no right child: it is spliced out itself
(`repl = node`, `s = Left`), its left subtree takes its place, and `erase_fixup` runs from there if
it was black. The heap changes within the footprint of the sentinel and the tree's addresses
(`Footprint`). -/
theorem eraseCounted_splice_left {fuel : Nat} {h : Heap} {head node P : Addr} {S : Side}
    {c : RBColor} {l : RBNode Addr} {path : Path Addr}
    (hl : Located h head node P S (.node c l node .nil) path) (hch : chained h node = false)
    (hclean : EraseAtClean path (.node c l node .nil)) (hroot : rootColour path ≠ some .red)
    (hf : pathDepth path + 1 ≤ fuel) :
    ∃ H, eraseCounted fuel h head node = some (H, .node, (eraseAt path (.node c l node .nil)).2) ∧
      Tree H head (eraseAt path (.node c l node .nil)).1 ∧
      Footprint head (path.fill (.node c l node .nil)).toList h H := by
  have V := hl.1.node_inv
  have hR : (h node).right = head := V.right.nil_inv
  obtain ⟨hl1, hpar, hside⟩ := substituteWith_refines_left hl
  have hC := (hl.2.fill hl.1).linksClosed
  have hnL : node ∈ (path.fill (.node c l node .nil)).toList := by simp
  have f₁ : Footprint head (path.fill (.node c l node .nil)).toList h
      (substituteWith h node (h node).left) :=
    Footprint.substituteWith hC hnL (hC.child node (.inr hnL) .left)
  cases c with
  | red =>
    have hred : (h node).red = true := V.red
    refine ⟨substituteWith h node (h node).left, ?_, ?_, f₁⟩
    · simp [eraseCounted, eraseCountedWith, hch, hR, hred, red, childAt, eraseAt]
    · simp only [eraseAt]
      exact hl1.2.fill hl1.1
  | black =>
    have hred : (h node).red = false := V.red
    obtain ⟨H, hH, hT, hF⟩ :=
      eraseFixup_refines_frame hl1 (fun _ => ⟨hpar, hside⟩) (hclean rfl) hroot hf
    simp only [eraseFixup] at hH
    refine ⟨H, ?_, ?_, f₁.trans (hF.mono fun x hx => fill_toList_subset (fun y hy => by
      rw [RBNode.toList_node]; exact List.mem_append_left _ hy) hx)⟩
    · simp [eraseCounted, eraseCountedWith, hch, hR, hred, red, childAt, hH, eraseAt]
    · simp only [eraseAt]
      exact hT

/-- `erase_counted`'s `Node` branch when the node has a right child but no left child: it is
spliced out itself (`repl = node`, `s = Right`), its right subtree takes its place, and
`erase_fixup` runs from there if it was black. The heap changes within the footprint of the
sentinel and the tree's addresses (`Footprint`). -/
theorem eraseCounted_splice_right {fuel : Nat} {h : Heap} {head node P : Addr} {S : Side}
    {c cr : RBColor} {rl rr : RBNode Addr} {rv : Addr} {path : Path Addr}
    (hl : Located h head node P S (.node c .nil node (.node cr rl rv rr)) path)
    (hch : chained h node = false)
    (hclean : EraseAtClean path (.node c .nil node (.node cr rl rv rr)))
    (hroot : rootColour path ≠ some .red) (hf : pathDepth path + 1 ≤ fuel) :
    ∃ H, eraseCounted fuel h head node =
        some (H, .node, (eraseAt path (.node c .nil node (.node cr rl rv rr))).2) ∧
      Tree H head (eraseAt path (.node c .nil node (.node cr rl rv rr))).1 ∧
      Footprint head (path.fill (.node c .nil node (.node cr rl rv rr))).toList h H := by
  have V := hl.1.node_inv
  have hL : (h node).left = head := V.left.nil_inv
  obtain ⟨hR, hrv, -, -, -, -, -, -⟩ := V.right.node_inv
  obtain ⟨hl1, hpar, hside⟩ := substituteWith_refines_right hl
  have hC := (hl.2.fill hl.1).linksClosed
  have hnL : node ∈ (path.fill (.node c .nil node (.node cr rl rv rr))).toList := by simp
  have f₁ : Footprint head (path.fill (.node c .nil node (.node cr rl rv rr))).toList h
      (substituteWith h node (h node).right) :=
    Footprint.substituteWith hC hnL (hC.child node (.inr hnL) .right)
  cases c with
  | red =>
    have hred : (h node).red = true := V.red
    refine ⟨substituteWith h node (h node).right, ?_, ?_, f₁⟩
    · simp [eraseCounted, eraseCountedWith, hch, hL, hR, hrv, hred, red, childAt, eraseAt]
    · simp only [eraseAt]
      exact hl1.2.fill hl1.1
  | black =>
    have hred : (h node).red = false := V.red
    obtain ⟨H, hH, hT, hF⟩ :=
      eraseFixup_refines_frame hl1 (fun _ => ⟨hpar, hside⟩) (hclean rfl) hroot hf
    simp only [eraseFixup] at hH
    refine ⟨H, ?_, ?_, f₁.trans (hF.mono fun x hx => fill_toList_subset (fun y hy => by
      rw [RBNode.toList_node]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)) hx)⟩
    · rw [hR] at hH
      simp [eraseCounted, eraseCountedWith, hch, hL, hR, hrv, hred, red, childAt, hH, eraseAt]
    · simp only [eraseAt]
      exact hT

/-- `erase_counted`'s `Node` branch when the node has two children: the descent finds the in-order
successor `m` (`successorDescent_refines`), `m`'s right subtree takes `m`'s place
(`substitute_with`), `m` takes the node's position, children and colour (`switch_with`), and
`erase_fixup` runs from `m`'s old place if `m` was black. The hole invariant holds at the end:
when the hole is the sentinel, its scratch `parent` word names the hole's slot, written by
`substitute_with` when `m` was deeper than the node's right child, overwritten by `switch_with`
when `m` was that child. The heap changes within the footprint of the sentinel and the tree's
addresses (`Footprint`). -/
theorem eraseCounted_successor {fuel : Nat} {h : Heap} {head node P : Addr} {S : Side}
    {c cl cr : RBColor} {ll lr rl rr : RBNode Addr} {lv rv : Addr} {path : Path Addr}
    (hl : Located h head node P S (.node c (.node cl ll lv lr) node (.node cr rl rv rr)) path)
    (hch : chained h node = false)
    (hclean : EraseAtClean path (.node c (.node cl ll lv lr) node (.node cr rl rv rr)))
    (hroot : red? (path.fill (.node c (.node cl ll lv lr) node (.node cr rl rv rr))) = false)
    (hf : pathDepth path + (RBNode.node c (.node cl ll lv lr) node (.node cr rl rv rr)).depth ≤
      fuel) :
    ∃ H, eraseCounted fuel h head node =
        some (H, .node, (eraseAt path (.node c (.node cl ll lv lr) node (.node cr rl rv rr))).2) ∧
      Tree H head (eraseAt path (.node c (.node cl ll lv lr) node (.node cr rl rv rr))).1 ∧
      Footprint head (path.fill (.node c (.node cl ll lv lr) node (.node cr rl rv rr))).toList h
        H := by
  have V := hl.1.node_inv
  obtain ⟨hL, hlv, -, -, -, -, -, -⟩ := V.left.node_inv
  obtain ⟨hR, hrv, -, -, -, -, -, -⟩ := V.right.node_inv
  have hnd := nodup_node hl.1.nodup
  simp only [RBNode.depth] at hf
  -- The descent to the successor `m`.
  have hdR := hl.down_right
  rw [hR] at hdR
  obtain ⟨m, Pm, Sm, hlm, hsd⟩ := successorDescent_refines (fuel := fuel) hdR
    (by have := Nat.le_max_right (RBNode.node cl ll lv lr).depth (RBNode.node cr rl rv rr).depth
        simp only [RBNode.depth] at this ⊢
        have := Nat.le_max_left rl.depth rr.depth
        omega)
  obtain ⟨cm, m', mr, hlm0⟩ := leftmost_node (c := cr) (l := rl) (v := rv) (r := rr)
    (.root : Path Addr)
  rw [leftmost_fst _ _ .root, hlm0] at hlm
  obtain ⟨rfl, hm, hm0, -, -, hmred, -, -⟩ := hlm.1.node_inv
  -- `leftmost`'s path, the same steps below the node and below `m`.
  obtain ⟨Q, hQ⟩ : ∃ Q, (leftmost (.node cr rl rv rr) .root).2 = Q := ⟨_, rfl⟩
  have hRQ : Q.fill (.node cm .nil m mr) = .node cr rl rv rr := by
    have := leftmost_fill (.node cr rl rv rr) (.root : Path Addr)
    rw [hlm0, hQ] at this
    exact this
  have hpm : ∀ p : Path Addr, (leftmost (.node cr rl rv rr) p).2 = graft Q p := fun p => by
    rw [leftmost_snd_graft, hQ]
  rw [hpm] at hlm
  -- `m` is in the right subtree: it is not the node, nor in the left subtree, nor on the path,
  -- nor in what is left of the right subtree once it is spliced out.
  have hmR : m ∈ (RBNode.node cr rl rv rr).toList := by
    rw [← hRQ, RBTree.RBNode.Path.fill_toList]
    simp
  have hmn : m ≠ node := fun e => hnd.not_mem_right (e ▸ hmR)
  have hmL : m ∉ (RBNode.node cl ll lv lr).toList := fun hx => hnd.disjoint m hx hmR
  have hmpath : m ∉ path.listL ++ path.listR := fun hx =>
    (hl.outside m hx).1
      (by rw [RBNode.toList_node]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hmR))
  have hRnd := hnd.right
  rw [← hRQ, RBTree.RBNode.Path.fill_toList] at hRnd
  obtain ⟨hmmr, hQout⟩ := nodup_withList hRnd
  have hmQ : m ∉ (Q.fill mr).toList := by
    rw [RBTree.RBNode.Path.fill_toList]
    simp only [List.mem_append]
    rintro ((hx | hx) | hx)
    · exact hQout m (by simp [hx]) (by simp)
    · exact (nodup_node hmmr).not_mem_right hx
    · exact hQout m (by simp [hx]) (by simp)
  have hmt : m ∉ (RBNode.node c (.node cl ll lv lr) node (Q.fill mr)).toList := by
    rw [RBNode.toList_node]
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨hmL, hmn, hmQ⟩
  -- `substitute_with(repl, repl_child)`: `m`'s right subtree takes its place.
  obtain ⟨hl1, hpar1, hside1⟩ := substituteWith_refines_right hlm
  -- Up to the node: its right subtree is now `Q.fill mr`.
  obtain ⟨a₀, P₀, S₀, hN₀⟩ := hl1.up_graft
  obtain ⟨hP₀, hS₀⟩ := RepPath.right_inv hN₀.2
  rw [hP₀, hS₀] at hN₀
  have hN := hN₀.up_right
  -- `switch_with(repl, node)`: `m` takes the node's position.
  obtain ⟨hl2, hR2, hS2, -⟩ := switchWith_refines hN hm hm0 hmpath hmt
  -- Down to the hole, at the path `eraseAt` builds.
  obtain ⟨a', P', S', hl2'⟩ := hl2.down_right.down_graft
  obtain rfl : (h m).right = a' := Rep.addr_eq hl1.1 hl2'.1
  -- The hole invariant.
  have hhole : (h m).right = head →
      parent (switchWith (substituteWith h m (h m).right) m node) (h m).right = P' ∧
        parentSide (switchWith (substituteWith h m (h m).right) m node) (h m).right = S' := by
    intro hmh
    by_cases hQr : Q = .root
    · -- `m` was the node's right child: `switch_with` writes the hole's slot `(m, Right)`.
      subst hQr
      obtain ⟨hP', hS'⟩ := RepPath.right_inv hl2'.2
      obtain ⟨hPm, hSm⟩ := RepPath.right_inv hl1.2
      have hslot := RepPath.childAt_slot hl1.2
      rw [hPm, hSm] at hslot
      simp only [childAt] at hslot
      rw [hslot] at hR2 hS2
      rw [hP', hS']
      exact ⟨hR2, hS2⟩
    · -- `m` was deeper: `switch_with` leaves the sentinel's `parent` word as `substitute_with`
      -- wrote it.
      obtain ⟨rfl, rfl⟩ := RepPath.slot_graft hQr hl1.2 hl2'.2
      have VN := hN.1.node_inv
      obtain ⟨eL, hlvh, -, -, -, -, -, -⟩ := VN.left.node_inv
      have hRne : (Q.fill mr) ≠ .nil := fill_ne_nil_of_ne_root hQr mr
      have hRh : (substituteWith h m (h m).right node).right ≠ head := fun e =>
        hRne (e ▸ VN.right).eq_nil_of_head
      have hmRn : m ≠ (substituteWith h m (h m).right node).right := fun e =>
        hmQ (e ▸ VN.right.root_mem hRh)
      have hmLn : m ≠ (substituteWith h m (h m).right node).left := fun e =>
        hmL (by rw [e, eL]; simp)
      have hmP : m ≠ parent (substituteWith h m (h m).right) node := fun e => by
        rcases hN.2.slot with hp | hp
        · exact hm (e.trans hp)
        · exact hmpath (e ▸ hp)
      have hw := switchWith_apply (substituteWith h m (h m).right) m node hmLn hmRn hmP head
      simp only [childAt] at hw
      have n₁ : head ≠ m := Ne.symm hm
      have n₂ : head ≠ (substituteWith h m (h m).right node).right := fun e => hRh e.symm
      have n₃ : head ≠ (substituteWith h m (h m).right node).left := fun e =>
        hlvh (eL.symm.trans e.symm)
      simp only [n₁, n₂, n₃, ↓reduceIte] at hw
      have hsc : (switchWith (substituteWith h m (h m).right) m node head).parent =
            (substituteWith h m (h m).right head).parent ∧
          (switchWith (substituteWith h m (h m).right) m node head).side =
            (substituteWith h m (h m).right head).side := by
        rw [hw]
        split
        · exact ⟨NodeRec.withChild_parent _ _ _, NodeRec.withChild_side _ _ _⟩
        · exact ⟨rfl, rfl⟩
      rw [← hmh] at hsc
      exact ⟨hsc.1.trans hpar1, hsc.2.trans hside1⟩
  -- The remaining hypotheses of `eraseFixup_refines`, at `eraseAt`'s path.
  have hrc : rootColour (graft Q (.right c (.node cl ll lv lr) m path)) ≠ some .red := by
    apply rootColour_ne_red_of_fill (u := .node cm .nil m mr)
    rw [fill_graft, hRQ]
    simp only [Path.fill]
    rw [red?_fill_node path c (.node cl ll lv lr) m (.node cr rl rv rr) (.node cl ll lv lr) node
      (.node cr rl rv rr)]
    exact hroot
  have hdepth : pathDepth (graft Q (.right c (.node cl ll lv lr) m path)) + 1 ≤ fuel := by
    have h₁ := pathDepth_leftmost_le (.node cr rl rv rr) (.right c (.node cl ll lv lr) m path)
    rw [leftmost_fst _ _ .root, hlm0, hpm] at h₁
    have h₂ := Nat.le_max_right (RBNode.node cl ll lv lr).depth (RBNode.node cr rl rv rr).depth
    simp only [pathDepth, RBNode.depth] at h₁ h₂ hf ⊢
    omega
  simp only [EraseAtClean, hlm0, hpm] at hclean
  -- The footprint: `substitute_with` and `switch_with` write inside the tree, then `erase_fixup`.
  have hC := (hl.2.fill hl.1).linksClosed
  have hnL : node ∈ (path.fill (.node c (.node cl ll lv lr) node (.node cr rl rv rr))).toList := by
    simp
  have hmLT : m ∈ (path.fill (.node c (.node cl ll lv lr) node (.node cr rl rv rr))).toList := by
    rw [RBTree.RBNode.Path.fill_toList, RBNode.toList_node]
    exact List.mem_append_left _
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ hmR)))
  have f₂ : Footprint head (path.fill (.node c (.node cl ll lv lr) node (.node cr rl rv rr))).toList
      h (switchWith (substituteWith h m (h m).right) m node) :=
    (Footprint.substituteWith hC hmLT (hC.child m (.inr hmLT) .right)).trans
      (Footprint.switchWith (hC.substituteWith hmLT (hC.child m (.inr hmLT) .right)) hmLT hnL)
  have hQsub : ∀ y ∈ (Q.fill mr).toList, y ∈ (RBNode.node cr rl rv rr).toList := by
    intro y hy
    rw [← hRQ]
    exact fill_toList_subset (fun z hz => by
      rw [RBNode.toList_node]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hz)) hy
  have hsub : ∀ x ∈ ((graft Q (.right c (.node cl ll lv lr) m path)).fill mr).toList,
      x ∈ (path.fill (.node c (.node cl ll lv lr) node (.node cr rl rv rr))).toList := by
    intro x hx
    rw [fill_graft] at hx
    simp only [Path.fill] at hx
    refine fill_toList_subset (fun y hy => ?_) hx
    rw [RBNode.toList_node] at hy ⊢
    rcases List.mem_append.1 hy with hy | hy
    · exact List.mem_append_left _ hy
    · refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hmR
      · exact hQsub y hy
  cases cm with
  | red =>
    have hred : (h m).red = true := hmred
    refine ⟨switchWith (substituteWith h m (h m).right) m node, ?_, ?_, f₂⟩
    · simp only [childAt] at hsd
      simp [eraseCounted, eraseCountedWith, hch, childAt, hR, hL, hrv, hlv, hsd, red, hred, hmn,
        eraseAt, hlm0]
    · simp only [eraseAt, hlm0, hpm]
      exact hl2'.2.fill hl2'.1
  | black =>
    have hred : (h m).red = false := hmred
    obtain ⟨H, hH, hT, hF⟩ := eraseFixup_refines_frame hl2' hhole (hclean rfl) hrc hdepth
    simp only [eraseFixup] at hH
    refine ⟨H, ?_, ?_, f₂.trans (hF.mono hsub)⟩
    · simp only [childAt] at hsd
      simp [eraseCounted, eraseCountedWith, hch, childAt, hR, hL, hrv, hlv, hsd, red, hred, hmn,
        hH, eraseAt, hlm0, hpm]
    · simp only [eraseAt, hlm0, hpm]
      exact hT

/-- **`erase_counted`'s `Node` branch performs `eraseAt`, within its footprint**: what
`eraseCounted_refines` says, and the branch's footprint (`Footprint`): no chain link changes,
and no record outside the sentinel and the tree's addresses, which step 4b's theorems about the
equal-key chains need. -/
theorem eraseCounted_refines_frame {fuel : Nat} {h : Heap} {head node P : Addr} {S : Side}
    {c : RBColor} {l r : RBNode Addr} {path : Path Addr}
    (hl : Located h head node P S (.node c l node r) path) (hch : chained h node = false)
    (hclean : EraseAtClean path (.node c l node r))
    (hroot : red? (path.fill (.node c l node r)) = false)
    (hf : (path.fill (.node c l node r)).depth ≤ fuel) :
    ∃ H, eraseCounted fuel h head node = some (H, .node, (eraseAt path (.node c l node r)).2) ∧
      Tree H head (eraseAt path (.node c l node r)).1 ∧
      Footprint head (path.fill (.node c l node r)).toList h H := by
  have hd := pathDepth_add_depth_le path (.node c l node r)
  have hrc := rootColour_ne_red_of_fill hroot
  cases r with
  | nil =>
    exact eraseCounted_splice_left hl hch hclean hrc
      (by simp only [RBNode.depth] at hd; omega)
  | node cr rl rv rr =>
    cases l with
    | nil =>
      exact eraseCounted_splice_right hl hch hclean hrc
        (by simp only [RBNode.depth] at hd; omega)
    | node cl ll lv lr => exact eraseCounted_successor hl hch hclean hroot (by omega)

/-- **`erase_counted`'s `Node` branch performs `eraseAt`.** Erasing a located node that is not
chained (`!chained h node`, which step 4b derives from the chains' relation:
`Groups.not_chained`, in `eraseCounted_node`) returns `Node`, `eraseAt`'s rotation count, and a
heap that represents `eraseAt`'s tree, at the node's own location: the Rust is handed the node,
where `Oris.RB.erase` finds it by key. It takes what
`erase_fixup`'s theorems take (step 3d, `eraseFixup_refines`), at the hole `eraseAt` hands
`delFix`: `EraseAtClean` (`DelFixClean` there) and a black root; the hole invariant is not a
hypothesis, since `substitute_with` and `switch_with` establish it. The black root is stated of the
whole tree: the splice cases need only the path's root colour (`eraseCounted_splice_left`,
`_splice_right`), but the two-child case at the root needs the node's own colour. Fuel at least the
tree's depth is enough, for the descent to the successor and for `erase_fixup` alike. -/
theorem eraseCounted_refines {fuel : Nat} {h : Heap} {head node P : Addr} {S : Side}
    {c : RBColor} {l r : RBNode Addr} {path : Path Addr}
    (hl : Located h head node P S (.node c l node r) path) (hch : chained h node = false)
    (hclean : EraseAtClean path (.node c l node r))
    (hroot : red? (path.fill (.node c l node r)) = false)
    (hf : (path.fill (.node c l node r)).depth ≤ fuel) :
    ∃ H, eraseCounted fuel h head node = some (H, .node, (eraseAt path (.node c l node r)).2) ∧
      Tree H head (eraseAt path (.node c l node r)).1 :=
  let ⟨H, hH, hT, _⟩ := eraseCounted_refines_frame hl hch hclean hroot hf
  ⟨H, hH, hT⟩

/-! ## Each hypothesis is needed

`CONVENTIONS.md`, § *Statements say what the doc says*: for each hypothesis about the state the
counted operations start from (the black root, `!chained`, `EraseAtClean`), a heap that meets
every other hypothesis, and on which the conclusion fails. Each is checked by the kernel
(`decide` on the concrete heap), with the sentinel at 1. The other hypotheses say what the input
is (a tree, a located node, a fresh node) or bound the fuel. -/

/-- The heap of `insertCounted_refines_needs_blackRoot`: the tree `(· 2R ·)`, a red root. -/
private def cexHeapInsRedRoot : Heap := fun a =>
  if a = 1 then { left := 2, right := 1, parent := 1 }
  else if a = 2 then { left := 1, right := 1, prev := 2, next := 2, parent := 1, red := true }
  else {}

/-- **`insertCounted_refines` needs the black root**: inserting 3 below a red root 2, the Rust's
`insert_fixup` takes the sentinel for the grandparent and rotates at it (`insFix` stops there:
`Fixup.lean`'s red-root departure). The sentinel's left link ends pointing to the sentinel
itself, so the heap represents only the empty tree, not `insert`'s tree, which holds 3. -/
theorem insertCounted_refines_needs_blackRoot :
    ∃ (fuel : Nat) (h : Heap) (head node : Addr) (T : RBNode Addr),
      Tree h head T ∧ node ≠ head ∧ node ≠ null ∧ node ∉ T.toList ∧ ¬ red? T = false ∧
      T.depth + 1 ≤ fuel ∧
      ¬ ∃ H, insertCounted compare id fuel h head node =
          some (H, (insert (fun a b => compare (id a) (id b)) T node).2) ∧
        Tree H head (insert (fun a b => compare (id a) (id b)) T node).1 := by
  refine ⟨3, cexHeapInsRedRoot, 1, 3, .node .red .nil 2 .nil, ⟨?_, by decide, by decide⟩,
    by decide, by decide, by decide, by decide, by decide, ?_⟩
  · exact .node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil
  · rintro ⟨H, e, hT⟩
    have e₁ := congrArg (Option.map fun r => (r.1 1).left) e
    have hc : (insertCounted compare id 3 cexHeapInsRedRoot 1 3).map (fun r => (r.1 1).left) =
        some 1 := by decide
    rw [hc] at e₁
    have hl : (H 1).left = 1 := by simpa using e₁.symm
    have hr := hT.1
    rw [hl] at hr
    have hm : 3 ∈ (insert (fun a b => compare (id a) (id b)) (.node .red .nil 2 .nil) 3).1.toList :=
      by decide
    rw [hr.eq_nil_of_head] at hm
    simp at hm

/-- The heap of `eraseCounted_refines_needs_notChained`: the tree `(· 2B ·)`, whose node 2 has an
equal-key duplicate 3 on its chain. -/
private def cexHeapChained : Heap := fun a =>
  if a = 1 then { left := 2, right := 1, parent := 1 }
  else if a = 2 then { left := 1, right := 1, prev := 3, next := 3, parent := 1 }
  else if a = 3 then { prev := 2, next := 2 }
  else {}

/-- **`eraseCounted_refines` needs `!chained`**: a node with an equal-key duplicate hands its
position to it (`Promote`), so `erase_counted` does not return `Node`. -/
theorem eraseCounted_refines_needs_notChained : ∃ (fuel : Nat) (h : Heap) (head node P : Addr)
    (S : Side) (c : RBColor) (l r : RBNode Addr) (path : Path Addr),
    Located h head node P S (.node c l node r) path ∧ ¬ chained h node = false ∧
      EraseAtClean path (.node c l node r) ∧ red? (path.fill (.node c l node r)) = false ∧
      (path.fill (.node c l node r)).depth ≤ fuel ∧
      ¬ ∃ H, eraseCounted fuel h head node = some (H, .node, (eraseAt path (.node c l node r)).2) ∧
        Tree H head (eraseAt path (.node c l node r)).1 := by
  refine ⟨1, cexHeapChained, 1, 2, 1, .left, .black, .nil, .nil, .root, ⟨?_, ?_⟩, by decide,
    ?_, by decide, by decide, ?_⟩
  · exact .node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil
  · exact .root (by decide) (by decide) (by decide)
  · simp only [EraseAtClean, DelFixClean, imp_self]
  · rintro ⟨H, e, -⟩
    have e₁ := congrArg (Option.map fun r => r.2.1) e
    have hc : (eraseCounted 1 cexHeapChained 1 2).map (fun r => r.2.1) = some .promote := by
      decide
    rw [hc] at e₁
    simp at e₁

/-- The heap of `eraseCounted_refines_needs_eraseAtClean`: the unbalanced tree `((· 3B ·) 2B ·)`. -/
private def cexHeapUnclean : Heap := fun a =>
  if a = 1 then { left := 2, right := 1, parent := 1 }
  else if a = 2 then { left := 3, right := 1, prev := 2, next := 2, parent := 1 }
  else if a = 3 then { left := 1, right := 1, prev := 3, next := 3, parent := 2 }
  else {}

/-- **`eraseCounted_refines` needs `EraseAtClean`**: erasing the black leaf 3, whose sibling is
empty, `erase_fixup` takes the sentinel for the sibling `w` and its second case paints it red, so
the heap is no tree at all (`delFix` takes its nil-sibling departure there). -/
theorem eraseCounted_refines_needs_eraseAtClean : ∃ (fuel : Nat) (h : Heap) (head node P : Addr)
    (S : Side) (c : RBColor) (l r : RBNode Addr) (path : Path Addr),
    Located h head node P S (.node c l node r) path ∧ chained h node = false ∧
      ¬ EraseAtClean path (.node c l node r) ∧ red? (path.fill (.node c l node r)) = false ∧
      (path.fill (.node c l node r)).depth ≤ fuel ∧
      ¬ ∃ H, eraseCounted fuel h head node = some (H, .node, (eraseAt path (.node c l node r)).2) ∧
        Tree H head (eraseAt path (.node c l node r)).1 := by
  refine ⟨3, cexHeapUnclean, 1, 3, 2, .left, .black, .nil, .nil, .left .black .root 2 .nil,
    ⟨?_, ?_⟩, by decide, ?_, by decide, by decide, ?_⟩
  · exact .node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil
  · exact .left (by decide) (by decide) (by decide) (by decide) .nil
      (.root (by decide) (by decide) (by decide))
  · simp [EraseAtClean, DelFixClean, red?]
  · rintro ⟨H, e, hT⟩
    have e₁ := congrArg (Option.map fun r => (r.1 1).red) e
    have hc : (eraseCounted 3 cexHeapUnclean 1 3).map (fun r => (r.1 1).red) = some true := by
      decide
    rw [hc] at e₁
    have hr : (H 1).red = true := by simpa using e₁.symm
    have := hT.2.2
    rw [hr] at this
    cases this

/-- The heap of `eraseCounted_refines_needs_blackRoot`: the tree
`(((· 3B ·) 6B ·) 2R (· 4B (· 5R ·)))`, a red root. -/
private def cexHeapEraseRedRoot : Heap := fun a =>
  if a = 1 then { left := 2, right := 1, parent := 1 }
  else if a = 2 then { left := 6, right := 4, prev := 2, next := 2, parent := 1, red := true }
  else if a = 3 then { left := 1, right := 1, prev := 3, next := 3, parent := 6 }
  else if a = 4 then { left := 1, right := 5, prev := 4, next := 4, parent := 2, side := .right }
  else if a = 5 then
    { left := 1, right := 1, prev := 5, next := 5, parent := 4, red := true, side := .right }
  else if a = 6 then { left := 3, right := 1, prev := 6, next := 6, parent := 2 }
  else {}

/-- The path of node 6 in `cexHeapEraseRedRoot`'s tree, for
`eraseCounted_refines_needs_blackRoot`. -/
private def cexPathEraseRedRoot : Path Addr :=
  .left .red .root 2 (.node .black .nil 4 (.node .red .nil 5 .nil))

/-- **`eraseCounted_refines` needs the black root**: erasing 6, node 3 takes its place, and
`erase_fixup`'s fourth case rotates at the red root 2. The Rust's final `make_black` lands on
the root it read on entry, 2, where `delFix`'s lands on the new root, 4 (step 3d's
`eraseFixup_cached_eq_needs_blackRoot`, reached through `erase_counted`): the heap's root 4 ends
red, `eraseAt`'s black. -/
theorem eraseCounted_refines_needs_blackRoot : ∃ (fuel : Nat) (h : Heap) (head node P : Addr)
    (S : Side) (c : RBColor) (l r : RBNode Addr) (path : Path Addr),
    Located h head node P S (.node c l node r) path ∧ chained h node = false ∧
      EraseAtClean path (.node c l node r) ∧ ¬ red? (path.fill (.node c l node r)) = false ∧
      (path.fill (.node c l node r)).depth ≤ fuel ∧
      ¬ ∃ H, eraseCounted fuel h head node = some (H, .node, (eraseAt path (.node c l node r)).2) ∧
        Tree H head (eraseAt path (.node c l node r)).1 := by
  -- `delFix` finishes at once, by the fourth case (the sibling 4 has a red child), whose tree
  -- has a black root.
  obtain ⟨r₀, hs⟩ : ∃ r₀, stage2L .red .root 2 (.node .black .nil 4 (.node .red .nil 5 .nil))
      (.node .black .nil 3 .nil) = some r₀ := by
    cases hs : stage2L .red .root 2 (.node .black .nil 4 (.node .red .nil 5 .nil))
        (.node .black .nil 3 .nil) with
    | none => exact absurd (stage2L_none hs).2 (by decide)
    | some r₀ => exact ⟨r₀, rfl⟩
  have hr₀ := stage2L_red? hs
  refine ⟨4, cexHeapEraseRedRoot, 1, 6, 2, .left, .black, .node .black .nil 3 .nil, .nil,
    cexPathEraseRedRoot, ⟨?_, ?_⟩, by decide, ?_, by decide, by decide, ?_⟩
  · exact .node (by decide) (by decide) (by decide) (by decide) (by decide)
      (.node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil) .nil
  · exact .left (by decide) (by decide) (by decide) (by decide)
      (.node (by decide) (by decide) (by decide) (by decide) (by decide) .nil
        (.node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil))
      (.root (by decide) (by decide) (by decide))
  · intro _
    simp only [cexPathEraseRedRoot, DelFixClean, red?_black, Bool.false_eq_true, ne_eq,
      reduceCtorEq, not_false_eq_true, hs, true_and, false_or, false_implies]
  · rintro ⟨H, e, hT⟩
    have e₁ := congrArg (Option.map fun r => (r.1 (r.1 1).left).red) e
    have hc : (eraseCounted 4 cexHeapEraseRedRoot 1 6).map (fun r => (r.1 (r.1 1).left).red) =
        some true := by decide
    rw [hc] at e₁
    have hroot : red H (H 1).left = true := by simpa [red] using e₁.symm
    rw [Rep.red_eq hT.1 hT.2.2] at hroot
    simp only [eraseAt, cexPathEraseRedRoot, delFix_left_black_some rfl hs, hr₀] at hroot
    cases hroot

end Heap

end Oris.RB
