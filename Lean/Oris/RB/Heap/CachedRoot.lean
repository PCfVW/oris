-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.RB.Heap.EraseFixup

/-!
# Step 3d: the cached root

`Lean/docs/heap-layer.md`, §4, theorem 5, and §6. `rbtree.rs`'s `erase_fixup` reads the root once,
on entry (`let root = NodeBase::child(head, Side::Left)`), and uses that value in its loop test and
for the fourth case's `cur = root`; `Cpp/hpha.cpp`'s re-reads `mHead.child(LEFT)` at each use. The
model has both: `eraseFixup` and `eraseFixupHpha` (`Heap/Model.lean`). `eraseFixup_cached_eq`
proves that they return the same heap, every field of every address, and the same rotation count,
on every input step 3c's theorem takes, in a tree with a black root. So what step 3c proves about
HPHA's reading holds for the Rust's: `eraseFixup_refines` and `eraseFixup_refines_depth`, and,
for step 4b, `eraseFixup_refines_frame`, which adds the footprint (`Heap/Footprint.lean`).

**Why the readings agree.** The step lemmas of `Heap/EraseFixup.lean` are stated for either
reading, so both loops take the same branch at every iteration while the root read on entry is
still the root. The root changes only when the first or the fourth case rotates at `p` and `p` is
the root:
- after the first case, the second climbs to `p`, now red, and both loops stop on its colour;
- after the fourth case, both loops stop at once, the Rust's at the root read on entry, HPHA's at
  the root as it is then, and their final `make_black`s leave the same heap
  (`finish_makeBlack_eq`): if `p` was not the root, the root has not moved, so both are the same
  address (`Located.root_eq`); if it was, both are already black, `p` because the fourth case made
  it black (`finishHeap_red`), the new root because it took the colour of the tree's root, black
  (or black from the first case) (`Located.root_red`), and `make_black` of a black node changes
  nothing (`makeBlack_eq_self`).

**The black root is needed.** When the fourth case rotates at a red root with no first case
before it, the Rust's final `make_black` lands on the old `p`, just made black, and HPHA's on the
new root, which took `p`'s red: the heaps differ (`Lean/docs/audits/2026-11-21-fresh-eyes/`,
`scratch/redroot.lean`). The tree the Rust's `erase_fixup` works on has a black root.

**So are the others.** Without `DelFixClean`, or with a scratch `parent` word that is not the
hole's, the two readings can also return different heaps. The last section proves it for each of
the three hypotheses (`eraseFixup_cached_eq_needs_delFixClean`, `_needs_hole`, `_needs_blackRoot`),
on the smallest counterexamples that a search of every tree of up to 6 nodes found (the note's §6;
the search: `Lean/docs/evidence/2026-12-06-cached-root/`).

There is no fuel hypothesis: the two loops run the same iterations, so they run out of fuel
together.
-/

namespace Oris.RB

namespace Heap

open RBTree (RBNode RBColor)
open RBTree.RBNode (Path)

/-! ## The two final `make_black`s -/

/-- The third and fourth cases leave `p` black: `make_black(p)`, then a colour write that is
either elsewhere or `make_black` again, then a rotation, which changes no colour. About the proof
device `finishHeap` (`Heap/EraseFixup.lean`). -/
theorem finishHeap_red (h : Heap) (p w : Addr) (s : Side) :
    red (finishHeap h p w s).1 p = false := by
  have key : ∀ (h₁ : Heap) (z : Addr),
      red (rotateAt (makeBlack (makeBlack h₁ p) z) p s) p = false := by
    intro h₁ z
    show (rotateAt _ p s p).red = false
    rw [rotateAt_red]
    by_cases e : p = z
    · rw [← e]
      exact setColour_red_eq _ _ _
    · show (setColour _ z false p).red = false
      rw [setColour_red_ne _ _ _ e]
      exact setColour_red_eq _ _ _
  cases h3 : red h (childAt h w s.other)
  · simp only [finishHeap, h3, Bool.not_false, ↓reduceIte]
    exact key _ _
  · simp only [finishHeap, h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact key _ _

/-- **The two final `make_black`s agree.** `H` is the heap after the fourth case, which left `L`,
a subtree with colour `c` at its top, at `pp`; `y` is a black address of `H` (that case's `p`),
and `root₀` the root the Rust read on entry. If `root₀` is still the root, both writes land on the
same address; if `root₀` is `y` and the whole tree's root is black, neither changes anything. -/
theorem finish_makeBlack_eq {H : Heap} {head v Q y root₀ : Addr} {T : Side} {c : RBColor}
    {l r : RBNode Addr} {pp : Path Addr}
    (L : Located H head v Q T (.node c l v r) pp) (hy : red H y = false)
    (h0 : root₀ = (H head).left ∨ (root₀ = y ∧ (rootColour pp).getD c = .black)) :
    makeBlack H root₀ = makeBlack H (childAt H head .left) := by
  rcases h0 with h0 | ⟨h0, hc⟩
  · rw [h0]
    rfl
  · have hR : red H (H head).left = false := by
      rw [L.root_red, hc]
      rfl
    rw [h0, makeBlack_eq_self hy]
    exact (makeBlack_eq_self hR).symm

/-- `finish_makeBlack_eq` after the third and fourth cases alone, as the two loops' exits read
the root (`rootOf`): `L` is at `p`'s own path `pp`, with `p`'s colour `pc`, which is black if `p`
is the root. -/
theorem finish_exit_eq {H : Heap} {head v Q y root₀ : Addr} {T : Side} {pc : RBColor}
    {l r : RBNode Addr} {pp : Path Addr}
    (L : Located H head v Q T (.node pc l v r) pp) (hy : red H y = false)
    (hroot₀ : root₀ = (rootValue pp).getD y) (hc : (rootColour pp).getD pc ≠ .red) :
    makeBlack H (rootOf head false root₀ H) = makeBlack H (rootOf head true root₀ H) := by
  show makeBlack H root₀ = makeBlack H (childAt H head .left)
  refine finish_makeBlack_eq L hy ?_
  by_cases hpp : pp = .root
  · subst hpp
    refine .inr ⟨by rw [hroot₀]; rfl, ?_⟩
    cases e : (rootColour (Path.root : Path Addr)).getD pc with
    | red => exact absurd e hc
    | black => rfl
  · refine .inl ?_
    rw [hroot₀, L.root_eq]
    exact rootValue_getD hpp _ _

/-- `finish_makeBlack_eq` after the first case, then the third and fourth, as the two loops'
exits read the root (`rootOf`): the first case put `p` one level down, under `w`, now black, so
`L` is at a path `pp'` one step longer than `p`'s old path `pp`, with `w` (black) at its new
step. -/
theorem case1_finish_exit_eq {H : Heap} {head v Q y wv root₀ : Addr} {T : Side} {c : RBColor}
    {l r : RBNode Addr} {pp pp' : Path Addr}
    (L : Located H head v Q T (.node c l v r) pp') (hy : red H y = false)
    (hroot₀ : root₀ = (rootValue pp).getD y)
    (hv : rootValue pp' = some ((rootValue pp).getD wv))
    (hcol : rootColour pp' = some ((rootColour pp).getD .black)) :
    makeBlack H (rootOf head false root₀ H) = makeBlack H (rootOf head true root₀ H) := by
  show makeBlack H root₀ = makeBlack H (childAt H head .left)
  refine finish_makeBlack_eq L hy ?_
  by_cases hpp : pp = .root
  · subst hpp
    refine .inr ⟨by rw [hroot₀]; rfl, ?_⟩
    rw [hcol]
    rfl
  · refine .inl ?_
    rw [hroot₀, L.root_eq, hv, Option.getD_some]
    exact rootValue_getD hpp _ _

/-! ## The theorems -/

/-- **The cached root, in the loop** (step 3d; the note's §4, theorem 5). From a located subtree
`x` at `path` (`x` empty when `cur` is the sentinel) with the hole invariant and `DelFixClean`,
as for step 3c's `eraseFixupLoop_refines`, in a tree whose root is black (`rootColour path ≠ some
.red`), the loop reading the root once (`root₀`, the root on entry) and the loop re-reading it
return the same result: the same heap and the same rotation count, or both `none`. -/
theorem eraseFixupLoop_cached_eq (head root₀ : Addr) : ∀ (fuel : Nat) {h : Heap} {cur P : Addr}
    {S : Side} {x : RBNode Addr} {path : Path Addr} (rot : Nat),
    Located h head cur P S x path → (cur = head → parent h cur = P ∧ parentSide h cur = S) →
    DelFixClean path x → rootColour path ≠ some .red → root₀ = (h head).left →
    eraseFixupLoop head false root₀ fuel h cur rot = eraseFixupLoop head true root₀ fuel h cur rot
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => by rw [eraseFixupLoop_zero, eraseFixupLoop_zero]
  | fuel + 1, h, cur, P, S, x, path, rot, hl, hhole, hc, hroot, hr₀ => by
    -- The hole invariant: for a real `cur`, `Rep` gives its slot; for the sentinel, the scratch.
    obtain ⟨hP, hS⟩ : parent h cur = P ∧ parentSide h cur = S := by
      by_cases hch : cur = head
      · exact hhole hch
      · exact hl.1.root_fields (hl.1.root_mem hch)
    have hhead := hl.2.head_red
    have hrx : red h cur = red? x := hl.1.red_eq hhead
    -- A red `cur` ends both loops.
    by_cases hr : red? x = true
    · rw [eraseFixupLoop_exit (.inl (hrx.trans hr)), eraseFixupLoop_exit (.inl (hrx.trans hr))]
    have hr' : red? x = false := by simpa using hr
    have hb : red h cur = false := hrx.trans hr'
    cases path with
    | root =>
      -- `cur` is the root, as both readings read it: both loops end.
      have hcr : cur = (h head).left := (hl.eq_root_iff).2 rfl
      rw [eraseFixupLoop_exit (.inr (show cur = rootOf head false root₀ h from hcr.trans hr₀.symm)),
        eraseFixupLoop_exit (.inr (show cur = rootOf head true root₀ h from hcr))]
    | left pc pp y w =>
      obtain ⟨e₁, e₂⟩ := hl.2.left_inv
      subst e₁ e₂
      have hne : cur ≠ (h head).left := fun e => nomatch (hl.eq_root_iff).1 e
      have hneF : cur ≠ rootOf head false root₀ h := fun e => hne (e.trans hr₀)
      have hneT : cur ≠ rootOf head true root₀ h := hne
      have Lp := hl.up_left
      have hroot₀ : root₀ = (rootValue pp).getD P := hr₀.trans Lp.root_eq
      cases w with
      | nil => simp [DelFixClean, hr'] at hc
      | node cw wl wv wr =>
        have Lw := Lp.down_right
        have hwv : (h P).right = wv := Lw.1.node_inv.eq
        have hcw : red h (childAt h P Side.left.other) = red? (RBNode.node cw wl wv wr) := by
          show red h (h P).right = _; exact Lw.1.red_eq hhead
        cases cw with
        | red =>
          -- The first case, then the second (and an exit) or the finish.
          have hcl : wl ≠ .nil := by simpa [DelFixClean, hr'] using hc
          obtain ⟨hsib, L1⟩ := case1_left Lp
          obtain ⟨cl, al, av, bl, rfl⟩ : ∃ cl al av bl, wl = .node cl al av bl := by
            match wl, hcl with
            | .node cl al av bl, _ => exact ⟨cl, al, av, bl, rfl⟩
          have hw : red h (childAt h P Side.left.other) = true := hcw
          have hw' : childAt h P Side.left.other = wv := hwv
          have L1d := L1.down_right
          have hav : case1Sibling h P wv .left = av := hsib.trans L1d.1.node_inv.eq
          obtain ⟨-, -, -, -, -, -, hal, hbl⟩ := L1d.1.node_inv
          have hral : red (case1Heap h P wv .left)
              (childAt (case1Heap h P wv .left) av .left) = red? al := hal.red_eq L1.2.head_red
          have hrbl : red (case1Heap h P wv .left)
              (childAt (case1Heap h P wv .left) av .right) = red? bl := hbl.red_eq L1.2.head_red
          cases hs : stage2L .red (.left .black pp wv wr) P (.node cl al av bl) x with
          | none =>
            -- The second case on the new sibling; `p`, now red, then ends both loops.
            obtain ⟨h1, h2⟩ := stage2L_none hs
            rw [eraseFixupLoop_case1_case2 hb hneF hP hS hw
                (by rw [hw', hav]; exact hral.trans h1) (by rw [hw', hav]; exact hrbl.trans h2),
              eraseFixupLoop_case1_case2 hb hneT hP hS hw
                (by rw [hw', hav]; exact hral.trans h1) (by rw [hw', hav]; exact hrbl.trans h2),
              hw', hav]
            have hred : red (makeRed (case1Heap h P wv .left) av) P = true :=
              (case2_left L1).1.node_inv.red
            cases fuel with
            | zero => rw [eraseFixupLoop_zero, eraseFixupLoop_zero]
            | succ f => rw [eraseFixupLoop_exit (.inl hred), eraseFixupLoop_exit (.inl hred)]
          | some r =>
            -- The third (if needed) and fourth cases, then both loops end.
            have hnb := stage2L_some hs
            rw [eraseFixupLoop_case1_finish hb hneF hP hS hw
                (by rw [hw', hav]; rw [hral, hrbl]; exact hnb),
              eraseFixupLoop_case1_finish hb hneT hP hS hw
                (by rw [hw', hav]; rw [hral, hrbl]; exact hnb),
              hw', hav]
            cases fuel with
            | zero => rw [eraseFixupLoop_zero, eraseFixupLoop_zero]
            | succ f =>
              rw [eraseFixupLoop_exit (.inr rfl), eraseFixupLoop_exit (.inr rfl)]
              obtain ⟨l, v, r', L, -⟩ := finish_left_located L1 hs
              rw [case1_finish_exit_eq (wv := wv) L (finishHeap_red _ _ _ _) hroot₀
                (by simp only [rootValue]) (by simp only [rootColour])]
        | black =>
          have hw : red h (childAt h P Side.left.other) = false := hcw
          have hw' : childAt h P Side.left.other = wv := hwv
          obtain ⟨-, -, -, -, -, -, hwl, hwr⟩ := Lw.1.node_inv
          have hrwl : red h (childAt h wv .left) = red? wl := hwl.red_eq hhead
          have hrwr : red h (childAt h wv .right) = red? wr := hwr.red_eq hhead
          cases hs : stage2L pc pp P (.node .black wl wv wr) x with
          | none =>
            -- The second case: `w` made red, both loops climb to `p`.
            obtain ⟨h1, h2⟩ := stage2L_none hs
            rw [eraseFixupLoop_case2 hb hneF hP hS hw (by rw [hw']; exact hrwl.trans h1)
                (by rw [hw']; exact hrwr.trans h2),
              eraseFixupLoop_case2 hb hneT hP hS hw (by rw [hw']; exact hrwl.trans h1)
                (by rw [hw']; exact hrwr.trans h2), hw']
            have hcl : DelFixClean pp (.node pc x P (.node .red wl wv wr)) := by
              simp only [DelFixClean, hr', Bool.false_eq_true, false_or] at hc
              exact hc.2 hs
            have L2 := case2_left Lp
            exact eraseFixupLoop_cached_eq head root₀ fuel rot L2
              (fun e => absurd e Lp.1.node_inv.ne_head) hcl (rootColour_up_left hroot)
              (hroot₀.trans L2.root_eq.symm)
          | some r =>
            -- The third (if needed) and fourth cases, then both loops end.
            have hnb := stage2L_some hs
            rw [eraseFixupLoop_finish hb hneF hP hS hw (by rw [hw']; rw [hrwl, hrwr]; exact hnb),
              eraseFixupLoop_finish hb hneT hP hS hw (by rw [hw']; rw [hrwl, hrwr]; exact hnb),
              hw']
            cases fuel with
            | zero => rw [eraseFixupLoop_zero, eraseFixupLoop_zero]
            | succ f =>
              rw [eraseFixupLoop_exit (.inr rfl), eraseFixupLoop_exit (.inr rfl)]
              obtain ⟨l, v, r', L, -⟩ := finish_left_located Lp hs
              rw [finish_exit_eq L (finishHeap_red _ _ _ _) hroot₀
                (by simpa only [rootColour, ne_eq, Option.some.injEq] using hroot)]
    | right pc w y pp =>
      obtain ⟨e₁, e₂⟩ := hl.2.right_inv
      subst e₁ e₂
      have hne : cur ≠ (h head).left := fun e => nomatch (hl.eq_root_iff).1 e
      have hneF : cur ≠ rootOf head false root₀ h := fun e => hne (e.trans hr₀)
      have hneT : cur ≠ rootOf head true root₀ h := hne
      have Lp := hl.up_right
      have hroot₀ : root₀ = (rootValue pp).getD P := hr₀.trans Lp.root_eq
      cases w with
      | nil => simp [DelFixClean, hr'] at hc
      | node cw wl wv wr =>
        have Lw := Lp.down_left
        have hwv : (h P).left = wv := Lw.1.node_inv.eq
        have hcw : red h (childAt h P Side.right.other) = red? (RBNode.node cw wl wv wr) := by
          show red h (h P).left = _; exact Lw.1.red_eq hhead
        cases cw with
        | red =>
          -- The first case, then the second (and an exit) or the finish.
          have hcl : wr ≠ .nil := by simpa [DelFixClean, hr'] using hc
          obtain ⟨hsib, L1⟩ := case1_right Lp
          obtain ⟨cl, al, av, bl, rfl⟩ : ∃ cl al av bl, wr = .node cl al av bl := by
            match wr, hcl with
            | .node cl al av bl, _ => exact ⟨cl, al, av, bl, rfl⟩
          have hw : red h (childAt h P Side.right.other) = true := hcw
          have hw' : childAt h P Side.right.other = wv := hwv
          have L1d := L1.down_left
          have hav : case1Sibling h P wv .right = av := hsib.trans L1d.1.node_inv.eq
          obtain ⟨-, -, -, -, -, -, hal, hbl⟩ := L1d.1.node_inv
          have hral : red (case1Heap h P wv .right)
              (childAt (case1Heap h P wv .right) av .left) = red? al := hal.red_eq L1.2.head_red
          have hrbl : red (case1Heap h P wv .right)
              (childAt (case1Heap h P wv .right) av .right) = red? bl := hbl.red_eq L1.2.head_red
          cases hs : stage2R .red (.right .black wl wv pp) P (.node cl al av bl) x with
          | none =>
            -- The second case on the new sibling; `p`, now red, then ends both loops.
            obtain ⟨h1, h2⟩ := stage2R_none hs
            rw [eraseFixupLoop_case1_case2 hb hneF hP hS hw
                (by rw [hw', hav]; exact hral.trans h1) (by rw [hw', hav]; exact hrbl.trans h2),
              eraseFixupLoop_case1_case2 hb hneT hP hS hw
                (by rw [hw', hav]; exact hral.trans h1) (by rw [hw', hav]; exact hrbl.trans h2),
              hw', hav]
            have hred : red (makeRed (case1Heap h P wv .right) av) P = true :=
              (case2_right L1).1.node_inv.red
            cases fuel with
            | zero => rw [eraseFixupLoop_zero, eraseFixupLoop_zero]
            | succ f => rw [eraseFixupLoop_exit (.inl hred), eraseFixupLoop_exit (.inl hred)]
          | some r =>
            -- The third (if needed) and fourth cases, then both loops end.
            have hnb := stage2R_some hs
            rw [eraseFixupLoop_case1_finish hb hneF hP hS hw
                (by rw [hw', hav]; rw [hral, hrbl]; exact hnb),
              eraseFixupLoop_case1_finish hb hneT hP hS hw
                (by rw [hw', hav]; rw [hral, hrbl]; exact hnb),
              hw', hav]
            cases fuel with
            | zero => rw [eraseFixupLoop_zero, eraseFixupLoop_zero]
            | succ f =>
              rw [eraseFixupLoop_exit (.inr rfl), eraseFixupLoop_exit (.inr rfl)]
              obtain ⟨l, v, r', L, -⟩ := finish_right_located L1 hs
              rw [case1_finish_exit_eq (wv := wv) L (finishHeap_red _ _ _ _) hroot₀
                (by simp only [rootValue]) (by simp only [rootColour])]
        | black =>
          have hw : red h (childAt h P Side.right.other) = false := hcw
          have hw' : childAt h P Side.right.other = wv := hwv
          obtain ⟨-, -, -, -, -, -, hwl, hwr⟩ := Lw.1.node_inv
          have hrwl : red h (childAt h wv .left) = red? wl := hwl.red_eq hhead
          have hrwr : red h (childAt h wv .right) = red? wr := hwr.red_eq hhead
          cases hs : stage2R pc pp P (.node .black wl wv wr) x with
          | none =>
            -- The second case: `w` made red, both loops climb to `p`.
            obtain ⟨h1, h2⟩ := stage2R_none hs
            rw [eraseFixupLoop_case2 hb hneF hP hS hw (by rw [hw']; exact hrwl.trans h1)
                (by rw [hw']; exact hrwr.trans h2),
              eraseFixupLoop_case2 hb hneT hP hS hw (by rw [hw']; exact hrwl.trans h1)
                (by rw [hw']; exact hrwr.trans h2), hw']
            have hcl : DelFixClean pp (.node pc (.node .red wl wv wr) P x) := by
              simp only [DelFixClean, hr', Bool.false_eq_true, false_or] at hc
              exact hc.2 hs
            have L2 := case2_right Lp
            exact eraseFixupLoop_cached_eq head root₀ fuel rot L2
              (fun e => absurd e Lp.1.node_inv.ne_head) hcl (rootColour_up_right hroot)
              (hroot₀.trans L2.root_eq.symm)
          | some r =>
            -- The third (if needed) and fourth cases, then both loops end.
            have hnb := stage2R_some hs
            rw [eraseFixupLoop_finish hb hneF hP hS hw (by rw [hw']; rw [hrwl, hrwr]; exact hnb),
              eraseFixupLoop_finish hb hneT hP hS hw (by rw [hw']; rw [hrwl, hrwr]; exact hnb),
              hw']
            cases fuel with
            | zero => rw [eraseFixupLoop_zero, eraseFixupLoop_zero]
            | succ f =>
              rw [eraseFixupLoop_exit (.inr rfl), eraseFixupLoop_exit (.inr rfl)]
              obtain ⟨l, v, r', L, -⟩ := finish_right_located Lp hs
              rw [finish_exit_eq L (finishHeap_red _ _ _ _) hroot₀
                (by simpa only [rootColour, ne_eq, Option.some.injEq] using hroot)]

/-- **The cached root** (step 3d; the note's §4, theorem 5, and §6): `rbtree.rs`'s
`erase_fixup`, reading the root once, and `Cpp/hpha.cpp`'s, re-reading it, return the same heap
and the same rotation count, on every input of `eraseFixupHpha_refines`, in a tree with a black
root, with any fuel. -/
theorem eraseFixup_cached_eq {fuel : Nat} {h : Heap} {head cur P : Addr} {S : Side}
    {x : RBNode Addr} {path : Path Addr} (hl : Located h head cur P S x path)
    (hhole : cur = head → parent h cur = P ∧ parentSide h cur = S) (hc : DelFixClean path x)
    (hroot : rootColour path ≠ some .red) :
    eraseFixup fuel h head cur = eraseFixupHpha fuel h head cur :=
  eraseFixupLoop_cached_eq head (childAt h head .left) fuel 0 hl hhole hc hroot rfl

/-- **The heap-level `erase_fixup`, the Rust's reading, performs `delFix`, within its
footprint**: step 3c's `eraseFixupHpha_refines_frame`, through `eraseFixup_cached_eq`, for a tree
with a black root. -/
theorem eraseFixup_refines_frame {fuel : Nat} {h : Heap} {head cur P : Addr} {S : Side}
    {x : RBNode Addr} {path : Path Addr} (hl : Located h head cur P S x path)
    (hhole : cur = head → parent h cur = P ∧ parentSide h cur = S) (hc : DelFixClean path x)
    (hroot : rootColour path ≠ some .red) (hf : pathDepth path + 1 ≤ fuel) :
    ∃ H, eraseFixup fuel h head cur = some (H, (delFix path x).2) ∧
      Tree H head (delFix path x).1 ∧ Footprint head (path.fill x).toList h H := by
  rw [eraseFixup_cached_eq hl hhole hc hroot]
  exact eraseFixupHpha_refines_frame hl hhole hc hf

/-- **The heap-level `erase_fixup`, the Rust's reading, performs `delFix`**: step 3c's
`eraseFixupHpha_refines`, through `eraseFixup_cached_eq`, for a tree with a black root. -/
theorem eraseFixup_refines {fuel : Nat} {h : Heap} {head cur P : Addr} {S : Side}
    {x : RBNode Addr} {path : Path Addr} (hl : Located h head cur P S x path)
    (hhole : cur = head → parent h cur = P ∧ parentSide h cur = S) (hc : DelFixClean path x)
    (hroot : rootColour path ≠ some .red) (hf : pathDepth path + 1 ≤ fuel) :
    ∃ H, eraseFixup fuel h head cur = some (H, (delFix path x).2) ∧
      Tree H head (delFix path x).1 := by
  rw [eraseFixup_cached_eq hl hhole hc hroot]
  exact eraseFixupHpha_refines hl hhole hc hf

/-- **The fuel theorem for the Rust's reading**: fuel at least the depth of the tree
`erase_fixup` starts from, plus one, suffices (`eraseFixupHpha_refines_depth`, through
`eraseFixup_cached_eq`). -/
theorem eraseFixup_refines_depth {fuel : Nat} {h : Heap} {head cur P : Addr} {S : Side}
    {x : RBNode Addr} {path : Path Addr} (hl : Located h head cur P S x path)
    (hhole : cur = head → parent h cur = P ∧ parentSide h cur = S) (hc : DelFixClean path x)
    (hroot : rootColour path ≠ some .red) (hf : (path.fill x).depth + 1 ≤ fuel) :
    ∃ H, eraseFixup fuel h head cur = some (H, (delFix path x).2) ∧
      Tree H head (delFix path x).1 := by
  rw [eraseFixup_cached_eq hl hhole hc hroot]
  exact eraseFixupHpha_refines_depth hl hhole hc hf

/-! ## Each hypothesis is needed

For each hypothesis of `eraseFixup_cached_eq` but the located subtree, a concrete heap that meets
every other hypothesis and on which the two readings return different heaps, with fuel the depth
of the tree plus one, the bound of `eraseFixup_refines_depth` (so the difference is not the fuel
running out). Each heap is a tree of 3 or 4 nodes, at addresses from 2, with the sentinel at 1;
`prev` and `next` are the node itself, as for a node with no equal-key duplicates. The heaps are
compared at one node's colour bit. -/

/-- The counterexample of `eraseFixup_cached_eq_needs_delFixClean`: the tree
`((· 2R ·) 3B ((· 4B ·) 5B ·))`, unbalanced, with the sentinel's scratch naming the hole left of 4,
whose sibling is empty. -/
private def cexHeapClean : Heap := fun a =>
  if a = 1 then { left := 3, right := 1, parent := 4, side := .left }
  else if a = 2 then { left := 1, right := 1, prev := 2, next := 2, parent := 3, red := true }
  else if a = 3 then { left := 2, right := 5, prev := 3, next := 3, parent := 1 }
  else if a = 4 then { left := 1, right := 1, prev := 4, next := 4, parent := 5 }
  else if a = 5 then { left := 4, right := 1, prev := 5, next := 5, parent := 3, side := .right }
  else {}

/-- The path of the hole left of 4 in `cexHeapClean`'s tree. -/
private def cexPathClean : Path Addr :=
  .left .black (.left .black (.right .black (.node .red .nil 2 .nil) 3 .root) 5 .nil) 4 .nil

/-- **`DelFixClean` is needed**: without it, on an unbalanced tree whose hole has an empty sibling,
the two readings differ (node 2 ends red in the Rust's, black in HPHA's, after three rotations in
each). -/
theorem eraseFixup_cached_eq_needs_delFixClean : ∃ (fuel : Nat) (h : Heap) (head cur P : Addr)
    (S : Side) (x : RBNode Addr) (path : Path Addr),
    Located h head cur P S x path ∧ (cur = head → parent h cur = P ∧ parentSide h cur = S) ∧
      rootColour path ≠ some .red ∧ ¬ DelFixClean path x ∧
      eraseFixup fuel h head cur ≠ eraseFixupHpha fuel h head cur := by
  refine ⟨4, cexHeapClean, 1, 1, 4, .left, .nil, cexPathClean, ⟨.nil, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact .left (by decide) (by decide) (by decide) (by decide) .nil
      (.left (by decide) (by decide) (by decide) (by decide) .nil
        (.right (by decide) (by decide) (by decide) (by decide)
          (.node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil)
          (.root (by decide) (by decide) (by decide))))
  · intro _
    exact ⟨by decide, by decide⟩
  · simp only [cexPathClean, rootColour, Option.getD_none, Option.getD_some, ne_eq,
      Option.some.injEq, reduceCtorEq, not_false_eq_true]
  · simp only [cexPathClean, DelFixClean, red?, Bool.false_eq_true, ne_eq, not_true_eq_false,
      or_self, imp_false, false_and, not_false_eq_true]
  · intro e
    have e₂ := congrArg (fun o => o.map fun r => (r.1 2).red) e
    revert e₂
    decide

/-- The counterexample of `eraseFixup_cached_eq_needs_hole`: the tree `(· 2B (· 3B (· 4R ·)))`,
with the sentinel's scratch naming its own right side instead of the hole left of 2. -/
private def cexHeapHole : Heap := fun a =>
  if a = 1 then { left := 2, right := 1, parent := 1, side := .right }
  else if a = 2 then { left := 1, right := 3, prev := 2, next := 2, parent := 1 }
  else if a = 3 then { left := 1, right := 4, prev := 3, next := 3, parent := 2, side := .right }
  else if a = 4 then
    { left := 1, right := 1, prev := 4, next := 4, parent := 3, red := true, side := .right }
  else {}

/-- The path of the hole left of 2 in `cexHeapHole`'s tree. -/
private def cexPathHole : Path Addr :=
  .left .black .root 2 (.node .black .nil 3 (.node .red .nil 4 .nil))

/-- **The hole invariant is needed**: with a scratch `parent` word that does not name the hole,
the two readings differ (node 4 ends red in the Rust's, black in HPHA's, after two rotations in
each). -/
theorem eraseFixup_cached_eq_needs_hole : ∃ (fuel : Nat) (h : Heap) (head cur P : Addr)
    (S : Side) (x : RBNode Addr) (path : Path Addr),
    Located h head cur P S x path ∧ ¬ (cur = head → parent h cur = P ∧ parentSide h cur = S) ∧
      DelFixClean path x ∧ rootColour path ≠ some .red ∧
      eraseFixup fuel h head cur ≠ eraseFixupHpha fuel h head cur := by
  refine ⟨4, cexHeapHole, 1, 1, 2, .left, .nil, cexPathHole, ⟨.nil, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact .left (by decide) (by decide) (by decide) (by decide)
      (.node (by decide) (by decide) (by decide) (by decide) (by decide) .nil
        (.node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil))
      (.root (by decide) (by decide) (by decide))
  · decide
  · simp only [cexPathHole, DelFixClean, red?, Bool.false_eq_true, ne_eq, reduceCtorEq,
      not_false_eq_true, implies_true, and_self, or_true]
  · simp only [cexPathHole, rootColour, Option.getD_none, ne_eq, Option.some.injEq, reduceCtorEq,
      not_false_eq_true]
  · intro e
    have e₄ := congrArg (fun o => o.map fun r => (r.1 4).red) e
    revert e₄
    decide

/-- The counterexample of `eraseFixup_cached_eq_needs_blackRoot`: the tree
`((· 3B ·) 2R (· 4B (· 5R ·)))`, whose root is red, `cur` being 3 (the module doc's red-root
case; the audit of 2026-11-21's `scratch/redroot.lean`). -/
private def cexHeapRedRoot : Heap := fun a =>
  if a = 1 then { left := 2, right := 1, parent := 1 }
  else if a = 2 then { left := 3, right := 4, prev := 2, next := 2, parent := 1, red := true }
  else if a = 3 then { left := 1, right := 1, prev := 3, next := 3, parent := 2 }
  else if a = 4 then { left := 1, right := 5, prev := 4, next := 4, parent := 2, side := .right }
  else if a = 5 then
    { left := 1, right := 1, prev := 5, next := 5, parent := 4, red := true, side := .right }
  else {}

/-- The path of node 3 in `cexHeapRedRoot`'s tree. -/
private def cexPathRedRoot : Path Addr :=
  .left .red .root 2 (.node .black .nil 4 (.node .red .nil 5 .nil))

/-- **The black root is needed**: on a red root, when the fourth case rotates at the root with no
first case before it, the two readings differ (node 4, the new root, which took the root's red,
stays red in the Rust's reading and ends black in HPHA's). -/
theorem eraseFixup_cached_eq_needs_blackRoot : ∃ (fuel : Nat) (h : Heap) (head cur P : Addr)
    (S : Side) (x : RBNode Addr) (path : Path Addr),
    Located h head cur P S x path ∧ (cur = head → parent h cur = P ∧ parentSide h cur = S) ∧
      DelFixClean path x ∧ ¬ rootColour path ≠ some .red ∧
      eraseFixup fuel h head cur ≠ eraseFixupHpha fuel h head cur := by
  refine ⟨4, cexHeapRedRoot, 1, 3, 2, .left, .node .black .nil 3 .nil, cexPathRedRoot,
    ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact .node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil
  · exact .left (by decide) (by decide) (by decide) (by decide)
      (.node (by decide) (by decide) (by decide) (by decide) (by decide) .nil
        (.node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil))
      (.root (by decide) (by decide) (by decide))
  · decide
  · simp only [cexPathRedRoot, DelFixClean, red?, Bool.false_eq_true, ne_eq, reduceCtorEq,
      not_false_eq_true, implies_true, and_self, or_true]
  · simp only [cexPathRedRoot, rootColour, Option.getD_none, ne_eq, not_true_eq_false,
      not_false_eq_true]
  · intro e
    have e₄ := congrArg (fun o => o.map fun r => (r.1 4).red) e
    revert e₄
    decide

end Heap

end Oris.RB
