-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Rd
import Oris.RB.Heap.Chains

/-!
# The list ring: theorem 3

Step 3a of the memory layer (`Lean/docs/memory-layer.md`, §4 theorem 3 and §11). `list.rs`'s
`ListLink::link_before` and `ListLink::unlink`, under `IntrusiveList::push_back` and
`unlink_node`, keep a ring of two-word links whose elements are the expected list. It is the
two-word counterpart of the heap layer's chains (`Heap/Chains.lean`, `Linked`).

- **The relation.** `RingLinked m l`: along `l`, each link's `next` is the one after it, whose
  `prev` points back. `Ring m h xs`: the ring from the sentinel `h` through `xs` and back.
  `ListRing m xs`, the list's state: fresh (the sentinel's `prev` null, as `Tree::new` leaves
  it: `head_ptr`'s own test, after which it self-links the sentinel) with no element, or a ring
  through `xs`; the elements pairwise apart (`LinkApart`: their words do not overlap) and arena
  addresses, so apart from the sentinel `listHead` too (`ListRing.apart_head`).
- **The link operations on a ring**: `linkBefore_ring` (a link added before the sentinel, at the
  end) and `linkUnlink_ring` (an element taken out).
- **The headline theorems**: `pushBack_spec` and `unlinkNode_spec`, each with what it leaves
  alone (`pushBack_frame`, `unlinkNode_frame`: every word but the ones written reads as before).
- **Each hypothesis about the starting state is needed**: `pushBack_spec_needs_listRing`,
  `pushBack_spec_needs_apart` (a node overlapping an element's words breaks the ring) and
  `unlinkNode_spec_needs_member` (unlinking a link that is not in the ring, whose words are
  stale, breaks it), each on a concrete memory.
-/

namespace Oris.Mem

open Oris.RB.Heap (Addr null exists_concat_of_ne_nil nodup_concat_iff nodup_around)

/-! ## The relation -/

section Defs

variable {σ : Type} [WordMem σ]

/-- **Two links are apart**: their two-word records do not overlap. -/
def LinkApart (x y : Addr) : Prop := x + 16 ≤ y ∨ y + 16 ≤ x

instance (x y : Addr) : Decidable (LinkApart x y) :=
  inferInstanceAs (Decidable (x + 16 ≤ y ∨ y + 16 ≤ x))

/-- **Links along a list of addresses**: each one's `next` is the one after it, whose `prev`
points back. -/
def RingLinked (m : σ) : List Addr → Prop
  | x :: y :: rest => linkNext m x = y ∧ linkPrev m y = x ∧ RingLinked m (y :: rest)
  | _ => True

instance decRingLinked (m : σ) : (l : List Addr) → Decidable (RingLinked m l)
  | [] => isTrue (by simp [RingLinked])
  | [_] => isTrue (by simp [RingLinked])
  | x :: y :: rest =>
    have := decRingLinked m (y :: rest)
    inferInstanceAs (Decidable (linkNext m x = y ∧ linkPrev m y = x ∧ RingLinked m (y :: rest)))

/-- **A ring** from the sentinel `h` through `xs` and back to `h`. With no element, the
sentinel is linked to itself. -/
def Ring (m : σ) (h : Addr) (xs : List Addr) : Prop := RingLinked m (h :: xs ++ [h])

instance (m : σ) (h : Addr) (xs : List Addr) : Decidable (Ring m h xs) :=
  decRingLinked m (h :: xs ++ [h])

/-- **The list's state** (`Tree::small_free_list`): its elements `xs`, in order from the front.
Fresh, as `Tree::new` leaves it (the sentinel's `prev` null, which is what `head_ptr` tests) and
with no element, or a ring through `xs`. The elements are pairwise apart and arena addresses (at
least `65536`, below `2^63`: the layout of `docs/memory-layer.md` §2), so apart from the
sentinel (`ListRing.apart_head`). -/
structure ListRing (m : σ) (xs : List Addr) : Prop where
  /-- Fresh with no element, or a ring through `xs`. -/
  ring : (xs = [] ∧ linkPrev m listHead = null) ∨ Ring m listHead xs
  /-- The elements' words do not overlap. -/
  apart : xs.Pairwise LinkApart
  /-- Every element is an arena address. -/
  arena : ∀ x ∈ xs, 65536 ≤ x ∧ x < 2^63

instance (m : σ) (xs : List Addr) : Decidable (ListRing m xs) :=
  decidable_of_iff (((xs = [] ∧ linkPrev m listHead = null) ∨ Ring m listHead xs) ∧
      xs.Pairwise LinkApart ∧ ∀ x ∈ xs, 65536 ≤ x ∧ x < 2^63)
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

theorem ringLinked_cons_cons {m : σ} {x y : Addr} {l : List Addr} :
    RingLinked m (x :: y :: l) ↔
      linkNext m x = y ∧ linkPrev m y = x ∧ RingLinked m (y :: l) := by
  simp [RingLinked]

/-- **Links split at a shared address**: along `l₁ ++ x :: l₂` exactly when along `l₁ ++ [x]`
and along `x :: l₂`. -/
theorem ringLinked_append_iff {m : σ} : ∀ (l₁ : List Addr) (x : Addr) (l₂ : List Addr),
    RingLinked m (l₁ ++ x :: l₂) ↔ RingLinked m (l₁ ++ [x]) ∧ RingLinked m (x :: l₂)
  | [], x, l₂ => by simp [RingLinked]
  | [a], x, l₂ => by
    simp only [List.cons_append, List.nil_append, ringLinked_cons_cons]
    simp only [RingLinked, and_true]
    exact and_assoc.symm
  | a :: b :: l₁, x, l₂ => by
    simp only [List.cons_append, ringLinked_cons_cons]
    rw [← List.cons_append, ringLinked_append_iff (b :: l₁) x l₂, ← List.cons_append]
    exact and_assoc.symm.trans (and_assoc.symm.trans (and_congr_left' and_assoc))

/-- **Links depend on the words they read**: along `l`, the `next` of every address but the last
and the `prev` of every address but the first. -/
theorem RingLinked.congr {m m' : σ} : ∀ {l : List Addr}, RingLinked m l →
    (∀ x ∈ l.dropLast, linkNext m' x = linkNext m x) →
    (∀ y ∈ l.tail, linkPrev m' y = linkPrev m y) → RingLinked m' l
  | [], _, _, _ => by simp [RingLinked]
  | [_], _, _, _ => by simp [RingLinked]
  | x :: y :: l, hl, hn, hp => by
    obtain ⟨e₁, e₂, hl⟩ := ringLinked_cons_cons.1 hl
    refine ringLinked_cons_cons.2 ⟨(hn x (by simp)).trans e₁, (hp y (by simp)).trans e₂, ?_⟩
    refine RingLinked.congr hl (fun z hz => hn z ?_) (fun z hz => hp z ?_)
    · rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hz
    · exact List.mem_of_mem_tail hz

/-- **A ring's last link is the sentinel's `prev`.** -/
theorem Ring.prev_head {m : σ} {h : Addr} {xs P : List Addr} {q : Addr} (hr : Ring m h xs)
    (hP : h :: xs = P ++ [q]) : RingLinked m (P ++ [q]) ∧ linkPrev m h = q := by
  unfold Ring at hr
  rw [hP, List.append_assoc, List.singleton_append, ringLinked_append_iff] at hr
  exact ⟨hr.1, (ringLinked_cons_cons.1 hr.2).2.1⟩

end Defs

/-! ## Lists of apart links -/

theorem LinkApart.ne {x y : Addr} (h : LinkApart x y) : x ≠ y := by
  unfold LinkApart at h; dsimp only [Addr] at *; omega

theorem LinkApart.symm {x y : Addr} (h : LinkApart x y) : LinkApart y x := by
  unfold LinkApart at *; exact h.symm

/-- Apart links are distinct. -/
theorem nodup_of_apart {l : List Addr} (h : l.Pairwise LinkApart) : l.Nodup :=
  h.imp LinkApart.ne

/-- **Two members of a list of apart links** are the same link or apart. -/
theorem eq_or_apart {l : List Addr} (h : l.Pairwise LinkApart) {a b : Addr} (ha : a ∈ l)
    (hb : b ∈ l) : a = b ∨ LinkApart a b := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with ea | ha' <;> rcases List.mem_cons.1 hb with eb | hb'
    · exact .inl (ea.trans eb.symm)
    · exact .inr (ea ▸ h.1 b hb')
    · exact .inr (eb ▸ (h.1 a ha').symm)
    · exact ih h.2 ha' hb'

/-- Every element of a list ring is apart from the sentinel `listHead`. -/
theorem ListRing.apart_head {σ : Type} [WordMem σ] {m : σ} {xs : List Addr}
    (hl : ListRing m xs) :
    (listHead :: xs).Pairwise LinkApart := by
  refine List.pairwise_cons.2 ⟨fun x hx => ?_, hl.apart⟩
  have := (hl.arena x hx).1
  unfold LinkApart listHead; dsimp only [Addr] at *; omega

/-! ## The link operations on a ring -/

variable {σ : Type} [WordMem σ] [LawfulWordMem σ]

/-- **`ListLink::link_before(this, h)` adds `this` at the end of a ring**: before the sentinel
`h`, after the last element. For a link apart from the sentinel and the elements, all of them
pairwise apart and below `2^64`. -/
theorem linkBefore_ring {m : σ} {h this : Addr} {xs : List Addr} (hr : Ring m h xs)
    (hap : (h :: xs).Pairwise LinkApart) (hthis : ∀ x ∈ h :: xs, LinkApart this x)
    (hlt : ∀ x ∈ this :: h :: xs, x < 2^64) :
    Ring (linkBefore m this h) h (xs ++ [this]) := by
  obtain ⟨P, q, hP⟩ := exists_concat_of_ne_nil (List.cons_ne_nil h xs)
  obtain ⟨hPq, hq⟩ := hr.prev_head hP
  have hqm : q ∈ h :: xs := by rw [hP]; simp
  have hnd : (P ++ [q]).Nodup := hP ▸ nodup_of_apart hap
  obtain ⟨r1, r2, r3, r4⟩ := linkBefore_reads m this h (hthis h (by simp))
    (hq ▸ hthis q hqm) (hq ▸ (eq_or_apart hap hqm (by simp)))
    (hlt this (by simp)) (hlt h (by simp)) (hq ▸ hlt q (by simp [hqm]))
  rw [hq] at r1 r4
  unfold Ring
  rw [← List.cons_append, hP, List.append_assoc, List.append_assoc, List.singleton_append,
    ringLinked_append_iff]
  refine ⟨?_, ringLinked_cons_cons.2 ⟨r4, r1, ringLinked_cons_cons.2 ⟨r2, r3, by
    simp [RingLinked]⟩⟩⟩
  refine hPq.congr (fun z hz => ?_) (fun y hy => ?_)
  · rw [List.dropLast_concat] at hz
    have hzm : z ∈ h :: xs := by rw [hP]; simp [hz]
    have hzq : z ≠ q := fun e => (nodup_concat_iff.1 hnd).2 (e ▸ hz)
    have a1 := hthis z hzm
    have a2 := eq_or_apart hap hzm List.mem_cons_self
    unfold linkBefore
    rw [hq]
    simp (disch := (dsimp only [Addr, linkNextAddr, LinkApart] at *; omega)) only
      [linkNext_wr_ne]
  · rw [← hP] at hy
    have hym : y ∈ h :: xs := List.mem_cons_of_mem h hy
    have hyh : y ≠ h := fun e => (List.nodup_cons.1 (nodup_of_apart hap)).1 (e ▸ hy)
    have a1 := hthis y hym
    have a2 := eq_or_apart hap hym hqm
    unfold linkBefore
    rw [hq]
    simp (disch := (dsimp only [Addr, linkNextAddr, LinkApart] at *; omega)) only
      [linkPrev_wr_ne]

/-- **`ListLink::unlink(x)` takes `x` out of a ring**: its `prev` and `next` are linked to each
other. For a ring whose sentinel and elements are pairwise apart and below `2^64`. -/
theorem linkUnlink_ring {m : σ} {h x : Addr} {l₁ l₂ : List Addr}
    (hr : Ring m h (l₁ ++ x :: l₂))
    (hap : (h :: (l₁ ++ x :: l₂)).Pairwise LinkApart)
    (hlt : ∀ y ∈ h :: (l₁ ++ x :: l₂), y < 2^64) :
    Ring (linkUnlink m x) h (l₁ ++ l₂) := by
  have hnd := nodup_of_apart hap
  rw [List.nodup_cons, List.mem_append, List.mem_cons, not_or, not_or] at hnd
  obtain ⟨⟨hh1, -, hh2⟩, hnd⟩ := hnd
  have ha := nodup_around hnd
  obtain ⟨A, pv, hA⟩ := exists_concat_of_ne_nil (List.cons_ne_nil h l₁)
  obtain ⟨nx, B, hB⟩ := List.exists_cons_of_ne_nil (List.append_ne_nil_of_right_ne_nil l₂
    (List.cons_ne_nil h []))
  have mem : ∀ y, (y = h ∨ y ∈ l₁ ∨ y = x ∨ y ∈ l₂) →
      y ∈ h :: (l₁ ++ x :: l₂) := by
    intro y hy; simpa using hy
  have hpvm : pv = h ∨ pv ∈ l₁ := by
    have : pv ∈ h :: l₁ := by rw [hA]; simp
    simpa using this
  have hnxm : nx ∈ l₂ ∨ nx = h := by
    have : nx ∈ l₂ ++ [h] := by rw [hB]; simp
    simpa using this
  have hpvF := mem pv (by rcases hpvm with e | e <;> simp [e])
  have hnxF := mem nx (by rcases hnxm with e | e <;> simp [e])
  have e1 : h :: (l₁ ++ x :: l₂) ++ [h] = (h :: l₁) ++ x :: (l₂ ++ [h]) := by simp
  have e2 : h :: (l₁ ++ l₂) ++ [h] = (h :: l₁) ++ (l₂ ++ [h]) := by simp
  unfold Ring at hr ⊢
  rw [e1, hA, hB, List.append_assoc, List.singleton_append, ringLinked_append_iff] at hr
  obtain ⟨hApv, hr⟩ := hr
  obtain ⟨-, hxp, hr⟩ := ringLinked_cons_cons.1 hr
  obtain ⟨hxn, -, hnB⟩ := ringLinked_cons_cons.1 hr
  -- The two writes, with the neighbours named.
  have hm' : linkUnlink m x = wr (wr m nx (ofAddr pv)) (linkNextAddr pv) (ofAddr nx) := by
    unfold linkUnlink; rw [hxn, hxp]
  rw [e2, hA, hB, List.append_assoc, List.singleton_append, ringLinked_append_iff, hm']
  have hpvnx := eq_or_apart hap hpvF hnxF
  refine ⟨?_, ringLinked_cons_cons.2 ⟨?_, ?_, ?_⟩⟩
  · -- The links up to `pv` read as before.
    refine hApv.congr (fun z hz => ?_) (fun y hy => ?_)
    · rw [List.dropLast_concat] at hz
      have hzA : z ∈ h :: l₁ := by rw [hA]; simp [hz]
      have hzpv : z ≠ pv := fun e => (nodup_concat_iff.1 (hA ▸ (List.nodup_cons.2 ⟨hh1,
        ha.left⟩))).2 (e ▸ hz)
      have hzF : z ∈ h :: (l₁ ++ x :: l₂) := by
        have : z = h ∨ z ∈ l₁ := by simpa using hzA
        exact mem z (this.elim .inl (fun e => .inr (.inl e)))
      have a1 := eq_or_apart hap hzF hnxF
      simp (disch := (dsimp only [Addr, linkNextAddr, LinkApart] at *; omega)) only
        [linkNext_wr_ne]
    · rw [← hA] at hy
      have hyF := mem y (.inr (.inl hy))
      have hynx : y ≠ nx := by
        rcases hnxm with e | e
        · exact fun h' => ha.disjoint y hy (h' ▸ e)
        · exact fun h' => hh1 (by rw [← e, ← h']; exact hy)
      have a1 := eq_or_apart hap hyF hpvF
      simp (disch := (dsimp only [Addr, linkNextAddr, LinkApart] at *; omega)) only
        [linkPrev_wr_ne]
  · rw [linkNext_wr_self, toAddr_ofAddr (hlt nx hnxF)]
  · rw [linkPrev_wr_ne (by dsimp only [Addr, linkNextAddr, LinkApart] at *; omega),
      linkPrev_wr_self, toAddr_ofAddr (hlt pv hpvF)]
  · -- The links from `nx` on read as before.
    have hnd2 : (nx :: B).Nodup := hB ▸ nodup_concat_iff.2 ⟨ha.right, hh2⟩
    refine hnB.congr (fun z hz => ?_) (fun y hy => ?_)
    · rw [← hB, List.dropLast_concat] at hz
      have hzF := mem z (.inr (.inr (.inr hz)))
      have hzpv : z ≠ pv := by
        rcases hpvm with e | e
        · exact fun h' => hh2 (e ▸ h' ▸ hz)
        · exact fun h' => ha.disjoint pv e (h' ▸ hz)
      have a1 := eq_or_apart hap hzF hnxF
      simp (disch := (dsimp only [Addr, linkNextAddr, LinkApart] at *; omega)) only
        [linkNext_wr_ne]
    · have hyB : y ∈ B := hy
      have hynx : y ≠ nx := fun e => (List.nodup_cons.1 hnd2).1 (e ▸ hyB)
      have hyF : y ∈ h :: (l₁ ++ x :: l₂) := by
        have : y ∈ l₂ ++ [h] := by rw [hB]; exact List.mem_cons_of_mem nx hyB
        rcases List.mem_append.1 this with e | e
        · exact mem y (.inr (.inr (.inr e)))
        · exact mem y (.inl (List.mem_singleton.1 e))
      have a1 := eq_or_apart hap hyF hpvF
      simp (disch := (dsimp only [Addr, linkNextAddr, LinkApart] at *; omega)) only
        [linkPrev_wr_ne]

/-! ## `push_back` and `unlink_node` -/

/-- **`IntrusiveList::head_ptr` turns a list's state into a ring**: on the first touch (the
sentinel's `prev` null, and so no element) it links the sentinel to itself; otherwise it changes
nothing, the sentinel's `prev` being the ring's last link, which is not null. -/
theorem listHeadPtr_ring {m : σ} {xs : List Addr} (hl : ListRing m xs) :
    Ring (listHeadPtr m) listHead xs := by
  rcases hl.ring with ⟨rfl, hnull⟩ | hr
  · unfold listHeadPtr
    simp only [show (linkPrev m listHead == null) = true from beq_iff_eq.2 hnull, ↓reduceIte]
    unfold Ring
    refine ringLinked_cons_cons.2 ⟨?_, ?_, by simp [RingLinked]⟩
    · rw [linkNext_wr_self, toAddr_ofAddr (by decide)]
    · rw [linkPrev_wr_ne (by unfold linkNextAddr listHead; decide), linkPrev_wr_self,
        toAddr_ofAddr (by decide)]
  · obtain ⟨P, q, hP⟩ := exists_concat_of_ne_nil (List.cons_ne_nil listHead xs)
    have hq := (hr.prev_head hP).2
    have hqm : q ∈ listHead :: xs := by rw [hP]; simp
    have hq0 : linkPrev m listHead ≠ null := by
      rw [hq]
      rcases List.mem_cons.1 hqm with e | e
      · rw [e]; decide
      · have := (hl.arena q e).1; unfold null; dsimp only [Addr] at *; omega
    unfold listHeadPtr
    simp only [show (linkPrev m listHead == null) = false from beq_eq_false_iff_ne.2 hq0,
      Bool.false_eq_true, ↓reduceIte]
    exact hr

/-- **Theorem 3, `push_back`.** `IntrusiveList::push_back(node)` adds `node` at the end of the
list: from the list's state through `xs`, for an arena address `node` apart from every element,
the state through `xs ++ [node]`. -/
theorem pushBack_spec {m : σ} {xs : List Addr} {node : Addr} (hl : ListRing m xs)
    (hn : 65536 ≤ node ∧ node < 2^63) (hap : ∀ x ∈ xs, LinkApart node x) :
    ListRing (pushBack m node) (xs ++ [node]) := by
  have hhead : LinkApart node listHead := by
    unfold LinkApart listHead; dsimp only [Addr] at *; omega
  refine ⟨.inr ?_, ?_, ?_⟩
  · refine linkBefore_ring (listHeadPtr_ring hl) hl.apart_head ?_ ?_
    · intro x hx
      rcases List.mem_cons.1 hx with e | e
      · exact e ▸ hhead
      · exact hap x e
    · intro x hx
      rcases List.mem_cons.1 hx with e | hx
      · rw [e]; dsimp only [Addr] at *; omega
      rcases List.mem_cons.1 hx with e | e
      · rw [e]; decide
      · have := (hl.arena x e).2; dsimp only [Addr] at *; omega
  · exact List.pairwise_append.2 ⟨hl.apart, List.pairwise_singleton _ _,
      fun a ha b hb => (List.mem_singleton.1 hb) ▸ (hap a ha).symm⟩
  · intro x hx
    rcases List.mem_append.1 hx with e | e
    · exact hl.arena x e
    · exact (List.mem_singleton.1 e) ▸ hn

/-- **What `push_back` leaves alone**: every word but the sentinel's two (written only on the
first touch), `node`'s two, and the `next` word of the sentinel's `prev` after the first touch,
which is the list's last element under `pushBack_spec`'s hypotheses (`Ring.prev_head`). -/
theorem pushBack_frame (m : σ) (node a : Addr) (h1 : a ≠ listHead) (h2 : a ≠ listHead + 8)
    (h3 : a ≠ node) (h4 : a ≠ node + 8) (h5 : a ≠ linkPrev (listHeadPtr m) listHead + 8) :
    rd (pushBack m node) a = rd m a := by
  unfold pushBack linkBefore
  simp only [linkNextAddr]
  rw [rd_wr_of_ne h5, rd_wr_of_ne h1, rd_wr_of_ne h4, rd_wr_of_ne h3]
  unfold listHeadPtr
  split
  · simp only [linkNextAddr]; rw [rd_wr_of_ne h2, rd_wr_of_ne h1]
  · rfl

/-- **Theorem 3, `unlink_node`.** `list.rs`'s `unlink_node(node)` takes `node` out of the list:
from the list's state through `l₁ ++ node :: l₂`, the state through `l₁ ++ l₂`. -/
theorem unlinkNode_spec {m : σ} {l₁ l₂ : List Addr} {node : Addr}
    (hl : ListRing m (l₁ ++ node :: l₂)) : ListRing (unlinkNode m node) (l₁ ++ l₂) := by
  have hsub : (l₁ ++ l₂).Sublist (l₁ ++ node :: l₂) :=
    (List.sublist_cons_self node l₂).append_left l₁
  refine ⟨.inr ?_, hl.apart.sublist hsub, fun x hx => hl.arena x (hsub.subset hx)⟩
  have hr : Ring m listHead (l₁ ++ node :: l₂) := by
    rcases hl.ring with ⟨e, -⟩ | hr
    · simp at e
    · exact hr
  refine linkUnlink_ring hr hl.apart_head (fun y hy => ?_)
  rcases List.mem_cons.1 hy with e | e
  · rw [e]; decide
  · have := (hl.arena y e).2; dsimp only [Addr] at *; omega

/-- **What `unlink_node` leaves alone**: every word but the `prev` word of `node`'s `next` and
the `next` word of its `prev`, which are its two neighbours in the ring (or the sentinel) under
`unlinkNode_spec`'s hypothesis. -/
theorem unlinkNode_frame (m : σ) (node a : Addr) (h1 : a ≠ linkNext m node)
    (h2 : a ≠ linkPrev m node + 8) : rd (unlinkNode m node) a = rd m a := by
  unfold unlinkNode linkUnlink
  simp only [linkNextAddr]
  rw [rd_wr_of_ne h2, rd_wr_of_ne h1]

/-! ## Each hypothesis is needed -/

/-- `pushBack_spec_needs_listRing`'s memory: the sentinel's `prev` holds `70000`, though no
element was pushed. -/
private def cexGarbageHead : Mem := wr (WordMem.empty : Mem) listHead (ofAddr 70000)

/-- **`pushBack_spec` needs the list's state**: with the sentinel's `prev` not null but no ring
behind it, `push_back` does not self-link the sentinel, and the result is not a ring. -/
theorem pushBack_spec_needs_listRing :
    ¬ ListRing cexGarbageHead [] ∧ ¬ ListRing (pushBack cexGarbageHead 65536) [65536] := by
  decide +kernel

/-- `pushBack_spec_needs_apart`'s memory: a list holding `65536`, `65600` and `65700`, pushed
in that order onto a fresh list. -/
private def cexThree : Mem :=
  pushBack (pushBack (pushBack (WordMem.empty : Mem) 65536) 65600) 65700

/-- **`pushBack_spec` needs the node apart from the elements**: pushing `65544`, whose `prev`
word is `65536`'s `next` word, onto the list holding `65536`, `65600` and `65700` writes the
last element, `65700`, over `65536`'s `next` (which held `65600`), and the result is not a ring.
(A ring listing one element twice is false in any memory, so a node pushed twice would not show
the hypothesis needed; and an overlapping node does not always break the ring: pushing `65536`
onto the list holding `65544` alone gives one.) -/
theorem pushBack_spec_needs_apart :
    ListRing cexThree [65536, 65600, 65700] ∧
      ¬ Ring (pushBack cexThree 65544) listHead [65536, 65600, 65700, 65544] := by
  decide +kernel

/-- `unlinkNode_spec_needs_member`'s memory: a list holding `65536`, pushed onto a fresh list. -/
private def cexOne : Mem := pushBack (WordMem.empty : Mem) 65536

/-- **`unlinkNode_spec` needs the node in the list**: taking out a node that is not in it should
leave the list as it was, but unlinking `65600`, which is not in the list and whose words are 0,
writes the sentinel's `prev` word (`0 + 8`), and the list through `[65536]` is no longer a
ring. -/
theorem unlinkNode_spec_needs_member :
    ListRing cexOne [65536] ∧ ¬ ListRing (unlinkNode cexOne 65600) [65536] := by
  decide +kernel

end Oris.Mem
