-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.RB.Heap.Counted

/-!
# Step 4b: the equal-key chains

`Lean/docs/heap-layer.md`, §4, theorem 6, second part (§7, decision 7). Equal keys form chains,
not duplicate tree nodes (§1): one member of each group is attached to the tree, the others are
threaded with it on `prev`/`next`, a circular list, and are not attached (a null `parent`).

- **The relation.** `Groups h head t g`: each attached node `a` of the tree `t` heads a ring
  through the other members of its group, `g a` (`Linked h (a :: g a ++ [a])`); the members are
  detached, real addresses, listed once, outside the tree and in one group only. `Stored t g x`:
  the multi-tree stores `x`, attached or a member. `Keyed cmp key t g`: the members compare equal
  to their attached node, kept apart so that the chains' proofs need nothing of the order.
- **The branch choice, read from the chains.** An attached node alone in its group is not
  chained (`Groups.not_chained`), one with members is (`Groups.chained_of_ne_nil`), and a member
  is chained and not attached (`Groups.member`).
- **One theorem per branch**, each giving the new tree, the new groups and what the multi-tree
  stores: `eraseCounted_link` (a member, unlinked), `eraseCounted_promote` (an attached node with
  members: the first takes its place), `eraseCounted_node` (an attached node alone in its group:
  `eraseCounted_refines`, the groups kept through the footprint, `Groups.of_footprint`) and
  `insertCounted_groups` (both branches of `insert_counted`). The `Keyed` lemmas follow each
  branch (`Keyed.link`, `Keyed.promote`, `Keyed.subtree`, `Keyed.insert`).
- **What the chained node held before does not matter** (`linkIntoChain_congr`).
- **Each hypothesis is needed**: `head ≠ null` for `Promote`, whose `is_attached` reads the root's
  `parent` word (`eraseCounted_promote_needs_headNotNull`); `g node = []`, `EraseAtClean` and the
  black root for the `Node` branch (`eraseCounted_node_needs_alone`, `_needs_eraseAtClean`,
  `_needs_blackRoot`); the black root for `insert_counted`
  (`insertCounted_groups_needs_blackRoot`).
-/

namespace Oris.RB

namespace Heap

open RBTree (RBNode RBColor)
open RBTree.RBNode (Path zoom)

/-! ## Chain links along a list -/

/-- **Chain links along a list of addresses**: each one's `next` is the one after it, whose
`prev` points back. A group's ring, from its attached node `a` through its other members `ms`
back to `a`, is `Linked h (a :: ms ++ [a])`. -/
def Linked (h : Heap) : List Addr → Prop
  | x :: y :: rest => (h x).next = y ∧ (h y).prev = x ∧ Linked h (y :: rest)
  | _ => True

theorem linked_nil (h : Heap) : Linked h [] := by simp [Linked]

theorem linked_single (h : Heap) (x : Addr) : Linked h [x] := by simp [Linked]

theorem linked_cons_cons {h : Heap} {x y : Addr} {l : List Addr} :
    Linked h (x :: y :: l) ↔ (h x).next = y ∧ (h y).prev = x ∧ Linked h (y :: l) := by
  simp [Linked]

theorem linked_pair {h : Heap} {x y : Addr} :
    Linked h [x, y] ↔ (h x).next = y ∧ (h y).prev = x := by
  simp [Linked]

/-- **Chain links split at a shared address**: along `l₁ ++ x :: l₂` exactly when along
`l₁ ++ [x]` and along `x :: l₂`. -/
theorem linked_append_iff {h : Heap} : ∀ (l₁ : List Addr) (x : Addr) (l₂ : List Addr),
    Linked h (l₁ ++ x :: l₂) ↔ Linked h (l₁ ++ [x]) ∧ Linked h (x :: l₂)
  | [], x, l₂ => by simp [linked_single]
  | [a], x, l₂ => by
    simp only [List.cons_append, List.nil_append, linked_cons_cons, linked_single, and_true]
    exact and_assoc.symm
  | a :: b :: l₁, x, l₂ => by
    simp only [List.cons_append, linked_cons_cons]
    rw [← List.cons_append, linked_append_iff (b :: l₁) x l₂, ← List.cons_append]
    exact and_assoc.symm.trans (and_assoc.symm.trans (and_congr_left' and_assoc))

/-- **Chain links depend on the links they read**: along `l`, the `next` of every address but
the last and the `prev` of every address but the first. -/
theorem Linked.congr {h h' : Heap} : ∀ {l : List Addr}, Linked h l →
    (∀ x ∈ l.dropLast, (h' x).next = (h x).next) → (∀ y ∈ l.tail, (h' y).prev = (h y).prev) →
    Linked h' l
  | [], _, _, _ => linked_nil h'
  | [x], _, _, _ => linked_single h' x
  | x :: y :: l, hl, hn, hp => by
    obtain ⟨e₁, e₂, hl⟩ := linked_cons_cons.1 hl
    refine linked_cons_cons.2 ⟨(hn x (by simp)).trans e₁, (hp y (by simp)).trans e₂, ?_⟩
    refine Linked.congr hl (fun z hz => hn z ?_) (fun z hz => hp z ?_)
    · rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hz
    · exact List.mem_of_mem_tail hz

/-- **A ring split at its last member** `q`, before it returns to `a`. -/
theorem linked_concat_pair {h : Heap} {l : List Addr} {q a : Addr} :
    Linked h (l ++ [q] ++ [a]) ↔ Linked h (l ++ [q]) ∧ (h q).next = a ∧ (h a).prev = q := by
  rw [List.append_assoc, List.singleton_append, linked_append_iff, linked_pair]

/-! ## Lists around one element

Core's normal forms for `Nodup` of an append, and for a list's last element, unpacked here only
(`CONVENTIONS.md`, § *Proof style*). -/

/-- A non-empty list ends with its last element. -/
theorem exists_concat_of_ne_nil {l : List Addr} (hl : l ≠ []) : ∃ l' q, l = l' ++ [q] := by
  obtain ⟨l', q, e⟩ := (List.eq_nil_or_concat l).resolve_left hl
  exact ⟨l', q, by rw [e, List.concat_eq_append]⟩

/-- What `Nodup` says of a list around one of its elements, with named fields. -/
structure NodupAround (xs : List Addr) (m : Addr) (ys : List Addr) : Prop where
  left : xs.Nodup
  right : ys.Nodup
  not_mem_left : m ∉ xs
  not_mem_right : m ∉ ys
  disjoint : ∀ x ∈ xs, x ∉ ys

/-- What `Nodup` says of a list around one of its elements. -/
theorem nodup_around {xs ys : List Addr} {m : Addr} (hnd : (xs ++ m :: ys).Nodup) :
    NodupAround xs m ys := by
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hnd
  obtain ⟨hl, ⟨hmy, hy⟩, hd⟩ := hnd
  exact ⟨hl, hy, fun e => hd m e m (.inl rfl) rfl, hmy, fun x hx hxy => hd x hx x (.inr hxy) rfl⟩

/-- **No duplicate, at the end**: `l ++ [q]` has none exactly when `l` has none and does not hold
`q`. -/
theorem nodup_concat_iff {l : List Addr} {q : Addr} : (l ++ [q]).Nodup ↔ l.Nodup ∧ q ∉ l := by
  refine ⟨fun hnd => ⟨(nodup_around hnd).left, (nodup_around hnd).not_mem_left⟩, ?_⟩
  rintro ⟨hl, hq⟩
  simp only [List.nodup_append, List.nodup_cons, List.not_mem_nil, List.mem_singleton]
  exact ⟨hl, ⟨not_false, List.nodup_nil⟩, fun x hx y hy e => hq (hy ▸ e ▸ hx)⟩

/-! ## The chain writes, link by link -/

theorem setNeighbour_left_next (h : Heap) (a v x : Addr) :
    (setNeighbour h a .left v x).next = (h x).next := by
  by_cases e : x = a <;> simp [setNeighbour, Heap.modify, e]
theorem setNeighbour_left_prev (h : Heap) (a v x : Addr) :
    (setNeighbour h a .left v x).prev = if x = a then v else (h x).prev := by
  by_cases e : x = a <;> simp [setNeighbour, Heap.modify, e]
theorem setNeighbour_right_next (h : Heap) (a v x : Addr) :
    (setNeighbour h a .right v x).next = if x = a then v else (h x).next := by
  by_cases e : x = a <;> simp [setNeighbour, Heap.modify, e]
theorem setNeighbour_right_prev (h : Heap) (a v x : Addr) :
    (setNeighbour h a .right v x).prev = (h x).prev := by
  by_cases e : x = a <;> simp [setNeighbour, Heap.modify, e]

/-- `unlink_from_chain`'s `next` writes: `this`'s predecessor now leads to `this`'s successor. -/
theorem unlinkFromChain_next (h : Heap) (this x : Addr) :
    (unlinkFromChain h this x).next = if x = (h this).prev then (h this).next else (h x).next := by
  simp only [unlinkFromChain, setNeighbour_right_next, setNeighbour_left_next]

/-- `unlink_from_chain`'s `prev` writes: `this`'s successor now points back to its predecessor. -/
theorem unlinkFromChain_prev (h : Heap) (this x : Addr) :
    (unlinkFromChain h this x).prev = if x = (h this).next then (h this).prev else (h x).prev := by
  simp only [unlinkFromChain, setNeighbour_right_prev, setNeighbour_left_prev]

/-- `unlink_from_chain` writes chain links only: every record keeps its child links and its
`parent` word. -/
theorem unlinkFromChain_links (h : Heap) (this x : Addr) :
    (unlinkFromChain h this x).left = (h x).left ∧ (unlinkFromChain h this x).right = (h x).right ∧
      (unlinkFromChain h this x).parent = (h x).parent ∧
      (unlinkFromChain h this x).side = (h x).side ∧
      (unlinkFromChain h this x).red = (h x).red := by
  simp only [unlinkFromChain, setNeighbour_left, setNeighbour_right, setNeighbour_parent,
    setNeighbour_side, setNeighbour_red, and_self]

/-- `unlink_from_chain` keeps every `parent` word. -/
theorem unlinkFromChain_parent (h : Heap) (this x : Addr) :
    (unlinkFromChain h this x).parent = (h x).parent := by
  obtain ⟨-, -, e, -, -⟩ := unlinkFromChain_links h this x
  exact e

/-- `link_into_chain`'s `next` writes: `node`'s old predecessor leads to `this`, and `this` to
`node`. -/
theorem linkIntoChain_next (h : Heap) (this node x : Addr) :
    (linkIntoChain h this node x).next =
      if x = (h node).prev then this else if x = this then node else (h x).next := by
  simp only [linkIntoChain, makeRed, setColour_next, setParentSide_next, initParent_next,
    setChild_next, setNeighbour_right_next, setNeighbour_left_next]

/-- `link_into_chain`'s `prev` writes: `node` points back to `this`, and `this` to `node`'s old
predecessor. -/
theorem linkIntoChain_prev (h : Heap) (this node x : Addr) :
    (linkIntoChain h this node x).prev =
      if x = node then this else if x = this then (h node).prev else (h x).prev := by
  simp only [linkIntoChain, makeRed, setColour_prev, setParentSide_prev, initParent_prev,
    setChild_prev, setNeighbour_right_prev, setNeighbour_left_prev]

/-- `link_into_chain` leaves the node it links detached: a null `parent`. -/
theorem linkIntoChain_parent_this (h : Heap) (this node : Addr) :
    (linkIntoChain h this node this).parent = null := by
  simp [linkIntoChain, makeRed, setColour, setParentSide, initParent, Heap.modify]

/-- `link_into_chain` keeps every `parent` word but its node's. -/
theorem linkIntoChain_parent (h : Heap) (this node : Addr) {x : Addr} (hx : x ≠ this) :
    (linkIntoChain h this node x).parent = (h x).parent := by
  obtain ⟨-, -, e, -, -⟩ := linkIntoChain_links h this node hx
  exact e

/-- **`linkIntoChain` does not depend on what the node held**: from two heaps that agree on every
record but `this`'s, it leaves the same heap, for a node that is not `node`. As `attachTo_congr`,
it holds of HPHA's code too (`docs/errata/README.md` E12). -/
theorem linkIntoChain_congr {h h' : Heap} {this node : Addr} (h₁ : this ≠ node)
    (hh : ∀ x, x ≠ this → h' x = h x) : linkIntoChain h' this node = linkIntoChain h this node := by
  have hthis : ∀ k : Heap, (linkIntoChain k this node this).left = null ∧
      (linkIntoChain k this node this).right = null ∧
      (linkIntoChain k this node this).side = .left ∧
      (linkIntoChain k this node this).red = true := fun k => by
    simp [linkIntoChain, makeRed, setColour, setParentSide, initParent, setChild, Heap.modify]
  have hp : (h' node).prev = (h node).prev := by rw [hh node (Ne.symm h₁)]
  have ext : ∀ r r' : NodeRec, r.left = r'.left → r.right = r'.right → r.prev = r'.prev →
      r.next = r'.next → r.parent = r'.parent → r.red = r'.red → r.side = r'.side → r = r' := by
    rintro ⟨⟩ ⟨⟩ rfl rfl rfl rfl rfl rfl rfl; rfl
  funext x
  by_cases hx : x = this
  · subst hx
    obtain ⟨a₁, a₂, a₃, a₄⟩ := hthis h'
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hthis h
    refine ext _ _ (a₁.trans b₁.symm) (a₂.trans b₂.symm) ?_ ?_ ?_ (a₄.trans b₄.symm)
      (a₃.trans b₃.symm)
    · simp only [linkIntoChain_prev, hp, h₁, ite_true, ite_false]
    · simp only [linkIntoChain_next, hp, ite_true]
    · simp only [linkIntoChain_parent_this]
  · obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := linkIntoChain_links h' this node hx
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := linkIntoChain_links h this node hx
    rw [hh x hx] at a₁ a₂ a₃ a₄ a₅
    refine ext _ _ (a₁.trans b₁.symm) (a₂.trans b₂.symm) ?_ ?_ (a₃.trans b₃.symm)
      (a₅.trans b₅.symm) (a₄.trans b₄.symm)
    · simp only [linkIntoChain_prev, hp, hh x hx]
    · simp only [linkIntoChain_next, hp, hh x hx]

/-- `attach_to`'s chain links: the node it attaches is alone in its group. -/
theorem attachTo_prev (h : Heap) (this parent : Addr) (s : Side) (x : Addr) :
    (attachTo h this parent s x).prev = if x = this then this else (h x).prev := by
  simp only [attachTo, makeRed, setColour_prev, setParentSide_prev, initParent_prev,
    setChild_prev, setNeighbour_right_prev, setNeighbour_left_prev]

/-- `attach_to`'s chain links: the node it attaches is alone in its group. -/
theorem attachTo_next (h : Heap) (this parent : Addr) (s : Side) (x : Addr) :
    (attachTo h this parent s x).next = if x = this then this else (h x).next := by
  simp only [attachTo, makeRed, setColour_next, setParentSide_next, initParent_next,
    setChild_next, setNeighbour_right_next, setNeighbour_left_next]

/-- `switch_with` writes no chain link. -/
theorem switchWith_prev (h : Heap) (this node x : Addr) :
    (switchWith h this node x).prev = (h x).prev := by
  simp only [switchWith, setChild_prev, setParentSide_prev, setParentPtr_prev, setColour_prev]

/-- `switch_with` writes no chain link. -/
theorem switchWith_next (h : Heap) (this node x : Addr) :
    (switchWith h this node x).next = (h x).next := by
  simp only [switchWith, setChild_next, setParentSide_next, setParentPtr_next, setColour_next]

/-! ## The relation -/

/-- `g` with `a`'s group set to `ms`. -/
def withGroup (g : Addr → List Addr) (a : Addr) (ms : List Addr) : Addr → List Addr :=
  fun b => if b = a then ms else g b

@[simp] theorem withGroup_self (g : Addr → List Addr) (a : Addr) (ms : List Addr) :
    withGroup g a ms a = ms := by simp [withGroup]

theorem withGroup_of_ne {g : Addr → List Addr} {a b : Addr} {ms : List Addr} (h : b ≠ a) :
    withGroup g a ms b = g b := by simp [withGroup, h]

/-- **The addresses a multi-tree stores**: attached in the tree `t`, or a member of an attached
node's chain (`g a`, the other members of `a`'s group, in `next` order). -/
def Stored (t : RBNode Addr) (g : Addr → List Addr) (x : Addr) : Prop :=
  x ∈ t.toList ∨ ∃ a ∈ t.toList, x ∈ g a

/-- **The equal-key chains** (`docs/heap-layer.md`, §3): in heap `h`, each attached node `a` of
the tree `t` heads a ring along `next`, through the other members of its group, `g a`, back to
itself, with `prev` the reverse; the other members are not attached (a null `parent`) and are
real addresses; and every address is stored once. A node with no equal-key duplicates has
`g a = []`: its `prev` and `next` are itself. `Tree` and `Groups` together describe a multi-tree;
the tree proofs need only `Tree`. Not described: the members' keys, which `Keyed` describes,
apart. -/
structure Groups (h : Heap) (head : Addr) (t : RBNode Addr) (g : Addr → List Addr) : Prop where
  /-- Each attached node heads its group's ring. -/
  ring : ∀ a ∈ t.toList, Linked h (a :: g a ++ [a])
  /-- The other members are not attached. -/
  detached : ∀ a ∈ t.toList, ∀ m ∈ g a, parent h m = null
  /-- The other members are real addresses. -/
  real : ∀ a ∈ t.toList, ∀ m ∈ g a, m ≠ head ∧ m ≠ null
  /-- A group lists each member once. -/
  nodup : ∀ a ∈ t.toList, (g a).Nodup
  /-- No member is attached to the tree. -/
  outside : ∀ a ∈ t.toList, ∀ m ∈ g a, m ∉ t.toList
  /-- No address is a member of two groups. -/
  apart : ∀ a ∈ t.toList, ∀ b ∈ t.toList, ∀ m ∈ g a, m ∈ g b → a = b

/-- A group's ring, from its attached node, lists distinct addresses. -/
theorem Groups.nodup_cons {h : Heap} {head : Addr} {t : RBNode Addr} {g : Addr → List Addr}
    (hg : Groups h head t g) {a : Addr} (ha : a ∈ t.toList) : (a :: g a).Nodup :=
  List.nodup_cons.2 ⟨fun hm => hg.outside a ha a hm ha, hg.nodup a ha⟩

/-- Two groups' rings share no address. -/
theorem Groups.not_mem_ring {h : Heap} {head : Addr} {t : RBNode Addr} {g : Addr → List Addr}
    (hg : Groups h head t g) {a b : Addr} (ha : a ∈ t.toList) (hb : b ∈ t.toList) (hab : a ≠ b)
    {x : Addr} (hx : x ∈ a :: g a) : x ∉ b :: g b := by
  intro hxb
  rcases List.mem_cons.1 hx with rfl | hx <;> rcases List.mem_cons.1 hxb with e | hxb
  · exact hab e
  · exact hg.outside b hb x hxb ha
  · exact hg.outside a ha x hx (e ▸ hb)
  · exact hab (hg.apart a ha b hb x hx hxb)

/-! ## `chained` and `is_attached`, read from the chains -/

/-- **An attached node with no duplicates is not chained**: the `Node` branch's `!chained`, which
step 4a's `eraseCounted_refines` takes. -/
theorem Groups.not_chained {h : Heap} {head : Addr} {t : RBNode Addr} {g : Addr → List Addr}
    (hg : Groups h head t g) {a : Addr} (ha : a ∈ t.toList) (he : g a = []) :
    chained h a = false := by
  have hr := hg.ring a ha
  rw [he] at hr
  have := (linked_pair.1 hr).2
  simp [chained, this]

/-- **An attached node with duplicates is chained**: its `prev` is the last of them. -/
theorem Groups.chained_of_ne_nil {h : Heap} {head : Addr} {t : RBNode Addr}
    {g : Addr → List Addr} (hg : Groups h head t g) {a : Addr} (ha : a ∈ t.toList)
    (he : g a ≠ []) : chained h a = true := by
  obtain ⟨ms, q, hq⟩ := exists_concat_of_ne_nil he
  have hr := hg.ring a ha
  have hl : a :: g a ++ [a] = (a :: ms) ++ [q] ++ [a] := by rw [hq]; simp
  rw [hl, linked_concat_pair] at hr
  obtain ⟨-, -, hqa⟩ := hr
  have hqm : q ∈ g a := by rw [hq]; simp
  have hne : q ≠ a := fun e => hg.outside a ha q hqm (e ▸ ha)
  simp [chained, hqa, hne]

/-- **A member of a group is chained and not attached**: `erase_counted` takes its `Link`
branch. -/
theorem Groups.member {h : Heap} {head : Addr} {t : RBNode Addr} {g : Addr → List Addr}
    (hg : Groups h head t g) {a m : Addr} (ha : a ∈ t.toList) (hm : m ∈ g a) :
    chained h m = true ∧ isAttached h m = false := by
  refine ⟨?_, by simp [isAttached, hg.detached a ha m hm]⟩
  obtain ⟨xs, ys, hxy⟩ := List.append_of_mem hm
  obtain ⟨l', p, hp⟩ := exists_concat_of_ne_nil (List.cons_ne_nil a xs)
  have hr := hg.ring a ha
  have hl : a :: g a ++ [a] = l' ++ p :: m :: (ys ++ [a]) := by
    rw [hxy, ← List.cons_append, hp]; simp
  rw [hl, linked_append_iff] at hr
  obtain ⟨-, hpm, -⟩ := linked_cons_cons.1 hr.2
  have hnd := hg.nodup_cons ha
  have hl' : a :: g a = l' ++ p :: m :: ys := by rw [hxy, ← List.cons_append, hp]; simp
  rw [hl'] at hnd
  have hne : p ≠ m := fun e =>
    (nodup_around hnd).not_mem_right (by rw [e]; exact List.mem_cons_self ..)
  simp [chained, hpm, hne]

/-! ## Groups whose rings are untouched -/

/-- A ring stays linked under writes that keep the chain links of its addresses. -/
theorem Linked.of_ring {h h' : Heap} {a : Addr} {ms : List Addr} (hr : Linked h (a :: ms ++ [a]))
    (hn : ∀ x ∈ a :: ms, (h' x).next = (h x).next)
    (hp : ∀ x ∈ a :: ms, (h' x).prev = (h x).prev) : Linked h' (a :: ms ++ [a]) := by
  have hsub : ∀ x ∈ a :: ms ++ [a], x ∈ a :: ms := fun x hx => by
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hx
    · exact List.mem_cons_self ..
  exact hr.congr (fun x hx => hn x (hsub x (List.dropLast_subset _ hx)))
    (fun y hy => hp y (hsub y (List.mem_of_mem_tail hy)))

/-! ## The `Link` branch: `unlink_from_chain` -/

/-- **`erase_counted`'s `Link` branch**: erasing a member `m` of `a`'s group (not attached)
unlinks it, whatever the fuel: the tree is unchanged, and the chains are `g`'s with `m` left out
of `a`'s group; the multi-tree stores what it stored, but `m`. -/
theorem eraseCounted_link {fuel : Nat} {h : Heap} {head : Addr} {t : RBNode Addr}
    {g : Addr → List Addr} {a m : Addr} (hT : Tree h head t) (hg : Groups h head t g)
    (ha : a ∈ t.toList) (hm : m ∈ g a) :
    eraseCounted fuel h head m = some (unlinkFromChain h m, .link, 0) ∧
      Tree (unlinkFromChain h m) head t ∧
      Groups (unlinkFromChain h m) head t (withGroup g a ((g a).erase m)) ∧
      ∀ x, Stored t (withGroup g a ((g a).erase m)) x ↔ x ≠ m ∧ Stored t g x := by
  obtain ⟨hch, hatt⟩ := hg.member ha hm
  have hmt : m ∉ t.toList := hg.outside a ha m hm
  have hgnd := hg.nodup a ha
  -- The new groups are within the old.
  have hsub : ∀ c, ∀ x ∈ withGroup g a ((g a).erase m) c, x ∈ g c := fun c x hx => by
    by_cases e : c = a
    · subst e; rw [withGroup_self] at hx; exact List.mem_of_mem_erase hx
    · rwa [withGroup_of_ne e] at hx
  -- `a`'s ring, around `m`: `p`, then `m`, then `n`.
  obtain ⟨xs, ys, hxy⟩ := List.append_of_mem hm
  obtain ⟨l', p, hp⟩ := exists_concat_of_ne_nil (List.cons_ne_nil a xs)
  obtain ⟨n, l₂, hn⟩ : ∃ n l₂, ys ++ [a] = n :: l₂ := by
    cases ys with
    | nil => exact ⟨a, [], List.nil_append _⟩
    | cons y ys => exact ⟨y, ys ++ [a], List.cons_append ..⟩
  have hr := hg.ring a ha
  have hl : a :: g a ++ [a] = l' ++ p :: m :: n :: l₂ := by
    rw [hxy, ← hn, show a :: (xs ++ m :: ys) ++ [a] = (a :: xs) ++ m :: (ys ++ [a]) by simp, hp]
    simp
  rw [hl, linked_append_iff] at hr
  obtain ⟨hr₁, hr₂⟩ := hr
  obtain ⟨-, hmp, hr₂⟩ := linked_cons_cons.1 hr₂
  obtain ⟨hmn, -, hr₃⟩ := linked_cons_cons.1 hr₂
  have hnext := unlinkFromChain_next h m
  have hprev := unlinkFromChain_prev h m
  rw [hmp, hmn] at hnext hprev
  -- Which addresses are which.
  have hpa : p = a ∨ p ∈ xs := by
    have : p ∈ a :: xs := by rw [hp]; simp
    exact List.mem_cons.1 this
  have hna : n ∈ ys ∨ n = a := by
    have : n ∈ ys ++ [a] := by rw [hn]; simp
    simpa using this
  have hag : a ∉ g a := fun e => hg.outside a ha a e ha
  rw [hxy] at hgnd hag
  obtain ⟨hxsnd, hysnd, hmx, -, hxy'⟩ := nodup_around hgnd
  have hax : a ∉ xs := fun e => hag (List.mem_append_left _ e)
  have hay : a ∉ ys := fun e => hag (List.mem_append_right _ (List.mem_cons_of_mem _ e))
  -- The new ring of `a`: `l' ++ [p]`, then `n :: l₂`.
  have hring : Linked (unlinkFromChain h m) (a :: (g a).erase m ++ [a]) := by
    have he : (g a).erase m = xs ++ ys := by
      rw [hxy, List.erase_append_right _ hmx, List.erase_cons_head]
    have hl' : a :: (g a).erase m ++ [a] = l' ++ p :: n :: l₂ := by
      rw [he, ← hn, show a :: (xs ++ ys) ++ [a] = (a :: xs) ++ (ys ++ [a]) by simp, hp]
      simp
    rw [hl', linked_append_iff]
    have htl : (l' ++ [p]).tail = xs := by rw [← hp]; rfl
    have hdl : (n :: l₂).dropLast = ys := by rw [← hn, List.dropLast_concat]
    have hl'nd : (l' ++ [p]).Nodup := by
      rw [← hp]; exact List.nodup_cons.2 ⟨hax, hxsnd⟩
    refine ⟨hr₁.congr (fun x hx => ?_) (fun y hy => ?_), ?_⟩
    · -- Before `p`: not `p`.
      rw [List.dropLast_concat] at hx
      have hxp : x ≠ p := fun e => (nodup_concat_iff.1 hl'nd).2 (e ▸ hx)
      rw [hnext, ite_eq_right hxp]
    · -- After `a`, up to `p`: in `xs`, so not `n`.
      rw [htl] at hy
      have hyn : y ≠ n := fun e => by
        subst e
        rcases hna with hn' | hn'
        · exact hxy' y hy hn'
        · exact hax (hn' ▸ hy)
      rw [hprev, ite_eq_right hyn]
    · refine linked_cons_cons.2 ⟨by rw [hnext, ite_eq_left rfl], by rw [hprev, ite_eq_left rfl], ?_⟩
      have hnl : (n :: l₂).Nodup := by
        rw [← hn]; exact nodup_concat_iff.2 ⟨hysnd, hay⟩
      refine hr₃.congr (fun x hx => ?_) (fun y hy => ?_)
      · rw [hdl] at hx
        have hxp : x ≠ p := fun e => by
          subst e
          rcases hpa with hp' | hp'
          · exact hay (hp' ▸ hx)
          · exact hxy' x hp' hx
        rw [hnext, ite_eq_right hxp]
      · have hyn : y ≠ n := fun e => by
          subst e
          exact (List.nodup_cons.1 hnl).1 hy
        rw [hprev, ite_eq_right hyn]
  -- `p` and `n` lie on `a`'s ring.
  have hpr : p ∈ a :: g a := by
    rcases hpa with rfl | hp'
    · exact List.mem_cons_self ..
    · rw [hxy]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hp')
  have hnr : n ∈ a :: g a := by
    rcases hna with hn' | rfl
    · rw [hxy]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hn'))
    · exact List.mem_cons_self ..
  refine ⟨by simp [eraseCounted, hch, hatt], ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨e₁, e₂, -, -, e₃⟩ := unlinkFromChain_links h m head
    exact hT.frame_links (fun y _ => unlinkFromChain_links h m y) e₁ e₂ e₃
  · intro c hc
    by_cases e : c = a
    · subst e; rw [withGroup_self]; exact hring
    · rw [withGroup_of_ne e]
      refine (hg.ring c hc).of_ring (fun x hx => ?_) (fun x hx => ?_)
      · have hxp : x ≠ p := fun e' => hg.not_mem_ring ha hc (Ne.symm e) hpr (e' ▸ hx)
        rw [hnext, ite_eq_right hxp]
      · have hxn : x ≠ n := fun e' => hg.not_mem_ring ha hc (Ne.symm e) hnr (e' ▸ hx)
        rw [hprev, ite_eq_right hxn]
  · intro c hc x hx
    rw [parent, unlinkFromChain_parent]
    exact hg.detached c hc x (hsub c x hx)
  · exact fun c hc x hx => hg.real c hc x (hsub c x hx)
  · intro c hc
    by_cases e : c = a
    · subst e; rw [withGroup_self]; exact (hg.nodup c hc).erase m
    · rw [withGroup_of_ne e]; exact hg.nodup c hc
  · exact fun c hc x hx => hg.outside c hc x (hsub c x hx)
  · exact fun c hc d hd x hx hx' => hg.apart c hc d hd x (hsub c x hx) (hsub d x hx')
  · intro x
    have hga := hg.nodup a ha
    constructor
    · rintro (hx | ⟨c, hc, hx⟩)
      · exact ⟨fun e => hmt (e ▸ hx), .inl hx⟩
      · by_cases e : c = a
        · subst e
          rw [withGroup_self, hga.mem_erase_iff] at hx
          exact ⟨hx.1, .inr ⟨c, hc, hx.2⟩⟩
        · rw [withGroup_of_ne e] at hx
          exact ⟨fun e' => e (hg.apart c hc a ha x hx (e' ▸ hm)), .inr ⟨c, hc, hx⟩⟩
    · rintro ⟨hxm, hx | ⟨c, hc, hx⟩⟩
      · exact .inl hx
      · refine .inr ⟨c, hc, ?_⟩
        by_cases e : c = a
        · subst e; rw [withGroup_self, hga.mem_erase_iff]; exact ⟨hxm, hx⟩
        · rwa [withGroup_of_ne e]

/-! ## The `Promote` branch: `switch_with`, then `unlink_from_chain` -/

/-- In a tree with distinct addresses, a node's address is in neither of its subtrees nor on its
path. -/
theorem not_mem_off_node {path : Path Addr} {c : RBColor} {l r : RBNode Addr} {v : Addr}
    (hnd : (path.fill (.node c l v r)).toList.Nodup) :
    v ∉ l.toList ∧ v ∉ r.toList ∧ v ∉ path.listL ∧ v ∉ path.listR := by
  rw [RBTree.RBNode.Path.fill_toList] at hnd
  obtain ⟨hL, hout⟩ := nodup_withList hnd
  have hn := nodup_node hL
  exact ⟨hn.not_mem_left, hn.not_mem_right,
    fun e => hout v (List.mem_append_left _ e) (by simp),
    fun e => hout v (List.mem_append_right _ e) (by simp)⟩

/-- Replacing the address at one node of a tree with distinct addresses: the new tree holds the
new address and the old tree's others. -/
theorem mem_fill_node_iff {path : Path Addr} {c : RBColor} {l r : RBNode Addr} {v v' x : Addr}
    (hnd : (path.fill (.node c l v r)).toList.Nodup) :
    x ∈ (path.fill (.node c l v' r)).toList ↔
      x = v' ∨ (x ∈ (path.fill (.node c l v r)).toList ∧ x ≠ v) := by
  obtain ⟨hvl, hvr, hvpL, hvpR⟩ := not_mem_off_node hnd
  simp only [RBTree.RBNode.Path.fill_toList, RBTree.RBNode.Path.withList, RBNode.toList_node,
    List.mem_append, List.mem_cons]
  constructor
  · rintro ((hx | hx | rfl | hx) | hx)
    · exact .inr ⟨.inl (.inl hx), fun e => hvpL (e ▸ hx)⟩
    · exact .inr ⟨.inl (.inr (.inl hx)), fun e => hvl (e ▸ hx)⟩
    · exact .inl rfl
    · exact .inr ⟨.inl (.inr (.inr (.inr hx))), fun e => hvr (e ▸ hx)⟩
    · exact .inr ⟨.inr hx, fun e => hvpR (e ▸ hx)⟩
  · rintro (rfl | ⟨(hx | hx | rfl | hx) | hx, hxv⟩)
    · exact .inl (.inr (.inr (.inl rfl)))
    · exact .inl (.inl hx)
    · exact .inl (.inr (.inl hx))
    · exact absurd rfl hxv
    · exact .inl (.inr (.inr (.inr hx)))
    · exact .inr hx

/-- **`erase_counted`'s `Promote` branch**: erasing an attached node `node` whose group has other
members, `m` first, hands its tree position to `m` (`switch_with`) and unlinks it from the ring
(`unlink_from_chain`), whatever the fuel. The tree is the same but for `m` in `node`'s place, with
`node`'s children and colour; `m` heads the rest of the group; the multi-tree stores what it
stored, but `node`. Needs the sentinel to be a real address (`head ≠ null`): when `node` is the
root, the `parent` word `is_attached` reads holds the sentinel
(`eraseCounted_promote_needs_headNotNull`). -/
theorem eraseCounted_promote {fuel : Nat} {h : Heap} {head node P : Addr} {S : Side}
    {c : RBColor} {l r : RBNode Addr} {path : Path Addr} {g : Addr → List Addr} {m : Addr}
    {ms : List Addr} (hl : Located h head node P S (.node c l node r) path)
    (hg : Groups h head (path.fill (.node c l node r)) g) (he : g node = m :: ms)
    (hhead : head ≠ null) :
    eraseCounted fuel h head node =
        some (unlinkFromChain (switchWith h m node) node, .promote, 0) ∧
      Tree (unlinkFromChain (switchWith h m node) node) head (path.fill (.node c l m r)) ∧
      Groups (unlinkFromChain (switchWith h m node) node) head (path.fill (.node c l m r))
        (withGroup g m ms) ∧
      ∀ x, Stored (path.fill (.node c l m r)) (withGroup g m ms) x ↔
        x ≠ node ∧ Stored (path.fill (.node c l node r)) g x := by
  have hT := hl.2.fill hl.1
  have hTnd := hT.1.nodup
  have hnL : node ∈ (path.fill (.node c l node r)).toList := by simp
  have hmg : m ∈ g node := by rw [he]; exact List.mem_cons_self ..
  have hmT : m ∉ (path.fill (.node c l node r)).toList := hg.outside node hnL m hmg
  obtain ⟨hmh, hm0⟩ := hg.real node hnL m hmg
  have hgnd := hg.nodup node hnL
  rw [he] at hgnd
  have hpathT : ∀ x ∈ path.listL ++ path.listR, x ∈ (path.fill (.node c l node r)).toList :=
    fun x hx => by rcases List.mem_append.1 hx with hx | hx <;> simp [hx]
  have hsubT : ∀ x ∈ (RBNode.node c l node r).toList, x ∈ (path.fill (.node c l node r)).toList :=
    fun x hx => by
      simp only [RBTree.RBNode.Path.fill_toList, RBTree.RBNode.Path.withList, List.mem_append]
      exact .inl (.inr hx)
  -- `erase_counted`'s tests: chained, attached, and the successor `m`.
  have hch : chained h node = true := hg.chained_of_ne_nil hnL (by rw [he]; simp)
  have hring := hg.ring node hnL
  rw [he] at hring
  have hnm : (h node).next = m := (linked_cons_cons.1 hring).1
  have hatt : isAttached h node = true := by
    have hP : parent h node = P := (hl.1.root_fields (x := node) (by simp)).1
    have hP0 : P ≠ null := by
      rcases hl.2.slot with rfl | hPp
      · exact hhead
      · exact (hT.1.mem_ne (hpathT P hPp)).2
    simp [isAttached, hP, hP0]
  -- `switch_with`, then `unlink_from_chain`: the tree.
  have hmpath : m ∉ path.listL ++ path.listR := fun e => hmT (hpathT m e)
  have hmsub : m ∉ (RBNode.node c l node r).toList := fun e => hmT (hsubT m e)
  obtain ⟨hl₁, -⟩ := switchWith_refines hl hmh hm0 hmpath hmsub
  have hT₁ := hl₁.2.fill hl₁.1
  have hT₂ : Tree (unlinkFromChain (switchWith h m node) node) head
      (path.fill (.node c l m r)) := by
    obtain ⟨e₁, e₂, -, -, e₃⟩ := unlinkFromChain_links (switchWith h m node) node head
    exact hT₁.frame_links (fun y _ => unlinkFromChain_links _ node y) e₁ e₂ e₃
  -- The tree's addresses, and the groups' attached nodes.
  have hmemT : ∀ x, x ∈ (path.fill (.node c l m r)).toList ↔
      x = m ∨ (x ∈ (path.fill (.node c l node r)).toList ∧ x ≠ node) :=
    fun x => mem_fill_node_iff hTnd
  have hmn : m ≠ node := fun e => hmT (e ▸ hnL)
  have hmms : m ∉ ms := (List.nodup_cons.1 hgnd).1
  -- Each new group lies within an old one: `m`'s within `node`'s, the others their own.
  have horig : ∀ b ∈ (path.fill (.node c l m r)).toList,
      (if b = m then node else b) ∈ (path.fill (.node c l node r)).toList := fun b hb => by
    by_cases e : b = m
    · rw [ite_eq_left e]; exact hnL
    · rw [ite_eq_right e]; exact (((hmemT b).1 hb).resolve_left e).1
  have hsub : ∀ b, ∀ x ∈ withGroup g m ms b, x ∈ g (if b = m then node else b) := fun b x hx => by
    by_cases e : b = m
    · subst e; rw [withGroup_self] at hx; rw [ite_eq_left rfl, he]; exact List.mem_cons_of_mem _ hx
    · rw [withGroup_of_ne e] at hx; rwa [ite_eq_right e]
  have hxm : ∀ b ∈ (path.fill (.node c l m r)).toList, ∀ x ∈ withGroup g m ms b, x ≠ m := by
    intro b hb x hx
    by_cases e : b = m
    · subst e; rw [withGroup_self] at hx; exact fun e' => hmms (e' ▸ hx)
    · rw [withGroup_of_ne e] at hx
      have hb' := ((hmemT b).1 hb).resolve_left e
      exact fun e' => hb'.2 (hg.apart b hb'.1 node hnL x hx (e' ▸ hmg))
  have hxT : ∀ b ∈ (path.fill (.node c l m r)).toList, ∀ x ∈ withGroup g m ms b,
      x ∉ (path.fill (.node c l node r)).toList :=
    fun b hb x hx => hg.outside _ (horig b hb) x (hsub b x hx)
  -- The chain links after both writes.
  have hnext : ∀ x, (unlinkFromChain (switchWith h m node) node x).next =
      if x = (h node).prev then m else (h x).next := fun x => by
    rw [unlinkFromChain_next, switchWith_prev, switchWith_next, switchWith_next, hnm]
  have hprev : ∀ x, (unlinkFromChain (switchWith h m node) node x).prev =
      if x = m then (h node).prev else (h x).prev := fun x => by
    rw [unlinkFromChain_prev, switchWith_prev, switchWith_next, switchWith_prev, hnm]
  -- `node`'s ring around its last member `q`: `node`, `m`, …, `q`, `node`.
  obtain ⟨l', q, hq⟩ := exists_concat_of_ne_nil (List.cons_ne_nil m ms)
  obtain ⟨-, -, hr₀⟩ := linked_cons_cons.1 hring
  have hr₀' : Linked h ((m :: ms) ++ [node]) := hr₀
  rw [hq, linked_concat_pair] at hr₀'
  obtain ⟨hr₁, -, hqp⟩ := hr₀'
  rw [hqp] at hnext hprev
  have hqg : q ∈ g node := by rw [he, hq]; simp
  have hring' : Linked (unlinkFromChain (switchWith h m node) node) (m :: ms ++ [m]) := by
    have hnd' : (l' ++ [q]).Nodup := hq ▸ hgnd
    rw [hq, List.append_assoc, List.singleton_append, linked_append_iff]
    refine ⟨hr₁.congr (fun x hx => ?_) (fun y hy => ?_), linked_pair.2 ⟨?_, ?_⟩⟩
    · rw [List.dropLast_concat] at hx
      have hxq : x ≠ q := fun e => (nodup_concat_iff.1 hnd').2 (e ▸ hx)
      rw [hnext, ite_eq_right hxq]
    · have hy' : y ∈ ms := by
        have : (l' ++ [q]).tail = ms := by rw [← hq]; rfl
        rwa [this] at hy
      rw [hprev, ite_eq_right (fun (e : y = m) => hmms (e ▸ hy'))]
    · rw [hnext, ite_eq_left rfl]
    · rw [hprev, ite_eq_left rfl]
  refine ⟨by simp [eraseCounted, hch, hatt, neighbour, hnm], hT₂,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- ring
    intro b hb
    by_cases e : b = m
    · subst e; rw [withGroup_self]; exact hring'
    · rw [withGroup_of_ne e]
      have hb' := ((hmemT b).1 hb).resolve_left e
      have hnr : ∀ y ∈ g node, ∀ x ∈ b :: g b, x ≠ y := fun y hy x hx e' =>
        hg.not_mem_ring hnL hb'.1 (Ne.symm hb'.2) (List.mem_cons_of_mem _ hy) (e' ▸ hx)
      refine (hg.ring b hb'.1).of_ring (fun x hx => ?_) (fun x hx => ?_)
      · rw [hnext, ite_eq_right (hnr q hqg x hx)]
      · rw [hprev, ite_eq_right (hnr m hmg x hx)]
  · -- detached
    intro b hb x hx
    have hx₀ := hsub b x hx
    have hxh := (hg.real _ (horig b hb) x hx₀).1
    have hxL := hxT b hb x hx
    have hC := hT.linksClosed
    rw [parent, unlinkFromChain_parent,
      switchWith_frame h m node (hxm b hb x hx) (ne_of_off hxh hxL (hC.child node (.inr hnL) _))
        (ne_of_off hxh hxL (hC.child node (.inr hnL) _))
        (ne_of_off hxh hxL (hC.parent node hnL))]
    exact hg.detached _ (horig b hb) x hx₀
  · exact fun b hb x hx => hg.real _ (horig b hb) x (hsub b x hx)
  · intro b hb
    by_cases e : b = m
    · subst e; rw [withGroup_self]; exact (List.nodup_cons.1 hgnd).2
    · rw [withGroup_of_ne e]; exact hg.nodup b (((hmemT b).1 hb).resolve_left e).1
  · intro b hb x hx hxt
    rcases (hmemT x).1 hxt with e | hx'
    · exact hxm b hb x hx e
    · exact hxT b hb x hx hx'.1
  · intro b hb d hd x hx hx'
    have e := hg.apart _ (horig b hb) _ (horig d hd) x (hsub b x hx) (hsub d x hx')
    by_cases eb : b = m <;> by_cases ed : d = m
    · exact eb.trans ed.symm
    · rw [ite_eq_left eb, ite_eq_right ed] at e
      exact absurd e.symm (((hmemT d).1 hd).resolve_left ed).2
    · rw [ite_eq_right eb, ite_eq_left ed] at e
      exact absurd e (((hmemT b).1 hb).resolve_left eb).2
    · rwa [ite_eq_right eb, ite_eq_right ed] at e
  · -- what the multi-tree stores
    intro x
    constructor
    · rintro (hx | ⟨b, hb, hx⟩)
      · rcases (hmemT x).1 hx with rfl | hx'
        · exact ⟨hmn, .inr ⟨node, hnL, hmg⟩⟩
        · exact ⟨hx'.2, .inl hx'.1⟩
      · have hxL := hxT b hb x hx
        exact ⟨fun e => hxL (e ▸ hnL), .inr ⟨_, horig b hb, hsub b x hx⟩⟩
    · rintro ⟨hxn, hx | ⟨b, hb, hx⟩⟩
      · exact .inl ((hmemT x).2 (.inr ⟨hx, hxn⟩))
      · by_cases e : b = node
        · subst e
          rw [he, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact .inl ((hmemT x).2 (.inl rfl))
          · exact .inr ⟨m, (hmemT m).2 (.inl rfl), by rw [withGroup_self]; exact hx⟩
        · have hbm : b ≠ m := fun e' => hmT (e' ▸ hb)
          exact .inr ⟨b, (hmemT b).2 (.inr ⟨hb, e⟩), by rw [withGroup_of_ne hbm]; exact hx⟩

/-! ## The `Node` branch: the tree operation, within its footprint -/

/-- Erasing a node from a tree with distinct addresses: `eraseAt`'s tree holds the old tree's
addresses but the node. -/
theorem mem_eraseAt_iff {path : Path Addr} {c : RBColor} {l r : RBNode Addr} {v x : Addr}
    (hnd : (path.fill (.node c l v r)).toList.Nodup) :
    x ∈ (eraseAt path (.node c l v r)).1.toList ↔
      x ∈ (path.fill (.node c l v r)).toList ∧ x ≠ v := by
  obtain ⟨hvl, hvr, hvpL, hvpR⟩ := not_mem_off_node hnd
  rw [eraseAt_toList]
  simp only [RBTree.RBNode.Path.fill_toList, RBTree.RBNode.Path.withList, RBNode.toList_node,
    List.mem_append, List.mem_cons]
  constructor
  · rintro ((hx | hx | hx) | hx)
    · exact ⟨.inl (.inl hx), fun e => hvpL (e ▸ hx)⟩
    · exact ⟨.inl (.inr (.inl hx)), fun e => hvl (e ▸ hx)⟩
    · exact ⟨.inl (.inr (.inr (.inr hx))), fun e => hvr (e ▸ hx)⟩
    · exact ⟨.inr hx, fun e => hvpR (e ▸ hx)⟩
  · rintro ⟨(hx | hx | rfl | hx) | hx, hxv⟩
    · exact .inl (.inl hx)
    · exact .inl (.inr (.inl hx))
    · exact absurd rfl hxv
    · exact .inl (.inr (.inr hx))
    · exact .inr hx

/-- **The groups survive the tree operations' writes**: from a tree `t` to a tree `t'` whose
attached nodes were `t`'s, a heap within the footprint of the sentinel and addresses of `t` keeps
the groups of `t'`'s attached nodes. -/
theorem Groups.of_footprint {h H : Heap} {head : Addr} {t t' : RBNode Addr} {L : List Addr}
    {g : Addr → List Addr} (hg : Groups h head t g) (hsub : ∀ x ∈ t'.toList, x ∈ t.toList)
    (hF : Footprint head L h H) (hL : ∀ x ∈ L, x ∈ t.toList) : Groups H head t' g where
  ring a ha := (hg.ring a (hsub a ha)).of_ring (fun x _ => hF.next x) (fun x _ => hF.prev x)
  detached a ha m hm := by
    have hm' := hg.outside a (hsub a ha) m hm
    rw [parent, hF.off m (hg.real a (hsub a ha) m hm).1 (fun e => hm' (hL m e))]
    exact hg.detached a (hsub a ha) m hm
  real a ha := hg.real a (hsub a ha)
  nodup a ha := hg.nodup a (hsub a ha)
  outside a ha m hm e := hg.outside a (hsub a ha) m hm (hsub m e)
  apart a ha b hb := hg.apart a (hsub a ha) b (hsub b hb)

/-- **`erase_counted`'s `Node` branch, with the chains**: erasing an attached node alone in its
group (`g node = []`, so not chained: `Groups.not_chained`) is what `eraseCounted_refines` says,
and the groups of the other attached nodes are kept, links and all; the multi-tree stores what it
stored, but `node`. It takes what `eraseCounted_refines` takes but `!chained`, which the groups
give. -/
theorem eraseCounted_node {fuel : Nat} {h : Heap} {head node P : Addr} {S : Side}
    {c : RBColor} {l r : RBNode Addr} {path : Path Addr} {g : Addr → List Addr}
    (hl : Located h head node P S (.node c l node r) path)
    (hg : Groups h head (path.fill (.node c l node r)) g) (he : g node = [])
    (hclean : EraseAtClean path (.node c l node r))
    (hroot : red? (path.fill (.node c l node r)) = false)
    (hf : (path.fill (.node c l node r)).depth ≤ fuel) :
    ∃ H, eraseCounted fuel h head node = some (H, .node, (eraseAt path (.node c l node r)).2) ∧
      Tree H head (eraseAt path (.node c l node r)).1 ∧
      Groups H head (eraseAt path (.node c l node r)).1 g ∧
      ∀ x, Stored (eraseAt path (.node c l node r)).1 g x ↔
        x ≠ node ∧ Stored (path.fill (.node c l node r)) g x := by
  have hTnd := (hl.2.fill hl.1).1.nodup
  have hnL : node ∈ (path.fill (.node c l node r)).toList := by simp
  obtain ⟨H, hH, hT, hF⟩ :=
    eraseCounted_refines_frame hl (hg.not_chained hnL he) hclean hroot hf
  have hmem := fun x => mem_eraseAt_iff (x := x) hTnd
  refine ⟨H, hH, hT, hg.of_footprint (fun x hx => ((hmem x).1 hx).1) hF (fun _ hx => hx),
    fun x => ⟨?_, ?_⟩⟩
  · rintro (hx | ⟨a, ha, hx⟩)
    · exact ((hmem x).1 hx).symm.imp id .inl
    · have ha' := ((hmem a).1 ha).1
      exact ⟨fun e => hg.outside a ha' x hx (e ▸ hnL), .inr ⟨a, ha', hx⟩⟩
  · rintro ⟨hxn, hx | ⟨a, ha, hx⟩⟩
    · exact .inl ((hmem x).2 ⟨hx, hxn⟩)
    · have han : a ≠ node := fun e => by rw [e, he] at hx; exact List.not_mem_nil hx
      exact .inr ⟨a, (hmem a).2 ⟨ha, han⟩, hx⟩


/-! ## `insert_counted`, with the chains -/

/-- **`insert_counted`, with the chains**: inserting a node the multi-tree does not store (a real
address) is what `insertCounted_refines` says, and the multi-tree then stores the node besides
what it stored. In the `Chain` branch, the tree is unchanged and the node joins, last, the group
of an attached node whose key compares equal to its own (`link_into_chain`); in the `Node`
branch, the tree holds the node and the old tree's addresses, and the node is attached alone in
its group (`attach_to`, then `insert_fixup`, which keeps every group). -/
theorem insertCounted_groups {α : Type _} {cmp : α → α → Ordering} {key : Addr → α}
    {fuel : Nat} {h : Heap} {head node : Addr} {T : RBNode Addr} {g : Addr → List Addr}
    (hT : Tree h head T) (hg : Groups h head T g) (hn : node ≠ head) (hn0 : node ≠ null)
    (hfresh : ¬ Stored T g node) (hroot : red? T = false) (hf : T.depth + 1 ≤ fuel) :
    ∃ H g', insertCounted cmp key fuel h head node =
        some (H, (insert (fun a b => cmp (key a) (key b)) T node).2) ∧
      Tree H head (insert (fun a b => cmp (key a) (key b)) T node).1 ∧
      Groups H head (insert (fun a b => cmp (key a) (key b)) T node).1 g' ∧
      (∀ x, Stored (insert (fun a b => cmp (key a) (key b)) T node).1 g' x ↔
        x = node ∨ Stored T g x) ∧
      (((insert (fun a b => cmp (key a) (key b)) T node).2.1 = .chain ∧
          (insert (fun a b => cmp (key a) (key b)) T node).1 = T ∧
          ∃ a ∈ T.toList, cmp (key node) (key a) = .eq ∧ g' = withGroup g a (g a ++ [node])) ∨
        ((insert (fun a b => cmp (key a) (key b)) T node).2.1 = .node ∧
          (∀ x, x ∈ (insert (fun a b => cmp (key a) (key b)) T node).1.toList ↔
            x = node ∨ x ∈ T.toList) ∧
          g' = withGroup g node [])) := by
  have hnT : node ∉ T.toList := fun e => hfresh (.inl e)
  have hng : ∀ b ∈ T.toList, node ∉ b :: g b := fun b hb e => by
    rcases List.mem_cons.1 e with rfl | e
    · exact hnT hb
    · exact hfresh (.inr ⟨b, hb, e⟩)
  obtain ⟨H, hH, hT', hbr⟩ := insertCounted_refines_frame (cmp := cmp) (key := key) (fuel := fuel)
    hT hn hn0 hnT hroot hf
  rcases hbr with ⟨hk, hT1, a, haT, hcmp, rfl⟩ | ⟨hk, hmem, last, s, hlast, hF⟩
  · -- `Chain`: `node` goes last in `a`'s group.
    rw [hT1] at hT' ⊢
    refine ⟨_, withGroup g a (g a ++ [node]), hH, hT', ?_, ?_, .inl ⟨hk, rfl, a, haT, hcmp, rfl⟩⟩
    · have hnext := linkIntoChain_next h node a
      have hprev := linkIntoChain_prev h node a
      have hgnd := hg.nodup_cons haT
      -- `a`'s ring ends at `q`, `a`'s `prev`.
      obtain ⟨l', q, hq⟩ := exists_concat_of_ne_nil (List.cons_ne_nil a (g a))
      have hr := hg.ring a haT
      rw [hq, linked_concat_pair] at hr
      obtain ⟨hr₁, -, hqp⟩ := hr
      rw [hqp] at hnext hprev
      have hqr : q ∈ a :: g a := by rw [hq]; simp
      have hnq : node ≠ q := fun e => hng a haT (e ▸ hqr)
      have hna : node ≠ a := fun e => hnT (e ▸ haT)
      -- What every write leaves: the links of addresses off `q`, `node` and `a`.
      have hoffn : ∀ x, x ≠ q → x ≠ node → (linkIntoChain h node a x).next = (h x).next :=
        fun x h₁ h₂ => by rw [hnext, ite_eq_right h₁, ite_eq_right h₂]
      have hoffp : ∀ x, x ≠ a → x ≠ node → (linkIntoChain h node a x).prev = (h x).prev :=
        fun x h₁ h₂ => by rw [hprev, ite_eq_right h₁, ite_eq_right h₂]
      have hsub : ∀ b, ∀ x ∈ withGroup g a (g a ++ [node]) b, x = node ∨ x ∈ g b := fun b x hx => by
        by_cases e : b = a
        · subst e; rw [withGroup_self, List.mem_append, List.mem_singleton] at hx
          exact hx.symm
        · rw [withGroup_of_ne e] at hx; exact .inr hx
      refine ⟨fun b hb => ?_, fun b hb x hx => ?_, fun b hb x hx => ?_, fun b hb => ?_,
        fun b hb x hx e => ?_, fun b hb d hd x hx hx' => ?_⟩
      · by_cases e : b = a
        · subst e
          rw [withGroup_self]
          have hl : b :: (g b ++ [node]) ++ [b] = l' ++ q :: node :: [b] := by
            rw [← List.cons_append, hq]; simp
          rw [hl, linked_append_iff]
          refine ⟨hr₁.congr (fun x hx => ?_) (fun y hy => ?_), ?_⟩
          · rw [List.dropLast_concat] at hx
            have hxl : x ∈ b :: g b := by rw [hq]; exact List.mem_append_left _ hx
            refine hoffn x (fun e => ?_) (fun e => hng b hb (e ▸ hxl))
            exact (nodup_concat_iff.1 (hq ▸ hgnd)).2 (e ▸ hx)
          · have hy' : y ∈ g b := by
              have : (l' ++ [q]).tail = g b := by rw [← hq]; rfl
              rwa [this] at hy
            exact hoffp y (fun e => hg.outside b hb y hy' (e ▸ hb))
              (fun e => hfresh (.inr ⟨b, hb, e ▸ hy'⟩))
          · refine linked_cons_cons.2 ⟨by rw [hnext, ite_eq_left rfl], ?_, linked_pair.2 ⟨?_, ?_⟩⟩
            · rw [hprev, ite_eq_right hna, ite_eq_left rfl]
            · rw [hnext, ite_eq_right hnq, ite_eq_left rfl]
            · rw [hprev, ite_eq_left rfl]
        · rw [withGroup_of_ne e]
          refine (hg.ring b hb).of_ring (fun x hx => ?_) (fun x hx => ?_)
          · exact hoffn x (fun e' => hg.not_mem_ring haT hb (Ne.symm e) hqr (e' ▸ hx))
              (fun e' => hng b hb (e' ▸ hx))
          · exact hoffp x (fun e' => hg.not_mem_ring haT hb (Ne.symm e) (List.mem_cons_self ..)
              (e' ▸ hx)) (fun e' => hng b hb (e' ▸ hx))
      · rcases hsub b x hx with rfl | hx'
        · exact linkIntoChain_parent_this h x a
        · have hxn : x ≠ node := fun e => hfresh (.inr ⟨b, hb, e ▸ hx'⟩)
          rw [parent, linkIntoChain_parent h node a hxn]
          exact hg.detached b hb x hx'
      · rcases hsub b x hx with rfl | hx'
        · exact ⟨hn, hn0⟩
        · exact hg.real b hb x hx'
      · by_cases e : b = a
        · subst e
          rw [withGroup_self]
          exact nodup_concat_iff.2 ⟨hg.nodup b hb, fun e => hfresh (.inr ⟨b, hb, e⟩)⟩
        · rw [withGroup_of_ne e]; exact hg.nodup b hb
      · rcases hsub b x hx with rfl | hx'
        · exact hnT e
        · exact hg.outside b hb x hx' e
      · rcases hsub b x hx with rfl | hxb <;> rcases hsub d x hx' with e | hxd
        · by_cases eb : b = a <;> by_cases ed : d = a
          · exact eb.trans ed.symm
          · rw [withGroup_of_ne ed] at hx'; exact absurd (.inr ⟨d, hd, hx'⟩) hfresh
          · rw [withGroup_of_ne eb] at hx; exact absurd (.inr ⟨b, hb, hx⟩) hfresh
          · rw [withGroup_of_ne eb] at hx; exact absurd (.inr ⟨b, hb, hx⟩) hfresh
        · exact absurd (.inr ⟨d, hd, hxd⟩) hfresh
        · exact absurd (.inr ⟨b, hb, e ▸ hxb⟩) hfresh
        · exact hg.apart b hb d hd x hxb hxd
    · intro x
      constructor
      · rintro (hx | ⟨b, hb, hx⟩)
        · exact .inr (.inl hx)
        · by_cases e : b = a
          · subst e
            rw [withGroup_self, List.mem_append, List.mem_singleton] at hx
            exact hx.elim (fun hx => .inr (.inr ⟨b, hb, hx⟩)) .inl
          · rw [withGroup_of_ne e] at hx; exact .inr (.inr ⟨b, hb, hx⟩)
      · rintro (rfl | hx | ⟨b, hb, hx⟩)
        · exact .inr ⟨a, haT, by rw [withGroup_self]; simp⟩
        · exact .inl hx
        · refine .inr ⟨b, hb, ?_⟩
          by_cases e : b = a
          · subst e; rw [withGroup_self]; exact List.mem_append_left _ hx
          · rwa [withGroup_of_ne e]
  · -- `Node`: `node` attached alone in its group, then `insert_fixup` within its footprint.
    refine ⟨H, withGroup g node [], hH, hT', ?_, ?_, .inr ⟨hk, hmem, rfl⟩⟩
    · have hgA : Groups (attachTo h node last s) head
          (insert (fun a b => cmp (key a) (key b)) T node).1 (withGroup g node []) := by
        have hb' : ∀ b ∈ (insert (fun a b => cmp (key a) (key b)) T node).1.toList, b ≠ node →
            b ∈ T.toList := fun b hb e => ((hmem b).1 hb).resolve_left e
        have hoff : ∀ b ∈ T.toList, ∀ m ∈ g b, attachTo h node last s m = h m := fun b hb m hm =>
          attachTo_frame h node last s (fun e => hng b hb (e ▸ List.mem_cons_of_mem _ hm))
            (ne_of_off (hg.real b hb m hm).1 (hg.outside b hb m hm) hlast)
        refine ⟨fun b hb => ?_, fun b hb m hm => ?_, fun b hb m hm => ?_, fun b hb => ?_,
          fun b hb m hm e => ?_, fun b hb d hd m hm hm' => ?_⟩
        · by_cases e : b = node
          · subst e
            rw [withGroup_self]
            exact linked_pair.2 ⟨by rw [attachTo_next, ite_eq_left rfl],
              by rw [attachTo_prev, ite_eq_left rfl]⟩
          · rw [withGroup_of_ne e]
            have hbT := hb' b hb e
            refine (hg.ring b hbT).of_ring (fun x hx => ?_) (fun x hx => ?_)
            · rw [attachTo_next, ite_eq_right (fun (e' : x = node) => hng b hbT (e' ▸ hx))]
            · rw [attachTo_prev, ite_eq_right (fun (e' : x = node) => hng b hbT (e' ▸ hx))]
        · by_cases e : b = node
          · subst e; rw [withGroup_self] at hm; exact absurd hm (List.not_mem_nil)
          · rw [withGroup_of_ne e] at hm
            rw [parent, hoff b (hb' b hb e) m hm]
            exact hg.detached b (hb' b hb e) m hm
        · by_cases e : b = node
          · subst e; rw [withGroup_self] at hm; exact absurd hm (List.not_mem_nil)
          · rw [withGroup_of_ne e] at hm; exact hg.real b (hb' b hb e) m hm
        · by_cases e : b = node
          · subst e; rw [withGroup_self]; exact List.nodup_nil
          · rw [withGroup_of_ne e]; exact hg.nodup b (hb' b hb e)
        · by_cases eb : b = node
          · subst eb; rw [withGroup_self] at hm; exact absurd hm (List.not_mem_nil)
          · rw [withGroup_of_ne eb] at hm
            rcases (hmem m).1 e with rfl | e
            · exact hfresh (.inr ⟨b, hb' b hb eb, hm⟩)
            · exact hg.outside b (hb' b hb eb) m hm e
        · by_cases eb : b = node
          · subst eb; rw [withGroup_self] at hm; exact absurd hm (List.not_mem_nil)
          · by_cases ed : d = node
            · subst ed; rw [withGroup_self] at hm'; exact absurd hm' (List.not_mem_nil)
            · rw [withGroup_of_ne eb] at hm; rw [withGroup_of_ne ed] at hm'
              exact hg.apart b (hb' b hb eb) d (hb' d hd ed) m hm hm'
      exact hgA.of_footprint (fun _ hx => hx) hF (fun _ hx => hx)
    · intro x
      constructor
      · rintro (hx | ⟨b, hb, hx⟩)
        · exact ((hmem x).1 hx).imp_right .inl
        · by_cases e : b = node
          · subst e; rw [withGroup_self] at hx; exact absurd hx (List.not_mem_nil)
          · rw [withGroup_of_ne e] at hx
            exact .inr (.inr ⟨b, ((hmem b).1 hb).resolve_left e, hx⟩)
      · rintro (rfl | hx | ⟨b, hb, hx⟩)
        · exact .inl ((hmem x).2 (.inl rfl))
        · exact .inl ((hmem x).2 (.inr hx))
        · have hbn : b ≠ node := fun e => hnT (e ▸ hb)
          exact .inr ⟨b, (hmem b).2 (.inr hb), by rw [withGroup_of_ne hbn]; exact hx⟩


/-! ## The members' keys -/

/-- **Each group shares its attached node's key**: in the order `cmp` on keys `key`, every
member of `a`'s group compares equal to `a`. Kept apart from `Groups`, so that the chains' proofs
need nothing of the order. -/
def Keyed {α : Type _} (cmp : α → α → Ordering) (key : Addr → α) (t : RBNode Addr)
    (g : Addr → List Addr) : Prop :=
  ∀ a ∈ t.toList, ∀ m ∈ g a, cmp (key m) (key a) = .eq

/-- **The `Link` branch keeps the keys**: `eraseCounted_link`'s groups. -/
theorem Keyed.link {α : Type _} {cmp : α → α → Ordering} {key : Addr → α} {t : RBNode Addr}
    {g : Addr → List Addr} (hk : Keyed cmp key t g) (a m : Addr) :
    Keyed cmp key t (withGroup g a ((g a).erase m)) := fun b hb x hx => by
  by_cases e : b = a
  · subst e; rw [withGroup_self] at hx; exact hk b hb x (List.mem_of_mem_erase hx)
  · rw [withGroup_of_ne e] at hx; exact hk b hb x hx

/-- **The `Promote` branch keeps the tree of keys, up to `cmp`**: the member `m` that
`eraseCounted_promote` puts in `node`'s place compares equal to `node`, and the groups, `m`
heading the rest of `node`'s, keep the keys. The second half needs `cmp` transitive
(`Std.TransCmp`): `node`'s other members compared equal to `node`, and now to `m`. -/
theorem Keyed.promote {α : Type _} {cmp : α → α → Ordering} [Std.TransCmp cmp] {key : Addr → α}
    {t t' : RBNode Addr} {g : Addr → List Addr} {node m : Addr} {ms : List Addr}
    (hk : Keyed cmp key t g) (hn : node ∈ t.toList) (he : g node = m :: ms)
    (ht' : ∀ b ∈ t'.toList, b = m ∨ b ∈ t.toList) :
    cmp (key m) (key node) = .eq ∧ Keyed cmp key t' (withGroup g m ms) := by
  have hm : cmp (key m) (key node) = .eq := hk node hn m (by rw [he]; exact List.mem_cons_self ..)
  refine ⟨hm, fun b hb x hx => ?_⟩
  by_cases e : b = m
  · subst e
    rw [withGroup_self] at hx
    exact Std.TransCmp.eq_trans (hk node hn x (by rw [he]; exact List.mem_cons_of_mem _ hx))
      (Std.OrientedCmp.eq_symm hm)
  · rw [withGroup_of_ne e] at hx
    exact hk b ((ht' b hb).resolve_left e) x hx

/-- **The `Node` branch keeps the keys**: a tree of fewer attached nodes, the same groups
(`eraseCounted_node`). -/
theorem Keyed.subtree {α : Type _} {cmp : α → α → Ordering} {key : Addr → α}
    {t t' : RBNode Addr} {g : Addr → List Addr} (hk : Keyed cmp key t g)
    (ht' : ∀ b ∈ t'.toList, b ∈ t.toList) : Keyed cmp key t' g :=
  fun b hb => hk b (ht' b hb)

/-- **`insert_counted` keeps the keys**: in the `Chain` branch, the node joins a group whose
attached node compares equal to it; in the `Node` branch, it is attached alone in its group
(`insertCounted_groups`). -/
theorem Keyed.insert {α : Type _} {cmp : α → α → Ordering} {key : Addr → α}
    {t t' : RBNode Addr} {g : Addr → List Addr} {node : Addr} (hk : Keyed cmp key t g)
    (ht' : ∀ b ∈ t'.toList, b = node ∨ b ∈ t.toList) :
    (∀ a ∈ t.toList, cmp (key node) (key a) = .eq →
      Keyed cmp key t (withGroup g a (g a ++ [node]))) ∧
      Keyed cmp key t' (withGroup g node []) := by
  refine ⟨fun a ha heq b hb x hx => ?_, fun b hb x hx => ?_⟩
  · by_cases e : b = a
    · subst e
      rw [withGroup_self, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hk b hb x hx
      · exact heq
    · rw [withGroup_of_ne e] at hx; exact hk b hb x hx
  · by_cases e : b = node
    · subst e; rw [withGroup_self] at hx; exact absurd hx List.not_mem_nil
    · rw [withGroup_of_ne e] at hx; exact hk b ((ht' b hb).resolve_left e) x hx


/-! ## Each hypothesis is needed

`CONVENTIONS.md`, § *Statements say what the doc says*: for each hypothesis about the state the
theorems above start from (`head ≠ null` for `Promote`; `g node = []`, `EraseAtClean` and the
black root for the `Node` branch; the black root for `insert_counted`), a heap that meets every
other hypothesis, and on which the conclusion fails, checked by the kernel (`decide`). The
`Node` branch's and `insert_counted`'s heaps are step 4a's (`Counted.lean`), whose nodes are
alone in their groups (`Groups.alone`); the theorems' other hypotheses say what the input is (a
located node, a member of a group, a node not stored) or bound the fuel. -/

/-- **Every attached node alone in its group**: a tree whose nodes' `prev` and `next` are
themselves has the empty groups. -/
theorem Groups.alone {h : Heap} {head : Addr} {t : RBNode Addr}
    (hself : ∀ a ∈ t.toList, (h a).prev = a ∧ (h a).next = a) :
    Groups h head t (fun _ => []) where
  ring a ha := linked_pair.2 ⟨(hself a ha).2, (hself a ha).1⟩
  detached _ _ _ hm := absurd hm List.not_mem_nil
  real _ _ _ hm := absurd hm List.not_mem_nil
  nodup _ _ := List.nodup_nil
  outside _ _ _ hm := absurd hm List.not_mem_nil
  apart _ _ _ _ _ hm := absurd hm List.not_mem_nil

/-- The heap of `eraseCounted_promote_needs_headNotNull`: the tree `(· 2B ·)` with the sentinel
at the null address 0, node 2's group holding 3. -/
private def cexHeapNullHead : Heap := fun a =>
  if a = 0 then { left := 2, right := 0, parent := 0 }
  else if a = 2 then { left := 0, right := 0, prev := 3, next := 3, parent := 0 }
  else if a = 3 then { prev := 2, next := 2 }
  else {}

/-- **`eraseCounted_promote` needs `head ≠ null`**: with the sentinel at the null address, the
root's `parent` word holds null, so `is_attached` reads the attached root 2 as a member and
`erase_counted` unlinks it (`Link`) instead of promoting 3. -/
theorem eraseCounted_promote_needs_headNotNull : ∃ (fuel : Nat) (h : Heap) (head node P : Addr)
    (S : Side) (c : RBColor) (l r : RBNode Addr) (path : Path Addr) (g : Addr → List Addr)
    (m : Addr) (ms : List Addr),
    Located h head node P S (.node c l node r) path ∧
      Groups h head (path.fill (.node c l node r)) g ∧ g node = m :: ms ∧ ¬ head ≠ null ∧
      ¬ (eraseCounted fuel h head node =
          some (unlinkFromChain (switchWith h m node) node, .promote, 0) ∧
        Tree (unlinkFromChain (switchWith h m node) node) head (path.fill (.node c l m r)) ∧
        Groups (unlinkFromChain (switchWith h m node) node) head (path.fill (.node c l m r))
          (withGroup g m ms) ∧
        ∀ x, Stored (path.fill (.node c l m r)) (withGroup g m ms) x ↔
          x ≠ node ∧ Stored (path.fill (.node c l node r)) g x) := by
  refine ⟨1, cexHeapNullHead, 0, 2, 0, .left, .black, .nil, .nil, .root,
    fun a => if a = 2 then [3] else [], 3, [], ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by decide,
    by decide, ?_⟩
  · exact .node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil
  · exact .root (by decide) (by decide) (by decide)
  · intro a ha
    have ha : a = 2 := by simpa using ha
    subst ha
    exact linked_cons_cons.2 ⟨by decide, by decide, linked_pair.2 ⟨by decide, by decide⟩⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · rintro ⟨e, -⟩
    have e₁ := eq_of_map_eq_some (f := fun r => r.2.1) (v := .link) e (by decide)
    simp at e₁


/-- The heap of `eraseCounted_node_needs_alone`: the tree `(· 2B ·)`, node 2's group holding 3. -/
private def cexHeapGroup : Heap := fun a =>
  if a = 1 then { left := 2, right := 1, parent := 1 }
  else if a = 2 then { left := 1, right := 1, prev := 3, next := 3, parent := 1 }
  else if a = 3 then { prev := 2, next := 2 }
  else {}

/-- **`eraseCounted_node` needs `g node = []`**: a node whose group holds another member hands
its position to it (`Promote`), so `erase_counted` does not return `Node`. -/
theorem eraseCounted_node_needs_alone : ∃ (fuel : Nat) (h : Heap) (head node P : Addr)
    (S : Side) (c : RBColor) (l r : RBNode Addr) (path : Path Addr) (g : Addr → List Addr),
    Located h head node P S (.node c l node r) path ∧
      Groups h head (path.fill (.node c l node r)) g ∧ ¬ g node = [] ∧
      EraseAtClean path (.node c l node r) ∧ red? (path.fill (.node c l node r)) = false ∧
      (path.fill (.node c l node r)).depth ≤ fuel ∧
      ¬ ∃ H, eraseCounted fuel h head node = some (H, .node, (eraseAt path (.node c l node r)).2) ∧
        Tree H head (eraseAt path (.node c l node r)).1 ∧
        Groups H head (eraseAt path (.node c l node r)).1 g ∧
        ∀ x, Stored (eraseAt path (.node c l node r)).1 g x ↔
          x ≠ node ∧ Stored (path.fill (.node c l node r)) g x := by
  refine ⟨1, cexHeapGroup, 1, 2, 1, .left, .black, .nil, .nil, .root,
    fun a => if a = 2 then [3] else [], ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by decide, ?_,
    by decide, by decide, ?_⟩
  · exact .node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil
  · exact .root (by decide) (by decide) (by decide)
  · intro a ha
    have ha : a = 2 := by simpa using ha
    subst ha
    exact linked_cons_cons.2 ⟨by decide, by decide, linked_pair.2 ⟨by decide, by decide⟩⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · simp only [EraseAtClean, DelFixClean, imp_self]
  · rintro ⟨H, e, -⟩
    have e₁ := eq_of_map_eq_some (f := fun r => r.2.1) (v := .promote) e (by decide)
    simp at e₁

/-- The heap of `eraseCounted_node_needs_eraseAtClean`: the unbalanced tree `((· 3B ·) 2B ·)`
(step 4a's `eraseCounted_refines_needs_eraseAtClean`). -/
private def cexHeapGroupsUnclean : Heap := fun a =>
  if a = 1 then { left := 2, right := 1, parent := 1 }
  else if a = 2 then { left := 3, right := 1, prev := 2, next := 2, parent := 1 }
  else if a = 3 then { left := 1, right := 1, prev := 3, next := 3, parent := 2 }
  else {}

/-- **`eraseCounted_node` needs `EraseAtClean`**: step 4a's counterexample, its nodes alone in
their groups. Erasing the black leaf 3, whose sibling is empty, `erase_fixup` paints the sentinel
red, so the heap is no tree at all. -/
theorem eraseCounted_node_needs_eraseAtClean : ∃ (fuel : Nat) (h : Heap) (head node P : Addr)
    (S : Side) (c : RBColor) (l r : RBNode Addr) (path : Path Addr) (g : Addr → List Addr),
    Located h head node P S (.node c l node r) path ∧
      Groups h head (path.fill (.node c l node r)) g ∧ g node = [] ∧
      ¬ EraseAtClean path (.node c l node r) ∧ red? (path.fill (.node c l node r)) = false ∧
      (path.fill (.node c l node r)).depth ≤ fuel ∧
      ¬ ∃ H, eraseCounted fuel h head node = some (H, .node, (eraseAt path (.node c l node r)).2) ∧
        Tree H head (eraseAt path (.node c l node r)).1 ∧
        Groups H head (eraseAt path (.node c l node r)).1 g ∧
        ∀ x, Stored (eraseAt path (.node c l node r)).1 g x ↔
          x ≠ node ∧ Stored (path.fill (.node c l node r)) g x := by
  refine ⟨3, cexHeapGroupsUnclean, 1, 3, 2, .left, .black, .nil, .nil, .left .black .root 2 .nil,
    fun _ => [], ⟨?_, ?_⟩, Groups.alone (by decide), rfl, ?_, by decide, by decide, ?_⟩
  · exact .node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil
  · exact .left (by decide) (by decide) (by decide) (by decide) .nil
      (.root (by decide) (by decide) (by decide))
  · simp [EraseAtClean, DelFixClean, red?]
  · rintro ⟨H, e, hT, -⟩
    have hr : (H 1).red = true :=
      eq_of_map_eq_some (f := fun r => (r.1 1).red) e (by decide)
    obtain ⟨-, -, this⟩ := hT
    rw [hr] at this
    cases this

/-- The heap of `eraseCounted_node_needs_blackRoot`: the tree
`(((· 3B ·) 6B ·) 2R (· 4B (· 5R ·)))`, a red root (step 4a's
`eraseCounted_refines_needs_blackRoot`). -/
private def cexHeapGroupsRedRoot : Heap := fun a =>
  if a = 1 then { left := 2, right := 1, parent := 1 }
  else if a = 2 then { left := 6, right := 4, prev := 2, next := 2, parent := 1, red := true }
  else if a = 3 then { left := 1, right := 1, prev := 3, next := 3, parent := 6 }
  else if a = 4 then { left := 1, right := 5, prev := 4, next := 4, parent := 2, side := .right }
  else if a = 5 then
    { left := 1, right := 1, prev := 5, next := 5, parent := 4, red := true, side := .right }
  else if a = 6 then { left := 3, right := 1, prev := 6, next := 6, parent := 2 }
  else {}

/-- The path of node 6 in `cexHeapGroupsRedRoot`'s tree, for
`eraseCounted_node_needs_blackRoot`. -/
private def cexPathGroupsRedRoot : Path Addr :=
  .left .red .root 2 (.node .black .nil 4 (.node .red .nil 5 .nil))

/-- **`eraseCounted_node` needs the black root**: step 4a's counterexample, its nodes alone in
their groups. Erasing 6, `erase_fixup`'s final `make_black` lands on the root it read on entry,
2, and the heap's new root 4 ends red, `eraseAt`'s black. -/
theorem eraseCounted_node_needs_blackRoot : ∃ (fuel : Nat) (h : Heap) (head node P : Addr)
    (S : Side) (c : RBColor) (l r : RBNode Addr) (path : Path Addr) (g : Addr → List Addr),
    Located h head node P S (.node c l node r) path ∧
      Groups h head (path.fill (.node c l node r)) g ∧ g node = [] ∧
      EraseAtClean path (.node c l node r) ∧ ¬ red? (path.fill (.node c l node r)) = false ∧
      (path.fill (.node c l node r)).depth ≤ fuel ∧
      ¬ ∃ H, eraseCounted fuel h head node = some (H, .node, (eraseAt path (.node c l node r)).2) ∧
        Tree H head (eraseAt path (.node c l node r)).1 ∧
        Groups H head (eraseAt path (.node c l node r)).1 g ∧
        ∀ x, Stored (eraseAt path (.node c l node r)).1 g x ↔
          x ≠ node ∧ Stored (path.fill (.node c l node r)) g x := by
  obtain ⟨r₀, hs⟩ : ∃ r₀, stage2L .red .root 2 (.node .black .nil 4 (.node .red .nil 5 .nil))
      (.node .black .nil 3 .nil) = some r₀ := by
    cases hs : stage2L .red .root 2 (.node .black .nil 4 (.node .red .nil 5 .nil))
        (.node .black .nil 3 .nil) with
    | none => exact absurd (stage2L_none hs).2 (by decide)
    | some r₀ => exact ⟨r₀, rfl⟩
  have hr₀ := stage2L_red? hs
  refine ⟨4, cexHeapGroupsRedRoot, 1, 6, 2, .left, .black, .node .black .nil 3 .nil, .nil,
    cexPathGroupsRedRoot, fun _ => [], ⟨?_, ?_⟩, Groups.alone (by decide), rfl, ?_, by decide,
    by decide, ?_⟩
  · exact .node (by decide) (by decide) (by decide) (by decide) (by decide)
      (.node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil) .nil
  · exact .left (by decide) (by decide) (by decide) (by decide)
      (.node (by decide) (by decide) (by decide) (by decide) (by decide) .nil
        (.node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil))
      (.root (by decide) (by decide) (by decide))
  · intro _
    simp only [cexPathGroupsRedRoot, DelFixClean, red?_black, Bool.false_eq_true, ne_eq,
      reduceCtorEq, not_false_eq_true, hs, true_and, false_or, false_implies]
  · rintro ⟨H, e, hT, -⟩
    have hroot : red H (H 1).left = true :=
      eq_of_map_eq_some (f := fun r => (r.1 (r.1 1).left).red) e (by decide)
    obtain ⟨hrep, -, hblack⟩ := hT
    rw [Rep.red_eq hrep hblack] at hroot
    simp only [eraseAt, cexPathGroupsRedRoot, delFix_left_black_some rfl hs, hr₀] at hroot
    cases hroot

/-- The heap of `insertCounted_groups_needs_blackRoot`: the tree `(· 2R ·)`, a red root (step
4a's `insertCounted_refines_needs_blackRoot`). -/
private def cexHeapGroupsInsRedRoot : Heap := fun a =>
  if a = 1 then { left := 2, right := 1, parent := 1 }
  else if a = 2 then { left := 1, right := 1, prev := 2, next := 2, parent := 1, red := true }
  else {}

/-- **`insertCounted_groups` needs the black root**: step 4a's counterexample, its node alone in
its group. Inserting 3 below the red root 2, the Rust's `insert_fixup` rotates at the sentinel,
and the heap represents only the empty tree, not `insert`'s tree, which holds 3. -/
theorem insertCounted_groups_needs_blackRoot :
    ∃ (fuel : Nat) (h : Heap) (head node : Addr) (T : RBNode Addr) (g : Addr → List Addr),
      Tree h head T ∧ Groups h head T g ∧ node ≠ head ∧ node ≠ null ∧ ¬ Stored T g node ∧
      ¬ red? T = false ∧ T.depth + 1 ≤ fuel ∧
      ¬ ∃ H g', insertCounted compare id fuel h head node =
          some (H, (insert (fun a b => compare (id a) (id b)) T node).2) ∧
        Tree H head (insert (fun a b => compare (id a) (id b)) T node).1 ∧
        Groups H head (insert (fun a b => compare (id a) (id b)) T node).1 g' ∧
        (∀ x, Stored (insert (fun a b => compare (id a) (id b)) T node).1 g' x ↔
          x = node ∨ Stored T g x) ∧
        (((insert (fun a b => compare (id a) (id b)) T node).2.1 = .chain ∧
            (insert (fun a b => compare (id a) (id b)) T node).1 = T ∧
            ∃ a ∈ T.toList, compare (id node) (id a) = .eq ∧
              g' = withGroup g a (g a ++ [node])) ∨
          ((insert (fun a b => compare (id a) (id b)) T node).2.1 = .node ∧
            (∀ x, x ∈ (insert (fun a b => compare (id a) (id b)) T node).1.toList ↔
              x = node ∨ x ∈ T.toList) ∧
            g' = withGroup g node [])) := by
  refine ⟨3, cexHeapGroupsInsRedRoot, 1, 3, .node .red .nil 2 .nil, fun _ => [],
    ⟨?_, by decide, by decide⟩, Groups.alone (by decide), by decide, by decide,
    fun hs => ?_, by decide, by decide, ?_⟩
  · exact .node (by decide) (by decide) (by decide) (by decide) (by decide) .nil .nil
  · rcases hs with hs | ⟨_, _, hs⟩
    · exact absurd hs (by decide)
    · exact List.not_mem_nil hs
  · rintro ⟨H, _, e, hT, -⟩
    have hl : (H 1).left = 1 :=
      eq_of_map_eq_some (f := fun r => (r.1 1).left) e (by decide)
    obtain ⟨hr, -, -⟩ := hT
    rw [hl] at hr
    have hm : 3 ∈ (insert (fun a b => compare (id a) (id b)) (.node .red .nil 2 .nil) 3).1.toList :=
      by decide
    rw [hr.eq_nil_of_head] at hm
    simp at hm


end Heap

end Oris.RB
