# Design note — the heap layer (`Oris/RB/Heap.lean` and `Oris/RB/Heap/`)

*Status: agreed, 2026-11-14. Every step is done (§5; 1, 1b and 2 by 2026-11-15, 3a and 3b on
2026-11-21, 3c on 2026-11-22, 3d on 2026-12-06, 4a, 4b and 4c on 2026-12-07). Decisions taken are
recorded in §7.*

*Numbering.* "Step N" (with its parts 1b, 3a–3d and 4a–4c) is always a row of §5's plan; "§4,
theorem N" is an item of §4's list of theorems. Step 3a is theorem 2, 3b theorem 3, 3c theorem 4,
3d theorem 5, 4a and 4b theorem 6, and 4c theorem 7.

`Oris/RB/Fixup.lean` proves `rbtree.rs`'s red-black algorithm correct **on zippers**: a node
together with its chain of parents is a `(subtree, path)` pair, and the fix-ups are functions on
that pair. What it does not prove is that the Rust's pointer code performs those zipper steps.
Before this layer, that correspondence rested on the transcription being reviewable and on the
20,000-operation cross-check. The heap layer proves it, against a model heap on which the Rust's
pointer code runs write by write (`Heap/Model.lean`); that model's own faithfulness to the Rust
is what review and the cross-check now check (step 1b).

It also settles the one open question the first stage left: the ports' `erase_fixup` reads the
root once, where HPHA re-reads it (`ROADMAP.md`, § Machine-checked proofs). Step 3d settled it:
the two readings agree, given a black root (§4, theorem 5; §6).

## 1. What the Rust does that the model must capture

From `Rust/src/rbtree.rs`. `orisnitsa`'s node is the same on-heap layout (`NodeBase` is an
`extern struct` in Zig, `#[repr(C)]` in Rust, "frozen" by the cross-port invariant), so the model
covers both ports' layout. The proofs, like the cross-check, are against the Rust's code.

- **A node is five words** (`NodeBase`): `children[2]`, `neighbours[2]` (the equal-key chain),
  and a tagged `parent` word whose bit 0 is the node's colour (1 = red) and bit 1 the side it
  hangs on (1 = right).
- **The sentinel `head` is every empty subtree.** Every nil child link points to `head`.
  `head.children[Left]` is the root, and `head.children[Right] == head` is what `is_nil` tests.
  The root's `parent` is `head`, side left. `head` is black, and must stay black: `insert_fixup`
  stops on `red(p)` when `p` is `head`.
- **`head`'s `parent` and side bit are scratch space.**
  - `erase_counted` writes them through `substitute_with(repl, repl_child)` when `repl_child` is
    `head`. That is how `erase_fixup`, starting from an empty hole, finds the hole's parent and
    side.
  - `switch_with(repl, node)` then overwrites them when one of `node`'s children is `head` at
    the time of the call: in a two-child erase whose successor `repl` was `node`'s right child
    with no right child, it writes the scratch `parent` as `repl`, side right, which is where the
    hole now is. That second value is the one `erase_fixup` reads, so the hole invariant of
    step 3c (§4, theorem 4) holds after `switch_with`, not after `substitute_with`.
  - `rotate` overwrites them whenever the child it moves across (`top_s_child`) is `head`.
  - `Fixup.lean` leaves this field out (the "sentinel's scratch `parent`" in its module doc).
- **Equal keys form a chain**, not duplicate tree nodes. One member of each group is attached to
  the tree (non-null `parent`); the others are threaded on `neighbours`, a circular list, with null
  `parent` and null children.
  - `insert_counted`'s `Chain` branch links the new node into the group.
  - `erase_counted`'s `Link` branch unlinks a non-attached member.
  - `Promote` moves the next member into the attached member's tree position (`switch_with`), so
    **a different address now sits at the same tree position, with an equal key**. A two-child
    `Node` erase does the same with the in-order successor.
- **Tree operations never allocate or free.** The caller hands in nodes that already exist, and
  keys never change.

## 2. Modelling decisions (proposed)

| Question | Proposal | Why |
|---|---|---|
| Addresses (**decided**, §7) | `abbrev Addr := Nat`, with `0` as the null pointer and an invariant that no node lives at `0` | The Rust compares against null (`is_attached`, `link_into_chain`), so null should be a value, as in the Rust. Address arithmetic is never needed here. |
| The heap | A total function `Heap := Addr → NodeRec`, updated pointwise | No allocation happens inside tree operations, so there is no domain to track. Liveness is part of the abstraction relation (§3). Pointwise update keeps the frame lemmas trivial. |
| A node | `structure NodeRec where left right prev next parent : Addr; red side : Bool` | One field per Rust field; the tagged word split into its three parts, as `TaggedPtr`'s accessors split it. |
| Keys | A fixed function `key : Addr → α` with a `cmp` satisfying `Std.TransCmp` | Keys never change (§1), and the Rust's `T::cmp` compares the keys of two nodes. |
| The abstract tree | `RBNode Addr`, ordered by `fun a b => cmp (key a) (key b)` | A tree of **addresses**, not of keys, so node identity survives. That identity is what `Promote`, `switch_with` and the cached-root question are about. `Fixup.lean`'s theorems are generic in the element type, so they apply unchanged. |
| Rust functions | One Lean function per Rust function, one heap update per Rust write, **in the Rust's order** | Transcription rule 2 of `CONVENTIONS.md`, now at pointer granularity: each Lean line can be checked against one Rust line. |
| The loops | `insert_fixup` and `erase_fixup` take explicit fuel, plus a theorem that fuel at least the tree's height plus one suffices (each loop spends one unit on its final, failing test) | Keeps the transcriptions executable (see §5, step 1b) and avoids a termination measure that would need the abstraction relation inside the definition. |

## 3. The abstraction relation

The relation says when a heap *is* a given zipper state.

```lean
-- Sketch, not compiled.
/-- In heap `h`, the subtree hanging at address `a`, under `parent` on side `side`, is `t`. -/
inductive Repr (h : Heap) (head : Addr) : Addr → Addr → Bool → RBNode Addr → Prop
  | nil  : Repr h head head parent side .nil        -- an empty subtree is the sentinel itself
  | node : a ≠ head → a ≠ 0 →
           (h a).parent = parent → (h a).side = side → (h a).red = (c == red) →
           Repr h head (h a).left  a false l →
           Repr h head (h a).right a true  r →
           Repr h head a parent side (.node c l a r)
```

- **The empty subtree constrains nothing.** In particular it says nothing about `head`'s scratch
  fields, so writes to them preserve `Repr` without any argument.
- **Back-pointers rule out sharing.** If one address were reachable twice, its `parent` and side
  fields would have to name both positions, so they would be the same position. To be proven as
  `Repr.nodup : Repr h head a p s t → t.toList.Nodup`. It is the lemma that makes frame reasoning
  sound.
- **The ancestors** get a matching relation, `ReprPath h head a path`, defined by recursion on
  the `Path`. For `.left c pp y b`, it says `a`'s parent is `y` with `a` as its left child and
  `b` as its right subtree. It ends at `.root`, where `a`'s parent is `head` and
  `head.children[Left] = a`.
- **A located node** is `Located h head a t path := Repr … a … t ∧ ReprPath h head a path`: the
  heap counterpart of the zipper pair `(t, path)`.
- **A whole tree** is `Tree h head t := Repr h head (h head).left head false t ∧ (h head).right =
  head ∧ (h head).red = false`.
- **Chains** add a map from each attached address to the list of its group's members, read along
  `neighbours`. That is the heap counterpart of "a tree node carries its chain", in a separate
  relation `Groups h t gs` so that the tree proofs don't need it.
- **The frame lemma.** Writes to addresses outside `t.toList`, `head`'s scratch fields included,
  preserve `Repr … t`. Most of the pointer proofs reduce to it.

**Half-done rotations need no relation.** A rotation is straight-line code: `rotate` performs
nine writes and returns. It is proven as one block, `Repr` before and `Repr` after, so the states
between its writes never need describing. The loops are the same: their invariants hold at the
loop head only. This settles the risk I first saw in this step.

**As built (step 2).** The relation is the sketch above, with these changes:
- **The names are `Rep` and `RepPath`.** `Repr` is Lean's printing class, and `deriving Repr`
  inside `Oris.RB.Heap` would no longer mean it.
- **`RepPath` is indexed by the slot, `(p, s)`, and by the slot's occupant**, not by the address
  below. `RepPath h head a p s path` says that `p`'s side-`s` link holds `a` and lies at `path`;
  `Located h head a p s t path := Rep h head a p s t ∧ RepPath h head a p s path`. The occupant is
  an index, never read from `a`'s own record, so the relation is the same for an empty hole,
  where `a` is the sentinel and its `parent` is scratch. And a write that changes the occupant
  (`rotate` putting `b` where `a` was) changes only that index: `RepPath.retarget` proves the
  path otherwise unchanged, once, for every operation that replaces a subtree in place. It asks
  only that the path's other records be kept, so writes off the path (the node `attach_to`
  attaches, the chain member `switch_with` promotes) need no separate frame step.
- **`RepPath` is an inductive predicate**, not a definition by recursion on the `Path`, so that
  proofs can do induction and case analysis on it; its root case reads nothing of `a`'s record
  (the root's `parent` and side are `Rep`'s part).
- **Sides and colours keep their types**: the side is a `Side`, not a `Bool`, and a colour
  `c : RBColor` is linked to the colour bit by `colourBit c`, not `c == red`.

`Rep.nodup` is proven from `Rep` alone, with no separate distinctness hypothesis, by two arguments:
the heap determines the tree below an address (`Rep.unique`), so a node cannot occur below itself;
and climbing `parent` pointers from an address in both subtrees of a node would reach its two
children at the same height, whose side bits differ. The back-pointers are needed for the second:
without them, a node whose two links both point to `c` would represent a tree holding `c` twice.

The frame lemma takes the form "a heap that agrees on every address of `t` represents `t`"
(`Rep.frame`), with a variant for the subtree a rotation moves across, whose first node takes a
new `parent` and side (`Rep.reroot`).

**Left for step 4** (§4, theorem 6, steps 4a and 4b; found by the audit of 2026-11-15). `Tree`
does not require `head ≠ null`: in a heap whose sentinel is at `0`, the root reads as not
attached, and `erase_counted` would take the `Link` branch. And nothing constrains `prev` and
`next`, which `erase_counted`'s branch choice (`chained`) reads. The step-4b theorems will add
`head ≠ null` (to `Tree`, or as a hypothesis), and `Groups` must pin `prev = a` for an attached
node with no equal-key duplicates. Step 4a's theorem about its `Node` branch,
`eraseCounted_refines`, takes `!chained h node` as a hypothesis (needed:
`eraseCounted_refines_needs_notChained`), which step 4b derives from `Groups`; it reads no
`parent` word for the branch choice, so it needs no `head ≠ null`.

**Settled at step 4b.** `Tree` is unchanged. `head ≠ null` is a hypothesis of the one theorem
whose branch choice can read the sentinel through a `parent` word, the `Promote` branch's
(`eraseCounted_promote`; needed: `eraseCounted_promote_needs_headNotNull`): erasing the root,
`is_attached` reads the root's `parent` word, which holds the sentinel. The `Link` branch reads
a member's `parent` word, which `Groups` pins to null. `Groups` pins `prev` and `next` for every
attached node, through its ring: for a node alone in its group, the ring is `[a, a]`, so
`prev = next = a`, and `Groups.not_chained` gives the `Node` branch's `!chained h node`.

## 4. The theorems, in order

Each theorem uses the ones before it. The steps of §5 that prove them are given in brackets.

1. ✅ [step 2] **`rotate` performs the zipper rotation** (`rotateAt_refines_left`,
   `rotateAt_refines_right`). As built, the list of changed records is a separate theorem for each
   side, `rotateAt_refines_left_frame` and `_right_frame`, and field by field `rotateAt_links` (the
   moving subtree's first node, possibly the sentinel: only its `parent` word) and
   `rotateAt_parent_fields` (the slot's node: only the link that held `a`, plus its `parent` word
   when it is the sentinel and the moving subtree is empty). The heap's `child` and `rotate` are
   named `childAt` and `rotateAt`, apart from the zipper's (§7, decision 4).
   ```lean
   -- Sketch.
   theorem rotateAt_refines (hl : Located h head a t path)
       (ht : t = .node c l a (.node c' rl b rr)) :
       Located (rotateAt h a .left) head b (Oris.RB.rotate .left t) path
   ```
   The plan had the theorem also state which addresses changed (`a`, `b`, `rl`'s root, the
   parent, and `head` when `rl` is empty). As built, that list is `rotateAt_refines_left_frame`
   and `_right_frame`, with `head` arising as `(h b).left` when `rl` is empty.
2. ✅ [step 3a] **`attach_to`, `substitute_with` and `switch_with`.** Each performs the zipper step
   that `insert` (fill the empty hole with a red leaf) or `eraseAt` (splice, then put the successor
   in the erased node's place) performs. `switch_with` is the first theorem where the tree of
   addresses changes but its keys don't. As built: `attachTo_refines` (from an empty hole at `path`,
   a red leaf there; `this` must be a real address off the path), `substituteWith_refines_left` and
   `_right` (a node with no right, resp. left, child gives way to its other child; the child's
   `parent` word names the slot, also when it is the sentinel), and `switchWith_refines`
   (`node c l node r` becomes `node c l this r` for an address `this` outside the tree and its path;
   `node`'s children's `parent` words name `this`: for the sentinel, the value step 3c's hole
   invariant starts from). Each operation also has a per-address description, `_apply` (for `rotate`
   too: `rotateAt_apply`, which shortened the rotation proofs: at step 3a, Heap.lean elaborated in
   about 2.4 seconds instead of 24), and the list of the records it changes, `_frame`.
3. ✅ [step 3b] **`insert_fixup` performs `insFix`.** Its loop invariant is
   `Located h head cur t path`, `p` being `cur`'s parent or `head`, plus the colours `insFix`
   assumes. As built (`insertFixupLoop_refines`, `insertFixup_refines`): the invariant is `Located`
   alone, with `cur` a real node, and the colours are read through it (`Rep.red_eq`), so the theorem
   holds for every located input, valid red-black tree or not, with one more hypothesis: the tree's
   root is black (`rootColour path ≠ some .red`). Without it, a red parent at the root sends the
   Rust, in a release build, into its black-uncle branch at the sentinel, where `insFix` stops
   (`Fixup.lean`'s red-root departure). The first fuel theorem, `insertFixup_refines_depth`, asks
   for fuel at least the starting tree's `RBNode.depth` (its height in edges plus one, as §2
   planned); the proof needs only the hole's depth plus one. The proof's
   tools: `Located.up_left`/`_right` and
   `down_left`/`_right` (moving along the path), `Located.paint` (`set_colour`), `rotateAt_red` and
   `Tree.makeBlack_root` (the final `make_black` is the zipper's `setBlack`); since the audit of
   2026-11-21, also one lemma per branch of the loop (`insertFixupLoop_red_uncle`,
   `_black_uncle_outer`, `_black_uncle_inner`, for either side), `Rep.ne_root` and
   `rotateAt_sentinel`, which step 3c reuses.
4. ✅ [step 3c] **`erase_fixup` performs `delFix`.** The loop invariant adds a **hole invariant**:
   when `cur` is `head`, `head`'s scratch parent and side are the hole's. The loop reads `cur`'s
   `parent` word only at the top of an iteration, before any write, and every iteration after the
   first starts from a real node (case 2 climbs to `p`, a path node; case 4 ends the loop). So the
   scratch is read once, at the top of the first iteration, and the writes that can reach it
   later (case 1's or case 4's rotation, when the child it moves across is the sentinel) do not
   matter. The loop test `cur != root` also needs the root's address, a path address whenever
   the path is not empty.

   **Unlike theorem 3, this one cannot hold for every located input** (found by the audit of
   2026-11-21, readiness R1). On an unbalanced tree where a black `cur` has an empty sibling, the
   heap model, like the Rust in a release build, takes the sentinel as the sibling `w` and its
   second case paints it red, which `Tree` forbids; `delFix` takes its documented departure there
   (`stage2L`/`stage2R` return `none` on a `nil` sibling). **Decided** (2026-11-21): `Fixup.lean`
   defines a predicate `DelFixClean path x`, by the same recursion as `delFix`, true when `delFix`
   never reaches its
   nil-sibling departure, and proves it from the invariant of `delFix_balanced_aux` (reusing
   `hpha_sibling_not_sentinel_*` and `hpha_sibling_after_case1_not_sentinel_*`). The heap theorem
   takes `DelFixClean path x` as a hypothesis, which keeps black heights out of the heap layer, and
   step 4c's transfer theorems supply it from `Path.Balanced` (`eraseAtClean_of_balanced`).

   **As built** (`Oris/RB/Heap/EraseFixup.lean`, 2026-11-22): `eraseFixupLoop_refines` and
   `eraseFixupHpha_refines`, for HPHA's reading (the root re-read: the zipper's "path empty"
   test, through `Located.eq_root_iff`); step 3d transfers them to the Rust's reading. The hole
   invariant is asked only when `cur` is the sentinel (`Rep` gives it for a real node). The proof
   has three layers: one step lemma per branch of an iteration (`eraseFixupLoop_exit`, `_case2`,
   `_finish`, `_case1_case2`, `_case1_finish`, each for either side), stated with two proof
   devices, `case1Heap` and `finishHeap`, the writes of the first case and of the third and
   fourth, so the finish is proven once whether or not the first case ran; the case lemmas
   (`case1_left`, ..., `finish_right`), what those writes do to a located subtree; and the loop
   theorem, by induction on fuel over `delFix`'s arms, which `Fixup.lean` now states as equations
   (`delFix_root`, `delFix_left_red_some`, ...). The fuel bound is the hole's depth plus one: after
   the first and second cases the path keeps its depth, but the next test exits at once (`p` is
   red). The second fuel theorem, `eraseFixupHpha_refines_depth`, asks for the starting tree's
   depth plus one, the hole possibly empty.
5. ✅ [step 3d] **The cached root (§6).** `erase_fixup` with the root read once produces the same
   heap and the same rotation count as with HPHA's re-reads, **given a black root**: on a red
   root the two readings differ (§6). **Decided** (2026-12-06; §7, decision 6): proven as the
   equality §6 sketches, not as step 3c's refinement proven again for the Rust's reading. That
   refinement, and its fuel theorem, then follow from step 3c's as corollaries.

   **As built** (`Oris/RB/Heap/CachedRoot.lean`, 2026-12-06): `eraseFixup_cached_eq`, with
   `eraseFixupHpha_refines`'s hypotheses but the fuel, plus the black root
   (`rootColour path ≠ some .red`), and the corollaries `eraseFixup_refines` and
   `eraseFixup_refines_depth`. The loop form, `eraseFixupLoop_cached_eq`, is proven by induction on
   fuel over the same arms as step 3c's loop theorem, with one more invariant: the root read on
   entry, `root₀`, is the root (`root₀ = (h head).left`). The second case keeps it (it rotates
   nowhere); after the first case and then the second, both loops stop at the next test, on
   `red(cur)`, before reading `root₀`; the finish is `finish_exit_eq` and `case1_finish_exit_eq`,
   through `finish_makeBlack_eq` (§6). Their tools: `finishHeap_red` (the third and fourth cases
   leave `p` black), `Located.root_eq` and `Located.root_red` (the root's address and colour, read
   from a located subtree and its path, through `Fixup.lean`'s `rootValue` and `fill_node_root`),
   `makeBlack_eq_self`, and `eraseFixupLoop_zero`; step 3c's `finish_left` and `_right` now come
   from `finish_left_located` and `_right_located`, which also name the located subtree that the
   finish leaves.
6. ✅ [steps 4a, 4b] **`insert_counted` and `erase_counted`, whole.** The descent loops perform
   their zipper descents: `zoom` for `insert_counted`'s, `leftmost` for `erase_counted`'s descent
   to the in-order successor. The `Node` branches then perform `Oris.RB.insert` and `eraseAt` at
   the erased node's location (`erase_counted` is handed the node, where `Oris.RB.erase` first
   finds it by key, with `zoom`). The `Chain` branch leaves the tree unchanged, and the `Link` and
   `Promote` branches leave the tree of keys unchanged; all three update `Groups` as described in
   §1. In two parts (§7, decision 7):
   - **Step 4a, the descents and the `Node` branches**, without the chains. `insertDescent`
     performs `zoom` (it stops at an element with an equal key, or at the empty hole where the
     key belongs) and `successorDescent` performs `leftmost`, each with a fuel theorem;
     `insert_counted`'s `Node` branch performs `Oris.RB.insert` (steps 3a and 3b) and
     `erase_counted`'s performs `eraseAt` (steps 3a, 3c and 3d), given `!chained h node`.

     **As built** (`Oris/RB/Heap/Counted.lean`, 2026-12-07): `insertDescent_refines` (from any
     located subtree, fuel its depth plus one; the result is `zoom`'s node, or its hole's slot)
     and `successorDescent_refines` (from a located node, fuel its left subtree's depth plus
     one; the result is `leftmost`'s node, located at `leftmost`'s path). `insertCounted_refines`
     covers `insert_counted` whole, in a tree with a black root, fuel the tree's depth plus one:
     the `Chain` branch too, whose tree is unchanged because `link_into_chain` writes only chain
     links, besides the new node's own record, which is not in the tree (`linkIntoChain_links`,
     `Tree.frame_links`). `eraseCounted_refines` covers the `Node`
     branch at a located node, fuel the tree's depth, given `!chained h node`, a black root and
     `EraseAtClean` (`Fixup.lean`: `DelFixClean` at the hole `eraseAt` hands `delFix`, by
     `eraseAt`'s cases). It takes no hole-invariant hypothesis: its proof establishes the
     invariant from `substitute_with`'s and `switch_with`'s writes. It is proven per way of
     finding the spliced node (`eraseCounted_splice_left`, `_splice_right`,
     `eraseCounted_successor`). In the two-child case, the descent records the successor's path
     below the erased node and `eraseAt` below the successor: `leftmost`'s path is the same
     steps grafted onto either (`graft`, `leftmost_snd_graft`), and `Located.up_graft` and
     `down_graft` climb and descend them around `switch_with`. Each hypothesis about the
     starting state is needed (`insertCounted_refines_needs_blackRoot`,
     `eraseCounted_refines_needs_blackRoot`, `_needs_notChained`, `_needs_eraseAtClean`).
   - **Step 4b, the chains.** The relation `Groups h t gs` (§3), with `head ≠ null` and `prev = a`
     for an attached node with no equal-key duplicates (§3, "Left for step 4"). The `Chain`
     branch (`link_into_chain`, its tree step 4a's) updates `Groups`; the `Link`
     (`unlink_from_chain`) and `Promote` (`switch_with`, then `unlink_from_chain`) branches leave
     the tree of keys unchanged and update `Groups`; every branch preserves `Groups`; and `Groups`
     gives the `Node` branch's `!chained h node`.

     **As built** (`Oris/RB/Heap/Chains.lean` and `Footprint.lean`, 2026-12-07): the relation is
     `Groups h head t g`, with `g a` the other members of attached node `a`'s group, in `next`
     order. Each attached node heads a ring, `Linked h (a :: g a ++ [a])` (`next` along it, `prev`
     back); the members are detached (a null `parent`), real addresses (neither the sentinel nor
     null), listed once, outside the tree, and in one group only. `Stored t g x` says that the
     multi-tree stores `x`: attached, or a member. One theorem per branch, each giving the new
     tree, the new groups and the new stored set:
     - `eraseCounted_link`: a member is unlinked, whatever the fuel; the tree is unchanged.
     - `eraseCounted_promote`: an attached node whose group has members hands its position to
       the first (`switch_with`) and is unlinked; the tree is the same but for that member in its
       place, and the member heads the rest of the group. It takes `head ≠ null` (§3, "Settled
       at step 4b").
     - `eraseCounted_node`: an attached node alone in its group, so not chained; what
       `eraseCounted_refines` says, and the other groups are kept.
     - `insertCounted_groups`: a node the multi-tree does not store; in the `Chain` branch the
       tree is unchanged and the node joins, last, the group of an attached node whose key
       compares equal to its own; in the `Node` branch the tree holds the node and the old
       tree's addresses, and the node is attached alone in its group. Its stored set gains the
       node.

     In every branch, the stored set loses exactly the erased node or gains exactly the inserted
     one. The tree of keys: the `Link` branch leaves the tree itself unchanged; the `Promote`
     branch puts a member in its attached node's place, with a key that compares equal, so the
     tree of keys is unchanged up to `cmp`. That the members compare equal to their attached
     node is a relation of its own, `Keyed cmp key t g`, kept apart from `Groups` so that the
     chains' proofs need nothing of the order: `insertCounted_groups` records the comparison when
     a node joins a group (`cmp (key node) (key a) = .eq`), each branch keeps the relation
     (`Keyed.insert`, `Keyed.link`, `Keyed.subtree`, and `Keyed.promote`, for a transitive `cmp`,
     `Std.TransCmp`), and `Keyed.promote` gives the promoted member's key comparing equal to the
     erased node's.

     Preserving the groups through the `Node` branches needed the fix-ups' footprints, which
     steps 3b to 4a did not state: `Footprint head L h H` says that no `prev` or `next` changes and
     no record outside the sentinel and `L` (`Heap/Footprint.lean`; since the memory layer's step
     4a, also that each link changed becomes the sentinel's address or one of `L`), and
     `LinksClosed head L h`, that the child links of `L` and the sentinel, and the parents of `L`,
     stay among them, which
     makes every write of a rotation at an address of `L` land in `L`. The fix-up and counted
     theorems gained a `_frame` core that adds the footprint, the original statements following
     from it unchanged (`insertFixupLoop_refines_frame`, `insertFixup_refines_frame`,
     `eraseFixupLoop_refines_frame`, `eraseFixupHpha_refines_frame`, `eraseFixup_refines_frame`,
     `eraseCounted_refines_frame`, `insertCounted_refines_frame`), and `Groups.of_footprint`
     carries the groups across. Each hypothesis about the starting state is needed
     (`eraseCounted_promote_needs_headNotNull`, `eraseCounted_node_needs_alone`,
     `_needs_eraseAtClean`, `_needs_blackRoot`, `insertCounted_groups_needs_blackRoot`).
7. ✅ [step 4c] **The transfer theorems.** `insert_spec` and `eraseAt_spec` restated for the heap
   operations (`eraseAt_spec`, not `erase_spec`: the pointer code has no lookup by key), so that
   "valid, ordered, the right elements, at most two or three rotations" becomes a statement about
   `rbtree.rs`'s pointer code itself. They derive step 4a's hypotheses (the black root, and
   `EraseAtClean` through `delFixClean_of_balanced`) from a valid tree.

   **As built** (`Oris/RB/Heap/Spec.lean`, 2026-12-07): `insertCounted_spec` (on a heap representing
   an ordered, valid tree with a black root: in the `Chain` branch the tree is unchanged, with no
   rotation, and holds an element whose key compares equal to the node's; in the `Node` branch it
   holds the library's `RBNode.insert`'s elements, in order, ordered and valid, after at most two
   rotations) and `eraseCounted_spec` (the `Node` branch at a located node that is not chained: the
   tree holds the old one's elements but the node, in order, ordered and valid, after at most three
   rotations). `erase_counted` is handed the node, so the zipper specification it rests on is stated
   at a node's location: `eraseAt_spec_fill`, from which `eraseAt_spec` now follows (it needs the
   tree ordered and valid: `eraseAt_spec_fill_needs_ordered`, `_needs_balanced`); its proof uses
   `balanced_of_fill`, the converse of the library's `Path.Balanced.fill`. The derived hypotheses
   are `red?_of_balanced` (the black root) and `eraseAtClean_of_balanced` (`EraseAtClean`), in
   `Fixup.lean`, which discharge step 4b's theorems' hypotheses too. The fresh-eyes review of the
   step found that nothing carried order and validity across a `Promote`, so the next call could not
   use the transfer theorems: `eraseCounted_promote_spec` closes it (given groups that keep the
   keys, the member's tree is ordered and valid with the same black height, with no rotation). With
   `eraseCounted_link` (the tree unchanged), every branch keeps the tree ordered and valid, under
   each theorem's hypotheses. The second review found that the erase theorems take a located node
   while the operations return a tree: `Tree.located_of_mem` locates any attached node (through
   `exists_fill_of_mem` and `Located.down_graft`). Each hypothesis about the starting state is
   needed (`insertCounted_spec_needs_ordered`, `_needs_balanced`; `eraseCounted_spec_needs_ordered`,
   `_needs_balanced`, `_needs_notChained`; `eraseCounted_promote_spec_needs_keyed`,
   `_needs_headNotNull`, `_needs_ordered`, `_needs_balanced`). The cross-check's comparison of the
   two root readings is retired (§7, decision 8). Of the frame lemmas used by no proof after step 3c
   (`Lean/docs/audits/2026-11-21-fresh-eyes/`), `switchWith_frame` is now used
   (`eraseCounted_promote`, `Footprint.switchWith`); the other three stay, as the record-level
   statements theorem 1's "As built" cites.

## 5. Plan and checkpoints

| Step | Content | Checkpoint |
|---|---|---|
| 0 | This note, agreed | Decisions in §2 accepted or changed |
| 1 ✅ | `Heap.lean`: `NodeRec`, the primitives, executable transcriptions of `rotate`, `attach_to`, `substitute_with`, `switch_with`, both fix-ups (in two variants: cached root and re-read root), and both counted operations | Each definition's doc names its Rust function, and its writes follow the Rust's order |
| 1b ✅ | Extend `lake exe xcheck` to replay the trace through the heap model too, comparing with the Rust's shapes and with the zipper model, and running both root variants (the root-variant comparison retired at step 4c). Time the replay | 20,000 operations, 0 mismatches, before any proof is attempted. This also tests the cached-root expectation at heap level, for free |
| 2 ✅ | `Repr`, `ReprPath`, `Repr.nodup`, the frame lemma, `rotateAt_refines` (as built: `Rep`, `RepPath`, `Rep.nodup`, `Rep.frame`, `RepPath.retarget`, `rotateAt_refines_left` and `_right`; §3, §4) | The first refinement theorem; if the encoding is clumsy, it shows here, cheaply |
| 3a ✅ | §4, theorem 2: `attach_to`, `substitute_with`, `switch_with` (2026-11-21) | Each performs its zipper step |
| 3b ✅ | §4, theorem 3: `insert_fixup` (2026-11-21) | `insert_fixup` performs `insFix`; the first fuel theorem |
| 3c ✅ | §4, theorem 4: `erase_fixup`, the hole invariant, `DelFixClean` (2026-11-22) | `erase_fixup` performs `delFix`; the second fuel theorem |
| 3d ✅ | §4, theorem 5: the cached root (§6) (2026-12-06) | The two root readings agree on a black root |
| 4a ✅ | §4, theorem 6: the descents and the `Node` branches (2026-12-07) | The descents perform `zoom` and `leftmost`, with their fuel theorems; the `Node` branches perform `Oris.RB.insert` and `eraseAt` |
| 4b ✅ | §4, theorem 6: the chains, `Groups` (2026-12-07) | The `Link` and `Promote` branches leave the tree of keys unchanged (`Promote`: up to `cmp`, given `Keyed`); the `Chain`, `Link` and `Promote` branches update `Groups`; every branch preserves it |
| 4c ✅ | §4, theorem 7: the transfer theorems (2026-12-07) | `insert_spec` and `eraseAt_spec` hold for the pointer code; the cross-check's comparison of the two root readings is retired (§7, decision 8); the frame lemmas still used by no proof are reconsidered (`Lean/docs/audits/2026-11-21-fresh-eyes/`) |

At every step, the build, the audit, the kernel replay and the cross-check stay green
(`../CLAUDE.md`).

**Running the heap model fast (step 1b).** A heap updated pointwise, executed as is, wraps the
previous heap in one more closure per write, so each read walks back through every earlier
write. Over 20,000 operations, roughly 400,000 writes, that is quadratic. The replay tool
therefore copies the heap into a table after each operation (`fun a => table.getD a default`),
which is extensionally equal to the heap it copies. Reads then cost one lookup, and the proven
definitions do not change: only the tool does the copying. With about 1,000 addresses, that is
about 20 million steps per run. (The Miri run, which interprets the Rust about a thousand times
slower, is limited to the first 1,000 steps; 20,000 is the native length. Natively the Rust
producer takes milliseconds, and the `xcheck` job then took about 50 seconds, mostly building;
with the heap replay, it took between 2 and 3 minutes on GitHub, §7.)

## 6. The cached root, sketched

This is the hardest case: an erase whose hole is empty (`cur = head`), where case 1 rotates at
the root and case 4 follows.

| Step | Rust (root read once: `root₀ = p`) | HPHA (root re-read) |
|---|---|---|
| Entry | `p` = `head`'s scratch parent, `s` = its scratch side, `w = p.child(o)`, red | the same |
| Case 1 | `make_black(w); make_red(p); w := w.child(s); rotate(p, s)`. `head.left` becomes the old `w`, so the root has changed. `head`'s scratch is not touched, because `w.child(s)` is not the sentinel | the same |
| Case 4 | `set_colour(w, colour(p)); make_black(p); make_black(w.child(o)); rotate(p, s)`. `p` is no longer the root, so the root stays the old `w` | the same |
| End of loop | `cur = root₀`, the old `p`. Loop test: `cur == root₀`, so stop | `cur = head.left`, the old `w`. Loop test: `cur` is the root, so stop |
| Final write | `make_black(old p)`. Already black: case 4 just made it so | `make_black(old w)`. Already black: case 1 made it so |

Both final writes leave the heap as it was, so the two heaps are equal.

The general argument follows the same pattern. The root changes only through a rotation at
`p == root`, which means case 1 or case 4 at the root:
- After case 1 at the root, case 2 stops the loop on `red(p)` before `root₀` is compared.
- After case 4, the loop ends at once, and both final `make_black`s land on a node that is
  already black, **given a black root**: the new root, the old `w`, takes `p`'s colour. When case 4
  rotates at a red root with no case 1 before it, the Rust's write lands on the old `p` (just made
  black: no change) and HPHA's on the new root, which is red, so the heaps differ (found by the
  audit of 2026-11-21, readiness D1; Lean/docs/audits/2026-11-21-fresh-eyes/scratch/redroot.lean).
  The Rust's tree root is always black, so the cross-check's identical heaps are unaffected.

The theorem to prove:

```lean
-- Sketch. Expected hypotheses: `eraseFixupHpha_refines`'s but the fuel (both readings run the
-- same iterations, so they run out together), plus the black root.
theorem eraseFixup_cached_eq (hl : Located h head cur P S x path)
    (hhole : cur = head → parent h cur = P ∧ parentSide h cur = S) (hc : DelFixClean path x)
    (hroot : rootColour path ≠ some .red) :
    eraseFixup fuel h head cur = eraseFixupHpha fuel h head cur
```

It is an equality of whole heaps and rotation counts, so the Rust inherits everything proven
about the HPHA reading. If the theorem turns out false, the counterexample is a fidelity bug in
both ports. It would then be fixed as a patch, with an entry in `docs/errata/README.md`
(`ROADMAP.md`, § Versioning policy).

**As built** (step 3d, 2026-12-06). The theorem holds with the expected hypotheses, so there is
no fidelity bug and no `docs/errata/README.md` entry; its proof follows the general argument above
(§4, theorem 5). In the finish, both final writes land on the same address when `p` was not the
root, and on two black nodes when it was (the old `p`, made black by the fourth case; the new
root, which took the root's colour, black, or was made black by the first case).

**Each hypothesis is needed**, as three kernel-checked theorems state:
`eraseFixup_cached_eq_needs_delFixClean`, `_needs_hole` and `_needs_blackRoot`, each a concrete heap
meeting every other hypothesis on which the two readings differ, with fuel the tree's depth plus
one. They are the smallest counterexamples a search found (`docs/evidence/2026-12-06-cached-root/`).
The search, run on the model, went through every tree of up to 6 nodes (every shape, every
colouring), every position of `cur` (every node and every empty hole) and, at a hole, every scratch
value (a parent among the null address, the sentinel and the tree's nodes, on either side), the
sentinel at address 1. With the scratch the hole invariant asks for, 68,509 inputs have a black
root, and the 33,625 of them that meet `DelFixClean` give equal results. Dropping one hypothesis,
the others holding, gives inputs on which the two readings return different results:
- **`DelFixClean`**: 816 of the other 34,884 inputs differ. A smallest one: the tree
  `((· 2R ·) 3B ((· 4B ·) 5B ·))`, the hole left of 4, whose sibling is empty; node 2 ends red in
  the Rust's reading, black in HPHA's, with three rotations in each. On a valid tree `DelFixClean`
  holds (`delFixClean_of_balanced`), so step 4c supplies it (`eraseAtClean_of_balanced`).
- **The hole invariant**: 3,525 of 133,837 wrong scratch values differ. A smallest one: the tree
  `(· 2B (· 3B (· 4R ·)))`, the hole left of 2, with the scratch naming the sentinel's right side;
  node 4 ends red in the Rust's reading, black in HPHA's, with two rotations in each.
  `erase_counted`'s writes establish it (step 3a's `switchWith_refines` and
  `substituteWith_refines_*`), and at the call `eraseCounted_refines` (step 4a) takes no
  hole-invariant hypothesis: its proof establishes the invariant from those writes.
- **The black root**: the red-root case above.

## 7. Decisions

1. **Null pointers: `0`** (decided 2026-11-14). It is what the Rust compares against. `Option
   Addr` would mostly guard places where null cannot occur: `Repr` (as built, `Rep`) already
   requires every tree node to be non-null (`a ≠ 0`). Null appears in earnest only in the chain
   code, where a few explicit checks cost less than wrapping every `parent` read.
2. **Step 1b stays a permanent CI check** (decided 2026-11-14). The heap replay is part of
   `lake exe xcheck`, so `lean-ci.yml` runs it on every pull request; on GitHub the `xcheck` job
   went from about 50 seconds to between 2 and 3 minutes. The replay then took about 95 seconds
   on the development machine, copying the whole heap into a table after each operation. Since
   the audit of 2026-11-15 it copies only the addresses an operation can reach (the live nodes,
   the sentinel and the operation's node), and the whole replay, with the richer trace (equal
   keys, drains to empty, every node's `parent` word and chain), takes about 15 seconds. The
   heap replay stays; its comparison of `erase_fixup`'s two root readings retired at step 4c
   (decision 8).
3. **The chains' proofs go in `Heap.lean`** (decided 2026-11-14). Since the split of 2026-11-21
   (decision 5), that means a part of `Oris/RB/Heap/`: step 4b's `Heap/Chains.lean`, with the
   fix-ups' footprints in `Heap/Footprint.lean`.
4. **The heap's `child` and `rotate` are `childAt` and `rotateAt`** (decided 2026-11-21).
   Named `child` and `rotate`, as first written, they shadowed the zipper's `Oris.RB.child` and
   `Oris.RB.rotate` inside `Oris.RB.Heap`, so a statement naming both levels had to qualify the
   zipper's, and a file opening both namespaces could not use either name unqualified. The
   theorems about them were renamed with them (`rotate_refines_left` became
   `rotateAt_refines_left`, and so on), following `CONVENTIONS.md`'s `<def>_<property>`.
5. **`Heap.lean` is split into `Oris/RB/Heap/`** (decided 2026-11-21, after the audit of that day,
   structure S5). At 2,235 lines, with step 3c to come, it became `Heap/Model.lean` (the
   definitions: the file the pointer-code rule of `CONVENTIONS.md` points to), `Heap/Rep.lean`
   (the relation), `Heap/Apply.lean` (each operation address by address), `Heap/Structural.lean`
   (rotate and step 3a) and `Heap/InsertFixup.lean` (step 3b), with `Oris/RB/Heap.lean` kept as
   the overview that imports them. Every declaration kept its name and namespace. The facts about
   zippers alone (`Side.other`, `nodup_node`, `pathDepth`, `rootColour`) moved to `Fixup.lean`,
   generalised from addresses to any element type. Steps 3c, 3d and 4 add parts of their own
   (`EraseFixup.lean`, `CachedRoot.lean`, `Counted.lean`, `Footprint.lean`, `Chains.lean`).
6. **Step 3d is an equality** (decided 2026-12-06). The cached-root theorem states that the two
   readings return the same heap and the same rotation count (§6), instead of proving step 3c's
   refinement again for the Rust's reading. An equality of whole heaps says more than two
   refinements that agree on the tree: it covers every field of every address, the sentinel's
   scratch included, so whatever is proven about HPHA's reading, now or later, holds for the
   Rust's on every input the equality covers. Step 3c's step lemmas are stated for either
   reading, so the proof can reuse them.
7. **Step 4 in three parts** (decided 2026-12-06): 4a, the descents and the `Node` branches; 4b,
   the chains; 4c, the transfer theorems (§4, theorems 6 and 7; §5), one pull request each. The
   split follows the theorems' dependencies: the `Node` branches need nothing of the chains but
   `!chained h node`, a hypothesis in 4a that 4b derives from `Groups`, and the transfer theorems
   need both.
8. **The cross-check's comparison of the two root readings retires at step 4c** (decided
   2026-12-06). On every erase, `xcheck` ran `eraseCountedHpha` beside `eraseCounted` and required
   the same heap and rotation count (step 1b). Step 3d proves that equality, but under hypotheses (a
   located subtree, the hole invariant, `DelFixClean`, a black root) that nothing proves at
   `erase_counted`'s call to `erase_fixup` until step 4c derives them from a valid tree; until then,
   the comparison was what checked that call. (Since step 4a, `eraseCounted_refines` takes neither
   the located subtree nor the hole invariant as a hypothesis, its proof establishing both at the
   call; `DelFixClean`, as `EraseAtClean`, and the black root remain its hypotheses, which step 4c's
   `eraseCounted_spec` derives from validity.) Step 4c removes it: `eraseCountedHpha`, which only
   `xcheck` used, and `eraseCountedWith`'s `reread` parameter go, so that `eraseCounted` calls
   `eraseFixup` as the Rust calls `erase_fixup`; `eraseFixupHpha`, which steps 3c and 3d are about,
   stays; and `Lean/CLAUDE.md`'s expected output, the README's account of the cross-check and
   `Tools/XCheck.lean`'s doc change with it. The run still checks the two readings against each
   other in one way: the zipper model, which re-reads the root as HPHA does, is compared with the
   Rust, which reads it once, on every operation (the tree of keys and the rotation count). **Done
   at step 4c** (2026-12-07): `eraseCounted_spec` derives `EraseAtClean` and the black root from
   validity (`eraseAtClean_of_balanced`, `red?_of_balanced`), and the comparison, `eraseCountedHpha`
   and `eraseCountedWith` are gone.

## 8. What stays outside the heap layer

- **Undefined behaviour, provenance and aliasing.** The model's heap is a total function, with
  no Tree Borrows and no `UnsafeCell`. Miri remains the gate. It runs the first 1,000 steps of
  the cross-check's sequence, so the pointer code of every fix-up case, and of the chain
  operations, runs under it.
- **The lazy sentinel's self-linking** (`head_ptr` on first touch) and its no-move contract. The
  model starts from a self-linked `head`.
- **The descent's calls to `T::cmp`** are modelled as `cmp (key a) (key b)`. That `TestNode`'s
  and `FreeNode`'s `cmp` implement a total order is assumed, as `Fixup.lean` assumes it today.
