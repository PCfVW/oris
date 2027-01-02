# E14: HPHA's tree assertions, back in both ports

**Status:** implemented 2027-01-02, in [Unreleased] (PR #59).

Register entry: [E14](README.md#e14--the-predecessor-of-the-trees-smallest-element).

## In one paragraph

`pred_or_succ` gives the element before or after another one in the free-block tree. Asked for the one
before the smallest, it does not answer: it loops forever, or returns a node that is not a
predecessor. HPHA forbids the question with an assertion. Both ports lost that assertion, and document
instead that the answer may be the tree's sentinel. Nothing in Oris asks the question, so no program
is affected. The assertion is one of 18 that HPHA's tree code has on the paths the ports took over:
the ports kept 4. This change restores the other 14, in debug builds.

## The defect

`pred_or_succ(this, Left)` climbs from a node without a left child for as long as it is a left child
itself, then returns the parent it stopped at. From the smallest element, every node on the way is a
left child, the root included: the root is the left child of the sentinel. The climb reaches the
sentinel, and there it reads the sentinel's own side and parent. Those two are scratch: rotations and
removals write to them (`Lean/docs/heap-layer.md` §1). So what follows depends on what the last
operations left there.

MEASURED 2027-01-02 on `orisnik` at `3860f3c`, debug build, asking for the predecessor of the smallest element:

| The tree | The answer |
|---|---|
| 10 inserted | none after 10 s |
| 10, 20, 30 inserted in order | a node, where the documentation promises the sentinel |
| 20, 10, 30, 40 inserted, then 30 removed | none after 10 s |

HPHA's loop has `assert(!xessor->nil())`, which fails as the climb reaches the sentinel. To the right
the question is sound: the climb stops at the root, which is not a right child, and returns the
sentinel. That is the only side Oris uses (`succ`).

## The assertions

| Function | HPHA's assertion | Kept until now | Proved on the Lean model |
|---|---|---|---|
| `insert_fixup` | `pp != &mHead` | no | yes |
| `erase_fixup` | `w != &mHead`, three times | no | yes |
| | `w->child(LEFT)->black() && w->child(RIGHT)->black()`, `w` red | no | yes |
| | `w->child(o)->red()` | no | yes |
| `rotate` | `mParent->mChildren[parent_side()] == this` | no | no |
| `pred_or_succ` | `!cur->nil()` | no | no |
| | `!xessor->nil()` (this entry) | no | no: false here |
| `switch_with` | `this != node`, `node->head()` | both | no |
| `do_erase` | `node`'s two children are null, `node` chained and not attached | no | no |
| | `repl != nil_multi_rbnode()`, `!repl->parent()` | both | no |
| | `repl`'s two children are null, `repl` the next in the chain | no | no |
| | `repl->child((side)(1-s)) == endNode` | no | no |

The theorems are `Lean/Oris/RB/Fixup.lean`'s `hpha_*`.

## Design

- **The 14 assertions**, where HPHA has them: `debug_assert!` in Rust, `std.debug.assert` in Zig. A
  release build does not change, nor does any state transition: no event, no record, no oracle patch.
  In Zig an assertion's argument is evaluated in `ReleaseFast` too ([E13](README.md)), so the machine
  code is compared before and after. MEASURED 2027-01-02: written plainly, the 14 change it, because
  `ReleaseFast` lets the optimizer assume an assertion's condition. Inside `if (std.debug.runtime_safety)`,
  the assembly of `capi.zig` is the same byte for byte, so that is how they are written.
- **Not chosen**: answering with the sentinel. It would depart from HPHA, and add a test to the climb that
  `succ` runs in the allocator's searches.
- **Contracts**, which were wrong or short: `pred_or_succ` (not to the left of the smallest element);
  `is_attached`, whose comment says the opposite of what it returns; `switch_with` (`this` is live);
  `link_after` (`this` gives access to the successor's header, and lies a multiple of 4 after
  `link`'s payload).
- **Lean**: a definition of `min_or_max`, which has none, and a theorem on it; this defect as a theorem; what
  `link_after` leaves in the new header's whole `size_and_flags` word.

## Commits

1. This plan, and the register's entry.
2. The assertions and the contracts in both ports, with their tests.
3. The Lean definition and theorems.
4. The register, the changelog.
5. A consistency pass, by a reviewer who has not seen the work.
6. The PR number.

## Risks, checked before anything builds on them

- An assertion that is false on some path: every test and the 20 traces run on debug builds as soon as the assertions are in.
- A release build of the Zig port that changes: compared before and after.

## Verification

- Predecessor of the smallest element: a panic in a debug build (Rust; a Zig test cannot catch one).
- In both ports, a walk from the largest element back to the smallest is the walk forward, reversed, with equal keys and
  after removals. No test used the left side before.
- Every gate of the three `CLAUDE.md` files, full Miri included, and the 20 traces on both ports.

## As implemented

- No assertion fired: in the tests of both ports, nor on the 20 traces in debug builds.
- **Zig, `runtime_safety`.** Every one of the 14 is inside `if (std.debug.runtime_safety)`, for the reason measured
  above. The 4 kept until now are plain `assert`s, as before.
- **Zig, the chained nodes.** Their children cannot be null (the field's type excludes it); `linkIntoChain`
  makes them point to the node itself, and the assertions check that.
- **`ReleaseSafe`.** Zig's `runtime_safety` is on there, so the 14 run in that mode too. "A release build does
  not change", above, holds of Rust's release builds and of Zig's `ReleaseFast`.
- **What the 18 leave out.** The tagged pointer of a node (`ptr_bits`) has 9 assertions of its own, on the
  alignment of a pointer, the range of its tag bits and, at a dereference, that it is not null. `orisnik`'s
  `tag.rs` checks the first two; `orisnitsa`'s `tag.zig` checks none, and relies in part on Zig's own checks.
  HPHA's `check` and `check_height` have 5, which the ports have in their tests only.
- **The walk back.** A new test in each port walks from the largest element to the smallest on 14 trees, each
  with one element fewer, with equal keys. It checks that each element comes once, in decreasing order. The plan said "the walk
  forward, reversed": within a group of equal keys, that is not so, since both directions follow the ring.
- **The contract of `pred_or_succ`** names one node, the last of the walk to the left. With equal keys, that is not
  the group's representative but a member of its ring.
- **Lean.** `minOrMax_spec`, `pred_of_smallest_diverges` and `linkAfter_word`.

## Not in this change

- HPHA's assertions outside the tree, and those of the tagged pointer: an audit of their own.
- A theorem on `pred_or_succ` to the left from the other elements: nothing calls it.
