# Changelog

All notable changes to Oris are documented here. The format is based on
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and the project adheres to
[Semantic Versioning](https://semver.org/spec/v2.0.0.html).

Both ports ship in lockstep: one version number covers `orisnik` (crates.io) and
`orisnitsa` (GitHub Release), carrying the same feature set and the same internal
state transitions (see [`ROADMAP.md`](ROADMAP.md)).

## [Unreleased]

### Added

- **Lean: `purge` returns every idle arena, and the memory layer is complete** (step 7 of
  `Lean/docs/memory-layer.md`; `Lean/Oris/Mem/Purge.lean`, `Lean/Oris/Mem/Run.lean`), theorem 9.
  `purge_spec`: `purge` unmaps arenas that are one free block, each once, and no other, and keeps the
  invariant and every allocation with its data. In every run it skips no idle arena: an arena's first
  block moves once at most, by 32 bytes, for any alignment (`alignedShift_front`), which the margin of
  `min_purgeable` covers. `run_good` now covers every operation of `tree.rs`. `Good.purge`: after
  `purge`, each region still mapped holds a live allocation. `Good.purge_all`: once everything is
  freed, it leaves nothing mapped. What is proven holds whatever unmapped memory contains, inside
  `purge` (`purgeWith_spec`) and between two operations (`Op.outside`).
- **Lean: `realloc`, `realloc_aligned` and `resize` keep the data** (step 6b of
  `Lean/docs/memory-layer.md`; `Lean/Oris/Mem/Realloc.lean`, `Lean/Oris/Mem/Run.lean`,
  `Lean/Oris/Mem/Router.lean`), theorems 7 and 8 for these operations, on the large-allocation
  path. `realloc_spec`, `reallocAligned_spec`: the payload returned holds the old data, as far as
  the old block and the request go, whether the block grew where it was, moved down into the
  previous one, or moved to a new one; `None` leaves the old allocation as it was. `resize_spec`:
  `resize` never moves the payload. `run_good` covers these operations too.
  `reallocAligned_only`: `Orisnik::realloc_aligned` calls `Tree::realloc_aligned` only with a
  pointer that the alignment divides. `Orisnik.reallocAligned_spec`: for any live pointer of the
  tree, what it gets from the tree is aligned and holds the old bytes. The model of the router now
  makes the copy between two tree blocks.
- **Lean: every run of `alloc`, `alloc_aligned` and `free`** (step 6a of
  `Lean/docs/memory-layer.md`; `Lean/Oris/Mem/Edit.lean`, `Lean/Oris/Mem/Ops.lean`,
  `Lean/Oris/Mem/Run.lean`), theorems 7 and 8 for these operations and the program's own writes, on
  the large-allocation path. `alloc_spec`, `allocAligned_spec`, `free_spec`: what each returns,
  that it keeps the invariant, and that every other live allocation keeps its data. `run_good`:
  from an empty `Tree`, any sequence of them that meets the callers' contracts keeps the invariant,
  and every word written in a live allocation is still there. `Good.apart`: live allocations never
  overlap. `Good.no_leak`: once everything is freed, each arena is one free block. The `_needs_`
  theorems show conditions needed, among them, as runs from an empty `Tree`, `run_good_needs_live`
  (freeing twice) and `run_good_needs_inside` (writing through a freed pointer).
- **Lean: the best-fit searches** (step 5 of `Lean/docs/memory-layer.md`;
  `Lean/Oris/RB/Heap/Search.lean`, `Lean/Oris/Mem/Search.lean`), theorem 6. At the heap layer,
  `lowerBound_spec`, `upperBound_spec`, `succ_spec` and `next_spec` say what `rbtree.rs`'s searches
  return on any multi-tree, duplicates included. `extract_spec` and `extractAligned_spec`: from the
  invariant, `extract` and `extract_aligned` return the cached block if it fits, otherwise a block
  of the smallest fitting size in the tree, and `None` only when no block of the cache or the tree
  fits; both keep the invariant. `lowerBound_spec_needs_ordered`, `_needs_keyed`,
  `upperBound_spec_needs_ordered`, `_needs_keyed`, `succ_spec_needs_headNotNull`,
  `extract_spec_needs_inv`, `extractAligned_spec_needs_inv`, `_needs_guard` and `_needs_nonzero`
  show conditions needed.
- **Lean: the three stores of free blocks** (step 4b of `Lean/docs/memory-layer.md`;
  `Lean/Oris/Mem/Stores.lean`, `Lean/Oris/Mem/Coalesce.lean`). `Inv` states the whole invariant of
  the large-allocation path: the arenas, the byte counter, the tree and the list on one memory,
  every free block in exactly one store or in the running operation's hands, and no two free
  neighbours outside those. `inv_empty`: a new `Tree` satisfies it. `attach_spec` and
  `detach_spec`: `attach` and `detach` keep it. `coalesceBlock_spec`: `coalesce_block` keeps it and
  returns the maximal free run around its argument. None of the three changes a used block's size
  or payload. `attach_spec_needs_hand`, `detach_spec_needs_stored`,
  `coalesceBlock_spec_needs_stored`, `merge_inv_needs_prev` and `merge_inv_needs_unstored` show
  conditions needed. That the public operations keep the invariant is not proven yet.
- **Lean: the free tree in memory** (step 4a of `Lean/docs/memory-layer.md`;
  `Lean/Oris/Mem/FreeTree.lean`). `FreeTree m t g L` states that memory holds the red-black tree of
  free blocks `L`, with its equal-size chains, keyed by the sizes in the blocks' headers.
  `treeInsert_spec` and `treeErase_spec`: `insert_counted` and `erase_counted` keep it, with at
  most two and three rotations, and change no word outside the records of the sentinel and the
  nodes. `FreeTree.frame`: it depends on those records and the sizes only. The model's write-back
  is now proven faithful (`writeBack_readsBack` in `Lean/Oris/Mem/WriteBack.lean`,
  `insertWritesWithin`, `eraseWritesWithin`). At the heap layer, `Lean/Oris/RB/Heap/Multi.lean`
  gathers the multi-tree in one relation, kept by every branch (`MultiTree.insert`,
  `MultiTree.erase`), with what the operations write. The `_needs_` theorems
  `treeInsert_spec_needs_apart`, `_needs_fresh`, `_needs_page`, `_needs_aligned`, `_needs_fits`,
  `_needs_freeTree`, `treeErase_spec_needs_member`, `_needs_freeTree`,
  `FreeTree.frame_needs_sizes`, `writeBack_readsBack_needs_apart` and `_needs_encodable` show
  conditions needed.
- **Lean: the layout over every arena** (step 3b-ii of `Lean/docs/memory-layer.md`;
  `Lean/Oris/Mem/Layout.lean`), which completes theorem 2. `addBlock_spec`: `add_block` lays out
  an arena over any prior contents, with one unused block. `Layout` states that every arena is
  tiled, on whole pages, and that no two overlap; `Counted`, that `allocated_bytes` is the sum of
  their lengths. On the model's functions, `split_layout`, `shift_layout` and `merge_layout` each
  edit one arena's block list and change no word outside it, `setUsed_layout` and
  `setUnused_layout` edit none, and `grow_spec` adds an arena and its bytes, for an `os::map`
  answer disjoint from every arena (`grow_none`: without an answer, nothing changes). The
  `_needs_` theorems `addBlock_spec_needs_min`, `_needs_multiple`, `grow_spec_needs_size`,
  `_needs_disjoint`, `split_layout_needs_disjoint` and `shift_layout_needs_disjoint` show
  conditions needed.
- **Lean: the block primitives keep an arena tiled** (step 3b-i of `Lean/docs/memory-layer.md`;
  `Lean/Oris/Mem/Tiled.lean`), theorem 2 but for `add_block`. `Tiled m base len xs` states an
  arena's layout, a front fence, the real blocks `xs` and a back fence, linked by their headers;
  over any memory with the laws, `splitBlock_tiled` (a block cut in two), `shiftBlock_tiled` (a
  header moved up) and `unlink_tiled` (a block merged into the one before) each turn the list
  into the expected one, beneath them `linkAfter_tiled`, `setUsed_tiled` and `setUnused_tiled`,
  with `splitBlock_reads`, `shiftBlock_reads` and `unlink_pred` (the blocks' sizes and flags
  afterwards). The `_needs_` theorems `splitBlock_tiled_needs_room`, `_needs_min`,
  `_needs_multiple`, `_needs_tiled`, `shiftBlock_tiled_needs_room`, `_needs_multiple`,
  `unlink_tiled_needs_member`, `linkAfter_tiled_needs_multiple`, `_needs_room`, `_needs_real`,
  `_needs_link`, `setUsed_tiled_needs_member` and `setUnused_tiled_needs_member` show each
  condition needed. `Lean/Oris/Mem/Rd.lean` gains the
  header read-after-write lemmas and the primitives' write sets.
- **Lean: the list ring** (step 3a of `Lean/docs/memory-layer.md`; `Lean/Oris/Mem/Ring.lean`),
  the first of the memory layer's invariant theorems. `list.rs`'s `push_back` and `unlink_node`
  keep the list a ring of two-word links whose elements are the expected list, over any memory
  with the laws: `pushBack_spec` (a node added at the end) and `unlinkNode_spec` (a node taken
  out), with `pushBack_frame` and `unlinkNode_frame` (every word but the ones written reads as
  before) and the `_needs_` theorems `pushBack_spec_needs_listRing`, `pushBack_spec_needs_apart`
  and `unlinkNode_spec_needs_member`. `Lean/Oris/Mem/Rd.lean` holds the read-after-write lemmas
  the later steps reuse.
- **Lean: the trace corpus replayed through the memory layer's model** (step 2b of
  `Lean/docs/memory-layer.md`). `lake exe memreplay` (`Lean/Tools/MemReplay.lean`) replays every
  record of `examples/traces/`, which the HPHA oracle wrote, through `orisnik.rs`'s routing
  (`Lean/Oris/Mem/Route.lean`, the bucket path an input) and the model of `tree.rs`, and compares
  each entry's tree lines and the results of the operations that reach the tree: 22,110
  operations, 7,489 of them with tree lines, 0 mismatches. A new `lean-ci.yml` job runs it. The model is now generic over its memory
  (`WordMem`, with its laws `LawfulWordMem`); the replay runs it on a hash map
  (`Lean/Oris/Mem/HashMem.lean`), whose laws are proven.
- **Lean: the memory layer's model** (`Lean/Oris/Mem/`; step 2a of `Lean/docs/memory-layer.md`).
  `tree.rs`, with the `block.rs` and `list.rs` code it calls, transcribed one memory write per
  Rust write and one event per `chronicle!`, over one memory of 64-bit words holding headers,
  list links, tree nodes and payloads. The tree is a view of that memory: a tree operation runs
  the heap layer's operation on it and writes the records back whole (a listed departure). The
  searches `tree.rs` calls (`lowerBound`, `upperBound`, `succ`, `next`) join `Heap/Model.lean`.
  Five kernel-checked theorems about three runs match the events and results of
  `tree-coalesce.record` and of records #0 and #1 of `alloc-aligned.record`:
  `allocAligned_record0`, `allocAligned_record1`, `treeCoalesce_log`, `treeCoalesce_ptrs`,
  `treeCoalesce_end`.
- **Lean: the tree path's block arithmetic** (`Lean/Oris/Arith.lean`; the memory layer's step 1,
  `Lean/docs/memory-layer.md`). `hdr_fields`: the header word's size and flag stay apart.
  `split_spec`, `merge_spec`, `shift_spec`, `addBlock_spec`: `split_block`, `unlink`,
  `shift_block` and `add_block` give the sizes and positions they should, without overflow, as
  does every other pointer offset of `tree.rs` and `block.rs`. `alignmentOffs_spec`,
  `alignedFit`, `alignedSplit_spec`, `alignedShift_spec`: the aligned path's offset, fit test,
  padding split and shift gap; `alignUp_spec`: `align_up`'s address does not wrap for an
  address below `2^63` (`alignUp_needs_addrBound`).
  `reallocSums_spec`, `resizeSum_toNat`, `prevMove_below`: the neighbour sums of `realloc`,
  `realloc_aligned` and `resize`, and growing into the previous block moves the payload down.
  `wholeArena_spec`: `purge`'s span. `allocated_map`, `allocated_unmap`: the `allocated_bytes`
  counters never wrap while the mapped regions are disjoint and below `2^63`.
- **Lean: the aligned bucket path** (`Lean/Oris/Arith.lean`). `alignedBucket_spec`,
  `bucketSlot_aligned` and `alignedBucket_slots_aligned`: every slot `alloc_aligned`'s bucket
  hands out is aligned, for every small size and alignment, which is also the arithmetic of
  E11's fix; `plainBucket_misaligned`: E11's defect, every odd slot of the 24-byte bucket at 8
  modulo 16.
- **Errata CI** (`.github/workflows/errata-ci.yml`): a comment in `Rust/` or `Zig/` that calls
  something an HPHA quirk, bug or deviation must cite its erratum, and every erratum cited must
  be in the register. The six such comments now cite E1, E5 and E11.
- **A handwritten trace for E11** (`examples/traces/handwritten/realloc-aligned-bucket.trace`),
  moving aligned bucket blocks at alignments 16 to 128 with the size's own bucket partly filled.
- **Lean: the transfer theorems** (step 4c, the last step of the heap layer,
  `Lean/docs/heap-layer.md` §4 theorem 7; `Lean/Oris/RB/Heap/Spec.lean`). `insertCounted_spec`
  and `eraseCounted_spec`: `insert_spec` and `eraseAt_spec` for `rbtree.rs`'s pointer code. On a
  heap representing an ordered, valid red-black tree with a black root, `insert_counted` leaves
  the tree unchanged with no rotation (`Chain`) or returns a heap representing an ordered, valid
  tree with a black root holding the library `RBNode.insert`'s elements in order, after at most
  two rotations (`Node`); `erase_counted`'s `Node` branch, at a located node that is not chained,
  returns one holding the old elements but the node, in order, after at most three rotations.
  `eraseCounted_promote_spec`: its `Promote` branch, given groups that keep the keys, returns
  one with the member in the node's place, ordered and valid with the same black height, with no
  rotation; with `eraseCounted_link` (the tree unchanged), every branch keeps the tree ordered and
  valid, under each theorem's hypotheses, and `Tree.located_of_mem` locates any attached node, as
  the erase theorems take it. Each hypothesis about the starting state is needed: `insertCounted_spec_needs_ordered`,
  `_needs_balanced`, `eraseCounted_spec_needs_ordered`, `_needs_balanced`, `_needs_notChained`,
  `eraseCounted_promote_spec_needs_keyed`, `_needs_headNotNull`, `_needs_ordered` and
  `_needs_balanced`. New in `Fixup.lean`: `eraseAt_spec_fill` (`eraseAt_spec` at a node's
  location, from which `eraseAt_spec` now follows; `eraseAt_spec_fill_needs_ordered`,
  `_needs_balanced`), `balanced_of_fill` (the converse of the library's `Path.Balanced.fill`),
  `eraseAtClean_of_balanced`, `red?_of_balanced`, `exists_fill_of_mem`, `graft_root` and
  `not_ordered_of_toList`; in `Counted.lean`, `eq_of_map_eq_some`, the refutation step of the
  `_needs_` theorems that read the computed heap, now shared by them.
- **Lean: the equal-key chains** (step 4b of the heap layer, `Lean/docs/heap-layer.md` §4
  theorem 6; `Lean/Oris/RB/Heap/Chains.lean` and `Footprint.lean`). `Groups h head t g`: each
  attached node heads a ring, on `next` and back on `prev`, through the other members of its
  group, which are detached, real addresses, listed once, outside the tree and in one group;
  `Stored t g x`: the multi-tree stores `x`; `Keyed cmp key t g`: the members compare equal to
  their attached node. One theorem per branch of the counted operations, giving the new tree,
  groups and stored set (the erased node leaves it, the inserted one joins it):
  `eraseCounted_link`, `eraseCounted_promote` (given `head ≠ null`), `eraseCounted_node` (the
  groups give `!chained`: `Groups.not_chained`) and `insertCounted_groups`; `Keyed.link`,
  `Keyed.promote` (the promoted member compares equal to the erased node), `Keyed.subtree` and
  `Keyed.insert`. Each hypothesis about the starting state is needed:
  `eraseCounted_promote_needs_headNotNull`, `eraseCounted_node_needs_alone`, `_needs_eraseAtClean`,
  `_needs_blackRoot` and `insertCounted_groups_needs_blackRoot`. The fix-ups' footprints:
  `Footprint` (no chain link changes, no record outside the sentinel and a list of addresses) and
  `LinksClosed`, with `Tree.linksClosed` and the rotation, colour and structural lemmas; new
  `_frame` cores, from which the earlier statements follow unchanged:
  `insertFixupLoop_refines_frame`, `insertFixup_refines_frame`, `eraseFixupLoop_refines_frame`,
  `eraseFixupHpha_refines_frame`, `eraseFixup_refines_frame`, `eraseCounted_refines_frame` and
  `insertCounted_refines_frame` (which also gives the `Chain` branch's heap). New lemma
  `eraseAt_toList` (`Fixup.lean`), extracted from `eraseAt_spec`.
- **Lean: the counted operations' descents and `Node` branches** (step 4a of the heap layer,
  `Lean/docs/heap-layer.md` §4 theorem 6; `Lean/Oris/RB/Heap/Counted.lean`).
  `insertDescent_refines` and `successorDescent_refines`: `insert_counted`'s and `erase_counted`'s
  descents perform `zoom` and `leftmost`, fuel the depth of the subtree walked plus one.
  `insertCounted_refines`: `insert_counted` performs `Oris.RB.insert` (kind, rotation count and
  tree) in a tree with a black root, the `Chain` branch included (its tree is unchanged).
  `eraseCounted_refines`: `erase_counted`'s `Node` branch, at a located node that is not chained
  (`!chained h node`), performs `eraseAt`, given a black root and `EraseAtClean` (new in
  `Fixup.lean`: `DelFixClean` at the hole `eraseAt` hands `delFix`); it takes no hole-invariant
  hypothesis, its proof establishing `erase_fixup`'s from `substitute_with`'s and `switch_with`'s
  writes. Each hypothesis is needed: `insertCounted_refines_needs_blackRoot`,
  `eraseCounted_refines_needs_blackRoot`, `_needs_notChained` and `_needs_eraseAtClean`. New
  definitions `EraseAtClean` and `graft` (`Fixup.lean`); new lemmas: `fill_graft`, `graft_assoc`,
  `leftmost_snd_graft`, `pathDepth_leftmost_le`, `red?_fill_node`, `rootColour_ne_red_of_fill`,
  `fill_ne_nil_of_ne_root` and `stage2L_red?` (`Fixup.lean`);
  `Located.up_graft`, `Located.down_graft`, `RepPath.slot_graft`, `Rep.frame_links` and
  `Tree.frame_links` (`Rep.lean`); `setNeighbour_left` (and its four siblings) and
  `linkIntoChain_links` (`Apply.lean`).
- **Lean: `erase_fixup`'s two root readings agree** (step 3d of the heap layer,
  `Lean/docs/heap-layer.md` §4 theorem 5 and §6; `Lean/Oris/RB/Heap/CachedRoot.lean`).
  `eraseFixup_cached_eq`: `rbtree.rs`'s `erase_fixup`, which reads the root once, and HPHA's,
  which re-reads it, return the same heap (every field of every address) and the same rotation
  count, on every input of `eraseFixupHpha_refines`, in a tree with a black root, with any fuel.
  This settles the open question of the first stage with no fidelity fix and no `Cpp/ERRATA.md`
  entry. Corollaries for the Rust's reading: `eraseFixup_refines` and `eraseFixup_refines_depth`.
  Each hypothesis is needed: `eraseFixup_cached_eq_needs_delFixClean`, `_needs_hole` and
  `_needs_blackRoot` are kernel-checked counterexamples on concrete heaps, the smallest found by a
  search kept in `Lean/docs/evidence/2026-12-06-cached-root/`. New lemmas:
  `rootValue`, `rootValue_getD` and `fill_node_root` (`Fixup.lean`), `Located.root_eq` and
  `Located.root_red`, `makeBlack_eq_self`, `eraseFixupLoop_zero`, and `finish_left_located` and
  `_right_located`, from which `finish_left` and `_right` now follow.
- **Lean: `erase_fixup` performs `delFix`** (step 3c of the heap layer, `Lean/docs/heap-layer.md`
  §5; `Lean/Oris/RB/Heap/EraseFixup.lean`). `eraseFixupLoop_refines` and `eraseFixupHpha_refines`:
  in HPHA's reading (the root re-read), from any located subtree, the hole possibly empty, given
  the hole invariant (the sentinel's scratch `parent` and side name the slot) and `DelFixClean`
  (`delFix` never reaches its nil-sibling departure, which `delFixClean_of_balanced` derives on a
  valid tree), the pointer code leaves a heap representing `delFix`'s tree, after `delFix`'s
  number of rotations. `eraseFixupHpha_refines_depth`, the second fuel theorem. `Fixup.lean` gains
  `delFix`'s arms as equations (`delFix_root`, `delFix_{left,right}_{red,black}_{some,none}`).
  The Rust's reading, the root read once, is step 3d (above).
- **Lean: `insert_fixup` performs `insFix`** (step 3b of the heap layer, `Lean/docs/heap-layer.md`
  §5). `insertFixupLoop_refines` and `insertFixup_refines`: from any located subtree whose tree
  has a black root, `insert_fixup`'s pointer code leaves a heap representing `insFix`'s tree, after
  `insFix`'s number of rotations. `insertFixup_refines_depth`, the first fuel theorem: fuel at
  least the tree's depth suffices, so the heap model's fuel never runs out there.
- **Lean: `attach_to`, `substitute_with` and `switch_with` perform their zipper steps** (step 3a
  of the heap layer, `Lean/docs/heap-layer.md` §5). `attachTo_refines`: from an empty hole, the
  red leaf `insert` hands to `insFix`. `substituteWith_refines_left` and `_right`: a node with at
  most one child gives way to it, and the child's `parent` word names the slot, also when it is
  the sentinel (the scratch fields `erase_fixup` reads). `switchWith_refines`: another address
  takes a node's tree position, subtrees and colour, as the successor does in a two-child erase
  and the next chain member in `Promote`. Each operation, `rotate` included (`rotateAt_apply`),
  also has a per-address description of its result and a frame theorem listing the records it
  changes.

### Changed

- **CI: macOS is checked locally, off the pull-request path.** GitHub's macOS runners cancelled
  most of the macOS jobs of pull requests #40 to #45 before they ran a step, which failed the
  required checks. `rust-ci.yml`, `zig-ci.yml`, `c-abi-ci.yml` and `trace-ci.yml` now run their
  macOS legs only on a manual dispatch. `scripts/macos/` (moved into the repository) installs the
  toolchains on an Apple Silicon Mac and runs the same checks (`check.sh`, which adds `tracegen
  verify` and CI's full rejected-trace check to the former out-of-repo script), recording each
  run as the commit status `macOS (local)`; `pending.sh` lists the commits that still need one.
- **Lean: toolchain `v4.37.0`** (was `v4.36.0-rc2`), with Batteries pinned to its tag of the same
  name and elan `4.5.0` in `lean-ci.yml` (was `4.2.4`). The vendored `Lean/RBTree/` was taken
  again from upstream's `v4.37.0` commit, which changes one import that Batteries `v4.37.0`
  deprecates (`Lean/RBTree/NOTICE.md`); every proof builds unchanged. `lake exe audit` also
  recognises an equation lemma Lean generated about a foreign constant that is private to its
  own module, as Lean `v4.37.0` makes `RBTree.RBNode.depth`'s matcher.
- **The errata register moved** from `Cpp/ERRATA.md` to `docs/errata/README.md`, with a new
  section E (open defects, none today), uniform fields for new entries (status, how it was found,
  a reproducer, the code comments and Lean theorems that cite it) and one write-up file per entry
  that needs more than a page. Every reference to it now points there.
- **Lean: the cross-check no longer compares `erase_fixup`'s two root readings** (the heap
  layer's decision 8). `eraseCounted_spec` covers `erase_counted`'s call to `erase_fixup` from an
  ordered, valid tree, so the model's `eraseCounted` calls `eraseFixup` as the Rust calls `erase_fixup`;
  `eraseCountedHpha` is gone and `eraseCountedWith`, without its `reread` parameter, is
  `eraseCounted` (`eraseFixupHpha`, which steps 3c and 3d are about, stays), and `lake exe
  xcheck` no longer prints the line `erase_fixup's root, read once or re-read: … erases differ`.
- **Lean: conventions for finishing a step, and for hypotheses and evidence**
  (`Lean/CONVENTIONS.md`). A step of a design note's plan is finished in its own pull request with
  every place that records what is proven (§ *Finishing a step*, a checklist). A headline
  theorem shows that each hypothesis about its starting state is needed, preferably by a
  kernel-checked `<theorem>_needs_<hypothesis>` counterexample (§ *Statements say what the doc
  says*). Figures a doc quotes come from scripts kept in `Lean/docs/evidence/` (§ *Scratch work,
  evidence and audits*). Two heap-layer proof patterns: lemmas stated in the form their users
  rewrite with, and core theorems that expose a witness. `lake exe audit` also holds the
  Markdown under `Lean/` to 100 columns (table rows and unbreakable lines excepted); every case
  of § *What the checks reject* was re-run.
- **Lean: proof robustness** (the audit of 2026-11-21; `Lean/CONVENTIONS.md` § *Proof
  robustness*). `Rep.node_inv` and `nodup_node` return structures with named fields
  (`Rep.NodeView`, `NodupNode`); core's `List.nodup_append` shape is unpacked in Fixup.lean only
  (`nodup_node`, `nodup_node_intro`, `nodup_withList`); `Rep.ne_root` and `rotateAt_sentinel` state
  once what proofs repeated; `insert_fixup`'s loop is unfolded only by three per-branch lemmas
  (`insertFixupLoop_red_uncle`, `_black_uncle_outer`, `_black_uncle_inner`); no `simp [*]`, no
  `simp_all` mid-proof, no `rename_i` binding a match's fields. `switchWith_apply` is stronger: it
  takes only that `this` differs from `node`'s children and parent (no longer `this ≠ node`, nor
  anything of `node`'s own address), thanks to `parent_setChild`, `red_setChild`,
  `red_setParentPtr` and `red_setParentSide`. Statements are otherwise unchanged.
- **Lean: `Oris/RB/Heap.lean` split into `Oris/RB/Heap/`** (the audit of 2026-11-21): `Model.lean`
  (the transcriptions), `Rep.lean` (the abstraction relation), `Apply.lean` (each operation
  address by address), `Structural.lean` (rotate and step 3a) and `InsertFixup.lean` (step 3b);
  `Heap.lean` remains as the overview that imports them, so `import Oris.RB.Heap` still works.
  Every declaration keeps its name. The zipper-only facts `Side.other`, `nodup_node`,
  `pathDepth`, `rootColour` (with `rootColour_up_left`/`_right`) and `pathDepth_add_depth_le`
  moved to `Fixup.lean`, generalised from addresses to any element type: `pathDepth`,
  `rootColour` and their lemmas are now `Oris.RB.*` rather than `Oris.RB.Heap.*`. The pointer-code
  rule of the cross-port invariant now points to `Heap/Model.lean`.
- **Lean: the checking tools tightened** (the audit of 2026-11-21). `lake exe audit`'s lint now
  rejects every `#` command (`#eval!` got past it) and every name with a `Lean` component
  (`_root_.Lean...` did), and enforces the 100-column rule. The cross-check's trace prints the
  sentinel's right child and neighbour links too, so a stray write to them fails the run, and
  its last coverage item now counts what it claims, fix-ups that rotate at the root: 82 of the
  9,935 erases, where the old count, 447, also included erasing the root node itself.
- **Lean: a fresh-eyes audit before step 3c** (`Lean/docs/audits/2026-11-21-fresh-eyes/`, which
  keeps its verified findings). `switchWith_frame` and `rotateAt_apply` drop a hypothesis each
  that they did not need, so they are stronger; `modify_red` is now `Heap.modify_red`. The design
  note defines the plan's steps 3a-3d and records two findings for what comes next: step 3c's
  refinement needs a `DelFixClean` hypothesis (on an unbalanced tree the heap model, like the
  Rust, paints the sentinel red), and the cached-root theorem a black root (on a red root the two
  readings differ). Documentation made consistent throughout.
- **Lean: the heap model's `child` and `rotate` are now `childAt` and `rotateAt`**, and the
  theorems about them are renamed with them: `rotate_refines_left` and `_right` (cited in 0.3.2
  below) are now `rotateAt_refines_left` and `_right`, likewise `rotateAt_refines_left_frame`,
  `_right_frame`, `rotateAt_frame`, `rotateAt_links` and `rotateAt_parent_fields`. Under their
  old names they shadowed the zipper's `Oris.RB.child` and `Oris.RB.rotate` inside
  `Oris.RB.Heap` (`Lean/docs/heap-layer.md`, §7, decision 4). Statements are otherwise
  unchanged (the rotation proofs now go through `rotateAt_apply`).
- **CI runs on `ubuntu-24.04`, pinned**, instead of `ubuntu-latest`, which GitHub is moving
  to Ubuntu 26: the Linux image now changes only when the workflows say so.

### Fixed

- **ERRATA E11: an aligned realloc that moved between buckets lost its alignment**
  (`docs/errata/E11-aligned-bucket-realloc.md`). `realloc_aligned(p, size, alignment)`, for a
  small size and an alignment from 16 to 256, moved a block that outgrew its slot to the bucket
  of its inflated size alone, not of that size rounded up to the alignment, and could return a
  pointer only 8-byte aligned (`realloc_aligned(p, 24, 16)` after `alloc_aligned(16, 16)`), on
  every surface: the allocator's own API, `GlobalAlloc::realloc`, the nightly `Allocator`
  trait, `std.mem.Allocator.remap` and the C ABI. A size that is a multiple of its alignment was
  safe in a normal build, so typed Rust allocations (`Vec<T>`, `Box<T>`) were; under the debug
  allocator, whose guard enters the bucket choice, alignments of 32 or more were hit even then.
  Inherited from the 2007 reference. Both ports now move through the bucket `alloc_aligned`
  picks (`bucket_realloc_aligned` / `bucketReallocAligned`, over the new
  `Buckets::realloc_direct` / `Buckets.reallocDirect`), and the trace oracle carries the same
  fix as `Cpp/oracle/errata/E11.patch`, which `build_trace_oracle.ps1` now applies after
  `letopis.patch`, as it will any `errata/E<n>.patch`. The records of `synthetic-mixed` and
  `synthetic-realloc` were regenerated from it: each has one operation that now moves to a
  different bucket. A departure from HPHA that changes requests which already worked, so it
  ships in a minor release, not as a fidelity patch.
- **`Cpp/oracle/build_trace_oracle.ps1` accepts an output directory containing a space.** Its
  `"/Fo:$OutDir\"` ended in `\"`, which escapes the closing quote once PowerShell quotes the
  argument, so `cl` rejected the command line. CI's temp path has no space and never hit it.

- **ERRATA E12, in part: a new header or tree node no longer reads the bytes it replaces**
  (`docs/errata/E12-uninitialised-reads.md`). Splitting or shifting a block, and putting a free one in
  the tree, kept a few flag bits of a word that still held the program's bytes. Where the program had
  left them uninitialised (a struct's padding is enough), that read is undefined behaviour in Rust.
  No wrong result was observed. Inherited from the 2007 reference. Both ports now write the whole word
  (`init_next` and `init_parent` / `initNext` and `initParent`). No state transition changes, and no
  record. The last such read, `ptr_in_bucket`'s, goes with E6, below.
  In Lean, `linkAfter_congr` proves that what `link_after` leaves no longer depends on the bytes
  replaced. For a tree node that was already so (`attachTo_congr`, `linkIntoChain_congr`): the old bits
  were read, then overwritten.
- **ERRATA E6, and the rest of E12: a large block is never taken for a small one**
  (`docs/errata/E6-exact-routing.md`). To tell them apart, `free`, `realloc`, `resize` and `size` read
  a marker at the end of the pointer's 64 KiB page, as HPHA does. In a large block, the program's own
  data can be there. If it matched, `size` answered 8 for a block of 200,000 bytes, and `free` could
  corrupt the heap. If it was uninitialised, the read was undefined behaviour in Rust. Both ports
  now keep a table of their bucket pages (`PageSet`) and read nothing in the page. It takes a mapping
  of 64 KiB while small allocations use up to 256 MiB, and doubles with them. That mapping is not in
  `allocated()`. It keeps the size of the peak, and goes back to the OS with the last bucket page, at a
  `purge` or at the end. No
  state transition changes, and no record. The trace oracle carries an equivalent fix,
  `Cpp/oracle/errata/E6.patch`. A deliberate departure from HPHA, so it ships in a minor release.
- **ERRATA E13: `orisnitsa` no longer walks a list of pages on each small `free` in release builds**
  (`docs/errata/README.md`). The check of `ptrInBucket` was the argument of a `std.debug.assert`, which
  Zig evaluates in every build. With 391 pages in one bucket, a `free` took 1.9 microseconds; it takes
  10 nanoseconds. `orisnik` never had this.
- **ERRATA E14: HPHA's assertions on the tree are back in both ports**
  (`docs/errata/E14-tree-assertions.md`). Both had lost 14 of the 18. One of them forbids asking for the
  element before the smallest one: without it, `pred_or_succ` never ended, or returned a node that is
  not a predecessor. Nothing in Oris asks, so no program was affected. They run in
  Rust's debug builds, and in Zig's `Debug` and `ReleaseSafe`. Rust's release builds and Zig's `ReleaseFast`
  do not change, nor does any state transition or record. In Lean, `minOrMax_spec` covers
  `min_or_max`, which had no model, `pred_of_smallest_diverges` states the defect, and `linkAfter_word`
  says that a new block header has both flag bits clear.

## [0.3.2] - 2026-11-15

A fidelity patch (`ROADMAP.md` § *Fidelity fixes are patches*), plus the machine-checked proofs
in `Lean/`, which ship in neither package. Without `debug-allocator` nothing changes: every state
transition, and every transition record of the trace corpus, is the same as in 0.3.1. With it,
both ports now clamp small requests as HPHA's debug build does (see *Fixed* below), which changes
one documented number: after a request of 1 to 7 bytes, `requested()` grows by the size asked for
plus 16 (21 for `alloc(5)`, as in HPHA), no longer by 8 plus 16. `orisnik` and `orisnitsa` 0.3.2
ship in lockstep.

### Added

- **Machine-checked proofs in Lean 4** ([`Lean/`](Lean/README.md)), about the algorithms
  `orisnik` runs, every one checked by Lean's kernel alone. CI re-checks every declaration in
  the kernel from scratch (`leanchecker --fresh`), and an axiom audit run outside the build
  (`lake exe audit`) fails on any `sorry`, `native_decide`, `bv_decide` or hand-written axiom in
  any declaration of any proof module, private and auxiliary ones included, and on any
  metaprogramming or debug option in the proof sources:
  - **Size arithmetic** (`Oris/Arith.lean`), on 64-bit words with the Rust's own operators:
    `round_up` is exact whenever it does not overflow and computes the same word as HPHA's for
    every power-of-two alignment up to 2^30; at or below `MAX_ALLOCATION`, `normalize_size` and
    `Tree::grow` cannot overflow (ERRATA E1, port side) while HPHA's unchecked normalization of
    `SIZE_MAX`, with HPHA's own `round_up`, is zero (E1, HPHA side); `alloc_aligned`'s guard
    cannot underflow; on the plain allocation path every small request lands in the smallest
    bucket that fits it (the aligned bucket path is not covered).
  - **The red-black tree** (`Oris/RB/Fixup.lean`): `insert_fixup`/`insert_counted` and
    `erase_fixup`/`erase_counted` (`Node` branch), transcribed case for case on zippers, turn an
    ordered, valid red-black tree with a black root into another, with at most two rotations per
    insert and three per erase; an insert yields exactly the elements of the vendored library's
    verified insert, and an erase of a key present in the tree (for a transitive comparison)
    finds the element equal to it, removes exactly that element, and leaves none equal to the
    key. HPHA's `insert_fixup` and `erase_fixup` assertions (four facts, six sites), which the
    ports neither check nor prove, are theorems.
  - **The model agrees with the code**: the new ignored test
    `rbtree::tests::print_lean_model_cross_check_trace` prints, after each of 20,000 operations,
    the rotation count and kind, the whole tree of keys with its colours, every node's `parent`
    word and equal-key chain, and the sentinel's scratch fields; keys repeat and the tree is
    drained to empty again and again, so the chain branches and the fix-ups at the root run.
    `lake exe xcheck` replays the trace through the Lean models and requires every line to match,
    the trace to be complete, and every operation kind and rotation count to occur. New workflow
    `lean-ci.yml` runs the proofs (warnings as errors), the audit, the kernel replay and this
    cross-check on every pull request, behind one status check, `Lean CI success`; the Miri job of
    `rust-ci.yml` runs the test too (1,000 steps under Miri).
  - **The pointer layer, its definitions** (`Oris/RB/Heap.lean`, planned in
    [`Lean/docs/heap-layer.md`](Lean/docs/heap-layer.md)): `rbtree.rs`'s pointer code on a model
    heap, one write per Rust write in the Rust's order (`rotate`, `attach_to`, `substitute_with`,
    `switch_with`, the chain operations, both fix-ups, `insert_counted`, `erase_counted`).
    `lake exe xcheck` replays the cross-check trace through it too: it matches the Rust on all
    20,000 operations, and `erase_fixup` reading the root once (as both ports do) or re-reading
    it (as HPHA does) yields the same heap on all 9,935 erases.
  - **The pointer layer, its first theorems** (`Oris/RB/Heap.lean`): the abstraction relation
    saying when a heap *is* a zipper state (`Rep`, `RepPath`, `Located`); in a represented tree
    no address occurs twice (`Rep.nodup`, from the relation alone, with no separate distinctness
    hypothesis), and writes outside it preserve it (`Rep.frame`; `RepPath.frame`, which also
    needs the sentinel's links and colour unchanged); and
    `NodeBase::rotate`, write by write, performs the zipper rotation the red-black proofs use
    (`rotate_refines_left`, `rotate_refines_right`), changing only the four records its frame
    theorems name. The other pointer functions are still to come.
  - A verified red-black tree library, vendored verbatim from
    `leanprover-community/batteries-recycling` ([`Lean/RBTree/NOTICE.md`](Lean/RBTree/NOTICE.md)),
    and [`Lean/CONVENTIONS.md`](Lean/CONVENTIONS.md).

### Fixed

- **The ports' `clamp_small_allocation` now ports HPHA's exactly, guard included; ERRATA E10
  withdrawn.** HPHA's clamp is `(s + MEMORY_GUARD_SIZE < MIN_ALLOCATION) ? MIN_ALLOCATION -
  MEMORY_GUARD_SIZE : s`; the ports had dropped the guard term. Without `debug-allocator` the
  two are equal, so release builds, every state transition and the trace corpus are unchanged.
  With it (a 16-byte guard), HPHA's clamp raises nothing, while the ports raised requests of 1
  to 7 bytes to 8. In debug builds:
  - the record now holds the size asked for, as in HPHA (`alloc(5)` records 5, and `requested`
    grows by 5 + 16 = 21, no longer 8 + 16), and a sized free compares it raw, as HPHA does;
  - the guard bytes start right after the bytes asked for, so an overrun into bytes `[size, 8)`
    of a small allocation is now detected (`docs/debug-allocator.md` listed that blind spot as
    a caveat; it is gone);
  - the bucket chosen is the same as before.

  `Cpp/ERRATA.md` E10, which v0.2.0 recorded as a defect in HPHA's debug mode, is withdrawn
  with a correction note: HPHA's debug build, compiled from `Cpp/` with MSVC, records 5 for
  `alloc(5)` and accepts `free(p, 5)`. The v0.2.0 workaround (clamping the caller's size before
  the comparison, on the bucket path) is removed from both ports. `Oris/Arith.lean` follows:
  `clampSmall` takes the guard, `clampSmall_spec` is `max(size, 8 - guard)`, and
  `small_alloc_bucket` no longer needs a bound on the guard.

## [0.3.1] - 2026-10-24

A documentation patch: no change to either port's API or behaviour, so every state transition,
and every transition record, is the same as in 0.3.0. `orisnitsa` 0.3.1 ships in lockstep with
no Zig change.

### Fixed

- **docs.rs now documents the whole crate.** It builds with default features unless told
  otherwise, so the 0.3.0 pages lacked every feature-gated item: `letopis` (`trace`), the debug
  allocator (`debug-allocator`) and the `Allocator` impl (`nightly`). `Cargo.toml` now asks for
  all three (`[package.metadata.docs.rs]`), and each gated item is labelled "Available on crate
  feature … only".

### Changed

- CI builds the docs exactly as docs.rs does (nightly, `--cfg docsrs`, the features read from
  `Cargo.toml`), so the gap cannot come back unnoticed. `RELEASING.md` records v0.3.0's lessons:
  Miri runs unfiltered, doc tests included; a feature-gated docs.rs page is checked after each
  release; tags are annotated.
- `ROADMAP.md`: v0.4.0 plans a reorganized top-level README.

## [0.3.0] - 2026-10-23

### Added

- **The cross-port invariant is now checked, not argued (v0.3.0).** An identical allocation
  sequence must drive both ports through identical internal state transitions; v0.3.0 makes
  that a CI gate, against the 2007 HPHA reference itself.
  - **`letopis`** (*летопис*, "chronicle") — behind the new `trace` Cargo feature
    (`orisnik::letopis`) and `Config.trace` (`orisnitsa.letopis`). Every state transition
    HPHA performs emits an event at the same point in both ports: OS maps and unmaps,
    bucket-page spawns, releases and list moves, splits, shifts, every block merge,
    red-black tree inserts and erases (with which branch ran and how many rotations it cost),
    small-free-list pushes and erases, and the most-recently-freed cache.
    [`examples/traces/EVENTS.md`](examples/traces/EVENTS.md) lists each site in HPHA, Rust
    and Zig. With the feature or flag off no emission exists in the compiled code (only the
    tree fixups' rotation counting remains, a local count nothing reads).
  - **`replay`** runs a trace on a fresh instance and writes its **transition record**, every
    address normalized to (mapping id, offset), so records compare byte for byte across
    ports and OSes. A trace is checked in full first: malformed lines and calls with no
    defined result (constraints C1–C8) are refused with their line, nothing executed.
    `cargo run --example replay --features trace -- <file>`, `zig build replay -- <file>`.
  - **`Recorder`** wraps an instance — in Zig also as a `std.mem.Allocator` — and writes the
    calls made through it as a trace.
  - **The trace and record formats**, ISO/IEC 14977 EBNF, with the semantic constraints that
    keep every replay clear of undefined behaviour and of the inputs `Cpp/ERRATA.md` records
    as broken upstream: [`examples/traces/GRAMMAR.md`](examples/traces/GRAMMAR.md). User
    guide: [`docs/traces.md`](docs/traces.md).
  - **The HPHA oracle**: [`Cpp/oracle/trace_replay.cpp`](Cpp/oracle/trace_replay.cpp) replays
    a trace on the 2007 allocator, its hooks added by `letopis.patch` to a scratch copy (40
    added lines; `Cpp/hpha.*` untouched).
  - **The corpus**: twelve hand-written traces, one per allocator path, and seven generated
    ones (`examples/traces/`), each with the record HPHA writes; both ports reproduce all
    nineteen byte for byte. **`tracegen`** (`benchmarks/scripts/tracegen`) generates traces
    from seeded planner, parser and synthetic workloads, identically on every OS.
  - **Trace CI** (`.github/workflows/trace-ci.yml`): `tracegen verify`, and both ports
    replaying the corpus on Linux, Windows and macOS, and HPHA on Windows, every record
    compared with the committed one; every trace of `examples/traces/rejected/` refused by all
    three with the same message; and the benchmark tools built.
- **Benchmarks (v0.3.0).** [`benchmarks/`](benchmarks/README.md): a trace-replay harness per
  port (Rust: `orisnik` against the system allocator, mimalloc, jemalloc and snmalloc;
  Zig: `orisnitsa` against `smp_allocator` and `c_allocator`) measuring wall time,
  per-operation latency and memory on million-operation traces; mimalloc-bench with Oris
  added as two `LD_PRELOAD` shims; the protocol in
  [`benchmarks/methodology.md`](benchmarks/methodology.md); the first results in
  [`benchmarks/results/v0.3.0/`](benchmarks/results/v0.3.0/SUMMARY.md).
  - **Where Oris's time goes.** `bench-rust --no-purge` skips a trace's purges and
    `--pass breakdown` times each operation kind and path separately;
    `benchmarks/scripts/purge-ablation.py` runs both. Most of Oris's gap to mimalloc on these
    traces is the OS round trip that purge causes — without it Oris beats glibc on every trace
    and matches mimalloc on three of five — and on large blocks the best-fit tree: [the
    diagnosis](benchmarks/results/v0.3.0/README.md#without-purge-the-ablation).
- `rbtree`: `insert_counted`/`erase_counted` (Zig `insertCounted`/`eraseCounted`) report
  which branch of HPHA's `do_insert`/`do_erase` ran and how many rotations rebalancing cost.
  Internal; the algorithm is unchanged, and the counts are checked in tests against a
  counter inside `rotate` itself.

## [0.2.0] - 2026-09-30

### Added

- **User documentation for the debug allocator (v0.2.0).**
  [`docs/debug-allocator.md`](docs/debug-allocator.md) — what it catches and what it cannot,
  every diagnostic with its cause and fix, how to read a leak report, `check()` / `report()`,
  the `#[global_allocator]` recipe, costs and limits — and two runnable examples that make an
  overrun on purpose: `cargo run --example catch_an_overrun --features debug-allocator` and
  `zig build example`. CI builds and runs both. `zig build docs` now generates the Zig API
  reference into `zig-out/docs/`.
- **Leak detection, `check()`, `report()` and `OrisError` (v0.2.0, Phase 5 — completes the
  debug allocator).** With `debug-allocator` / `OrisnitsaWith(.{ .debug = true })`:
  `check()` audits every live allocation — its recorded size must fit the block and its
  guard ramp must be intact — and returns the first problem in address order as an error
  (`Orisnik::check` → `Result<(), OrisError>`, `#[non_exhaustive] OrisError { Os, Corruption }`,
  a new public type; `Orisnitsa.check` → the same shape as a Zig error set), instead of
  panicking; it ports `allocator::check`. `report()` prints HPHA's report — total requested and
  allocated bytes, then one line per live allocation with its allocation callstack — to
  stderr (`Orisnik::report`, and `write_report(&mut dyn fmt::Write)` for a caller-supplied
  sink; `Orisnitsa.report(writer)`). A block still live when the allocator is dropped /
  `deinit`ed is a **leak**: it is audited and reported, every idle page is released, and then
  it panics — HPHA's destructor, which runs `purge(); check(); report();` and asserts the
  heap empty (Rust skips the panic while the thread is already unwinding, where a second
  panic would abort). A new `Corruption` kind, `Oversized`, covers the audit's size check.

  The Rust teardown is the hard part, and Miri found three constraints on it.
  `Drop::drop(&mut self)` cannot call `purge()`, which rewrites the free tree and page lists
  through pointers derived long before; and — the surprise — it also cannot *read* the
  tree's sentinel through the pointers stored in the nodes if the allocator lives in a `Box`
  (as `oris_destroy` makes it): moving into a `Box` retags it, so one such read makes the
  box's deallocation undefined behaviour under Tree Borrows. Teardown therefore only reads
  what it must, in a fixed order: it writes its flags into `self` first, walks the buckets
  (which need no sentinel reads), walks the free tree with a new `visit_all_readonly` that
  recognises the sentinel by address and never dereferences it, and threads the purgeable
  arenas onto a list through their own payloads (an allocator cannot allocate) before
  unmapping them. The debug leak audit walks the record *book* (storage order), not the
  record tree, for the same reason — so `Drop`'s leak report lists blocks in storage order (roughly
  allocation order; a removal from the middle perturbs it), while `report()` lists them by
  address. `orisnitsa` has no aliasing model
  to satisfy: its `deinit` simply calls `purge`.

  A deliberate divergence from HPHA's destructor: it `assert`s the heap empty in *any*
  assert-enabled build, whereas the ports check for leaks only under the debug allocator
  (and there always, not as a compiled-out `assert`); without it, dropping is silent, as it
  was. The report also goes to stderr, where HPHA `printf`s to stdout.

  Two consequences worth stating. After a corruption has been *detected* the hooks are off and
  records may be stale (a caller who caught the panic can free the block, which then no longer
  retires its record), so `check()` refuses with an error rather than read freed memory; and
  because teardown now walks structures bound to the instance's address, an `Orisnik` that has
  served a request must not be moved before it is dropped (a `debug_assert!` at the top of
  `drop` catches it).

  `orisnitsa` specifics: `OrisError = error{ Os, Corruption }` is the codebase's first Zig
  error set; since an error set carries no message, `check(?*Diagnostic)` takes an optional
  fixed-buffer out-parameter for the description (no allocation). `report(*std.Io.Writer)`
  and `reportToStderr()` print HPHA's report with callstacks as hex return addresses (symbol
  resolution stays out of the allocator). Zig cannot catch a panic in a test, so the leak
  path is tested through a private `deinitReturningLeaks` that does everything except panic.
  The C-ABI's `oris_destroy` now calls `deinit`, so C callers get their memory back in both
  ports. A debug `Orisnitsa` must be `deinit`ed or its record pages leak.

  Also worth knowing: `write_report` writes into a caller-supplied sink, and whatever that
  sink allocates while the hooks are suspended is unrecorded, so for an `Orisnik` that is the
  `#[global_allocator]` use `report()` (straight to stderr) instead. The C-ABI's
  `oris_destroy` under `debug-allocator` aborts on a leak, as the panic cannot cross the
  `extern "C"` boundary.
- **Debug hooks wired into the allocator (v0.2.0, Phase 4).** With `debug-allocator` /
  `OrisnitsaWith(.{ .debug = true })` the record store from Phase 3 is now live: every
  allocation is recorded (address, requested size, source, guard seed, callstack) and every
  free, realloc, resize and purge goes through HPHA's own hooks — `debug_add`,
  `debug_remove`, `debug_replace`, `debug_update`, `debug_check`, `debug_purge` — at exactly
  the points and in exactly the order HPHA calls them. The hooks own the guard seed, the
  ramp write and the poisoning, so the three can no longer disagree; that code moved out of
  the Phase 2 size-class wrappers, which are back to plain inflate shims. `free` now
  verifies the block *before* reclaiming it: a record must exist (else: double free or a
  foreign pointer), a sized free's size must match, and the guard ramp must still equal the
  recorded seed (else: something wrote past the end of the block). Payloads are poisoned at
  the *recorded* size, which retires Phase 2's "poison the usable size" approximation.
  Detected corruption is fail-fast (`panic!` / `std.debug.panic`); detection itself is a
  plain value (`verify`), so it is testable in both ports. `requested()` reports HPHA's
  running total of requested bytes (each block plus its guard reservation); if the record
  store cannot get a page, `alloc` frees the block and returns `None`/`null` — a value, as
  in HPHA. One deliberate addition to HPHA's check points: `realloc_aligned`'s misaligned-move
  branch verifies the block *first* (HPHA verifies only later, inside `free`), because that
  branch reads the block's header before anything else; it changes no state and both ports
  carry it. A failed `realloc` leaves the original allocation *and* its record untouched
  (the `Cpp/ERRATA.md` E9 correction). Without the feature the hooks are no-ops (Rust:
  `#[inline]` stand-ins the compiler removes; Zig: never analysed).

  Three things in `orisnik` that `orisnitsa` does not need. (1) *Re-entrancy:* a `busy` flag
  makes nested allocator calls made while a hook runs skip the hooks. No hook allocates
  from its own instance today, so this is an enforced invariant, tested directly, that the
  `report()`/`write_report` (Phase 5), which format strings while iterating the store, rely on.
  (2) *`#[global_allocator]`:* std's backtrace lock is process-wide and non-reentrant, and
  std allocates while holding it, so an allocator that captures a backtrace inside `alloc`
  **deadlocks** against application code that is itself capturing one (a panic hook with
  `RUST_BACKTRACE=1`, an explicit `Backtrace::capture`) — found by
  `tests/debug_global_allocator.rs`, which force-captures a backtrace from user code with
  `Orisnik` as the process's allocator (it hung before this rule). An instance used
  through `GlobalAlloc` therefore records **no callstack**; every other record field, and so
  every detection above, still works. Such a program must be built with `panic = "abort"`.
  (3) *After a detected corruption* an `Orisnik` sets a `disabled` latch that turns every
  later hook off for good: the panic message and payload are allocated unrecorded and
  outlive the hook. `orisnitsa` captures into a fixed buffer with no lock and no allocation
  and its panic does not unwind, so it has none of these three concerns.

  A defect in HPHA's own debug mode is fixed rather than reproduced (`Cpp/ERRATA.md` E10):
  `alloc(5)` records size 8 (it clamps first), but `free(p, 5)` compared the raw 5 against
  it and asserted on a perfectly legal call. Both ports compare the way the record holds the
  size: clamped for a bucket-path record, raw for a tree-path one (an aligned request past
  `MAX_SMALL_ALLOCATION` alignment goes to the tree, which never clamps — an unconditional
  clamp would have introduced a false report there; caught in review, pinned by a test in each
  port).
  > **Correction (2026-11-15):** this paragraph is wrong — HPHA has no such defect; the 8 came
  > from the ports' guard-unaware clamp. See `Cpp/ERRATA.md`'s E10 correction note and the
  > `[Unreleased]` entry above.

  `orisnitsa` specifics: a debug instance must be `deinit()`ed or its record pages leak;
  `RecordStore.replace(ptr, fresh)` and `update(..., callstack)` changed signature; and
  `os.test_vm.failMapAfter` budgets need one extra map under debug (the record page). Zig
  cannot catch a panic, so detection is tested through the pure `verify`, and dispatch wiring
  through debug-only hook-invocation counters (`stats`) that never let a corrupted free
  continue.

- **Allocation-record store and callstack capture (v0.2.0, Phase 3).** The data structures
  behind HPHA's `debug_record_map`, for `debug-allocator` (Rust: feature-gated) and
  `OrisnitsaWith(.{ .debug = true })` (Zig: the record modules are non-generic and always
  compiled; unwired when this phase landed — Phase 4, above, wired them into the dispatch
  layer). A `Record` remembers one live allocation — address,
  the size the caller requested, which sub-allocator served it (`Source`), the seed of
  its guard ramp, and where it was allocated from. Records live densely in a
  page-chained `RecordBook` (HPHA's `virtual_book`: push/pop at the back only) and are
  indexed by address in the existing intrusive red-black tree via a `RecordStore`
  (`add`/`find`/`remove`/`replace`/`update`); removing from the middle swaps the last
  record into the hole and re-links it, as HPHA does. The store is pure bookkeeping — it
  never dereferences the caller's allocation, so poisoning and the guard-ramp assert
  stay with the dispatch layer. A new strict guard check (`check_guard_seeded`/
  `checkGuardSeeded`) compares the trailing ramp against the *recorded* seed, closing
  the self-consistency-only gap the earlier `check_guard` documented. Callstacks:
  `orisnik` captures a real `std::backtrace::Backtrace` (`force_capture`, so it works
  regardless of the embedder's `RUST_BACKTRACE`), and `orisnitsa` a fixed 8-frame
  address buffer via `std.debug.captureCurrentStackTrace` (HPHA's own depth); HPHA's
  version is a stub. The two ports' records differ in size (`orisnitsa` inlines the 8
  addresses; `orisnik` holds a `Backtrace`), so the record book's page capacity differs —
  debug-only diagnostic storage, outside the state-transition invariant. `Backtrace`
  capture allocates and takes std's non-reentrant backtrace lock; Phase 4 resolved that by
  recording no callstack for an `Orisnik` used through `GlobalAlloc` (see the Phase 4 entry
  above); the store already captures before it mutates any state. Symbol resolution is
  left to display time (`orisnik`'s `report()` prints the `Backtrace`, which resolves symbols
  when formatted; `orisnitsa`'s prints raw return addresses). Miri supports both the capture and symbol
  resolution (the latter only when run with `-Zmiri-isolation-error=warn`, because std
  asks for the current directory first): one test drives real, heap-owning backtraces
  through swap-remove, replace, update and drop under Miri, and the name-checking test
  runs there as an opt-in; other tests use the cheap no-op capture under Miri, since
  each real capture costs ~1.5 s. Deliberate departure
  from the plan's sketch: HPHA's dense `virtual_book` is ported faithfully rather than a
  free-slot `RecordPage`. Found by Miri while building it: `Drop::drop(&mut self)`
  must not unlink intrusive-list nodes (a foreign write to a protected tag under Tree
  Borrows); `RecordBook::drop` releases its pages without unlinking, and
  `list.rs`'s module doc now records the rule that `Drop for Orisnik` applies (Phase 5).
- **Payload poisoning (v0.2.0, Phase 2 — completes this phase).** Behind
  `debug-allocator`/`config.debug`: fresh allocations and freed blocks both get
  filled with a repeating `{0xFF, 0xC0, 0xC0, 0xFF}` pattern (a quiet-NaN bit
  pattern in either endianness), ported from HPHA's `initial_fill`
  (`Cpp/hpha.cpp:762-767`) exactly — catching reads of uninitialized memory and
  use-after-free reads with a recognizable pattern instead of plausible-looking
  leftover data. Wired into the same tree/bucket `alloc`/`alloc_aligned` choke
  points guard bytes already use (fill after the guard write — the two spans are
  disjoint, so order has no functional effect, only fidelity value) and into
  `free`/`free_with_size`/`free_with_size_aligned` (fill *before* the underlying
  reclaim, matching HPHA's `debug_remove`-before-`bucket_free`/`tree_free` order).
  `realloc`/`resize` are deliberately untouched — HPHA's own `update`/`replace`
  never poison either. `calloc` needed no changes: it already composes for free
  (`alloc`'s poison, then `calloc`'s own zero-fill, in that order).

  `free`'s pointer-only overload has no caller-supplied size, so it poisons the
  block's own current, deflated usable size (a substitute for HPHA's exact
  allocation-record-tracked original size — *superseded in Phase 4*, which poisons at the
  recorded size); `free_with_size`/`free_with_size_aligned` already have the
  caller's original size in hand and use it directly, matching HPHA exactly. One
  test deliberately reads a block's payload immediately after `free()` (before
  `purge()`) to confirm the poison — empirically checked under Miri
  (`-Zmiri-strict-provenance -Zmiri-tree-borrows`) rather than assumed sound, and
  it passes clean.

  No behavior change with the feature/config off. Full suites verified in both
  ports (cargo test/clippy -D warnings with/without the feature and combined with
  nightly; zig build test in Debug and ReleaseSafe; zig fmt), plus Miri on the
  Rust side.
- **Bucket-path memory guard bytes (v0.2.0, Phase 2).** Completes the guard-byte
  reservation started by the tree-path commit above. Unlike the tree path, the
  bucket path has no per-block header to inflate — `bucket::is_small_allocation`
  itself becomes guard-aware (`size + MEMORY_GUARD_SIZE <= MAX_SMALL_ALLOCATION`,
  ported from HPHA's own `is_small_allocation` exactly, with a saturating add so a
  pathologically huge `size` can't wrap into falsely reporting "small"), shifting
  the bucket/tree dispatch boundary down by 16 bytes under the feature/config —
  exactly mirroring HPHA. New `bucket_alloc`/`bucket_alloc_aligned`/
  `bucket_realloc`/`bucket_resize` choke points parallel the tree-path ones
  (`bucket_alloc_aligned` folds the guard in *before* rounding to alignment, not
  after — order matters, not just that both happen, per HPHA's own
  `round_up(size + MEMORY_GUARD_SIZE, alignment)`).

  The single most important fix in this commit: `free_with_size`/
  `free_with_size_aligned` independently recompute a pointer's bucket index from
  its caller-supplied original size, and that recomputation must apply the
  *identical* guard inflation the original `alloc` used — without it, a live
  pointer frees into the *wrong* bucket's free list (verified empirically, not
  just reasoned about: reverting just this one inflate call and re-running the
  new regression test reproduces a `bucket_index` mismatch, off by exactly 2 size
  classes, in both ports — `Cpp/hpha.h`'s own `free(void*, size_t[, size_t])`
  inflates before recomputing for exactly this reason).

  Both ports' `VintageRand`-derived cross-port golden-number test (bucket/tree
  split counts over the shared stress-workload stream) now asserts distinct,
  empirically-measured pairs for the feature/config on vs. off, since the shifted
  dispatch boundary moves a handful of borderline sizes — the two ports' measured
  numbers agree exactly, confirming the guard-byte dispatch logic didn't diverge
  between them.

  No behavior change with the feature/config off. Full suites verified in both
  ports (cargo test/clippy -D warnings with/without the feature and combined with
  nightly; zig build test in Debug and ReleaseSafe; zig fmt), plus Miri with
  -Zmiri-strict-provenance -Zmiri-tree-borrows on the Rust side.
- **Tree-path memory guard bytes (v0.2.0, Phase 2).** Behind `debug-allocator`/
  `config.debug`: every tree-path allocation now reserves and writes a trailing
  16-byte guard ramp (`seed, seed+1, ..., seed+15`, wrapping) immediately after the
  caller's own requested bytes, ported from HPHA's `write_guard`
  (`Cpp/hpha.cpp:745-751`) exactly, including its size (`MEMORY_GUARD_SIZE`) and
  placement. `orisnik::alloc`/`alloc_aligned`/`realloc`/`realloc_aligned`/`resize`
  (and `orisnitsa`'s equivalents) all route through new private wrapper methods
  (`tree_alloc`/`tree_alloc_aligned`/`tree_realloc`/`tree_realloc_aligned`/
  `tree_resize`) that inflate the real block size by the guard reservation and
  write/rewrite the ramp on success (*Phase 4 moved the ramp write into the debug hooks; the
  wrappers are now plain inflate shims*) — invisibly to every caller (`size`/`querySize`
  report exactly the original request either way). `spomen::guard`/`spomen_guard`
  add a directly-tested, self-consistency-only `check_guard`/`checkGuard`
  primitive (*superseded in Phase 4*: dispatch is now driven by the seeded check on the
  recorded size, and the unseeded form is test-only).

  The existing test-only `VintageRand` (the Microsoft CRT `rand()` port) is
  promoted to production (`Rust/src/rand.rs`, `Zig/src/rand.zig`) and now also
  seeds the guard ramp, so both ports write byte-identical ramps for an identical
  allocation sequence — not merely per-port-plausible content.

  One real bug was caught by testing through the actual dispatch (not just the
  low-level ramp primitive) and fixed before landing: the first `resize`
  implementation only rewrote the guard when the block grew *past* the caller's
  requested size, which misses the case where growth lands *exactly* on it (the
  guard's position still moves). The fix — always rewrite, at the block's actual
  reported new size — mirrors HPHA's own `resize` body exactly (`hpha.h`
  reassigns `size` to `tree_resize`'s real return value before calling
  `debug_update`, unconditionally, whether or not growth occurred).

  No behavior change with the feature/config off — both full suites (`cargo
  test`/`clippy -D warnings` with and without `debug-allocator`, incl. `nightly`
  combined; `zig build test` in Debug and ReleaseSafe) pass unchanged, plus Miri
  (`-Zmiri-strict-provenance -Zmiri-tree-borrows`) on the Rust side. The bucket
  path followed in this phase's later commits, and the allocation records, callstack
  capture and dispatch hooks in Phases 3 and 4; leak detection and `check()`/`report()`
  followed in Phase 5.
- **The `debug-allocator` / `spomen` toggle scaffolding (v0.2.0, Phase 1).**
  Behavior-inert groundwork for porting HPHA's `DEBUG_ALLOCATOR` mode: `orisnik`
  gains a `debug-allocator` Cargo feature (same shape as the existing `nightly`)
  and an always-compiled `guard` module holding just `MEMORY_GUARD_SIZE` (16 when
  the feature is on, 0 otherwise — not yet consumed anywhere); `orisnitsa`'s
  `Orisnitsa`/`Buckets`/`Tree` become generic type constructors over a new
  `spomen.Config`, matching Zig's own `std.heap.DebugAllocator(comptime config:
  Config)` shape, so the eventual debug instrumentation gets a compiler-guaranteed
  zero-cost-when-disabled property rather than an optimizer hope. Both ports'
  default (non-debug) behavior and every existing test are unchanged; each port
  gains one new test exercising the debug-enabled side of the toggle end to end.
  See `ROADMAP.md`'s v0.2.0 milestone.
- **`Cpp/oracle/main_c_abi.cpp`** — Lazarov's own `main.cpp` benchmark (from the
  maintainer's archived HPHA copy, not in this repo), mechanically ported onto the
  `oris_*` C ABI: 512 Ki live allocations at its `r^8`-skewed size distribution,
  freed in its randomized order, run once manually against both ports' real
  libraries (audit's "Option A"). Both survive intact — exit 0,
  `allocated after purge: 0`, including the `realloc(ptr, 0, 0)` call F5 blocked
  before v0.1.1. See [`Cpp/oracle/README.md`](Cpp/oracle/README.md) for build/run
  instructions; MSVC/Windows-only and not wired into CI, matching
  `oracle_trace.cpp`'s existing precedent.

### Fixed

- **The Zig debug allocator was unreachable from an importing package (v0.2.0 Phase 1–5;
  found while writing the leak probe).** `root.zig` exported only the concrete default
  `Orisnitsa`, so `Orisnitsa(.{ .debug = true })` — the spelling `INSTALL.md` and the READMEs
  gave — compiled only inside the package, and `allocator()` accepted only the default type.
  `root.zig` now exports `OrisnitsaWith` (the generic) and `Config`, `allocator()` accepts a
  pointer to any instantiation (its vtable is generated per type), and a root-level test
  drives the debug allocator through the public names only. The docs use `OrisnitsaWith`.
- **Review follow-ups (Phase 5).** A Rust drop after a detected corruption used to be silent
  about the records it then declined to audit; it now prints one line saying so (a caught
  corruption panic no longer makes the leaks behind it vanish without a word). The Rust report
  no longer leaves a blank line after a record's callstack (as in Zig's). The Zig leak panic,
  which no in-process test can catch, is now pinned by `zig build test` running
  `src/leak_probe.zig` and requiring it to fail with the leak report (exit code 3 on Windows,
  SIGABRT elsewhere; skipped in ReleaseSmall, where a panic is a bare trap). The Zig
  `report golden output` test assumed the 24-byte block sat at the lower address, which
  only the Windows mappings happened to satisfy — found by the first Linux run, fixed. A
  32-bit build of the Zig port now stops at a `@compileError` with a message, like Rust's.
  The remaining differences between the ports' diagnostic output — a Rust callstack begins
  with the allocator's own frames, a Zig one is trimmed to the caller; Zig does not yet resolve
  symbols — are documented in `ROADMAP.md`.
- **Dropping a used-then-moved `Orisnik` hung release builds (Rust, v0.2.0 Phase 5; found
  by the Phase 5 consistency review).** The teardown walks structures whose sentinels bind
  to the instance's address; a value that had served requests and was then moved (returned
  from a builder, say) held sentinels naming its old address, and the walk never reached its
  own — an infinite loop where the `debug_assert!` tripwire is compiled out, and, with
  `debug-allocator`, a double panic (the record book unmapping garbage while the tripwire
  unwound) that aborted the process. `Buckets`, `Tree` and the record book now latch their
  address when they first map memory (a cold path; the hot paths gain nothing) and `Drop`
  leaks instead of walking when it has changed — what such a value did before `Drop`
  existed. The Zig port has no such hazard (`deinit` is an explicit call on a stable
  address). Also: the Zig test helper `finishDebug` never saw its `failed` flag (its
  `errdefer` was declared before the `defer`, so ran after it), so a test that failed *and*
  leaked crashed the runner instead of reporting the real failure.

- **Bucket→tree `realloc` clobbered the new block's guard ramp (v0.2.0 Phase 2, both
  ports; found by the Phase 2 consistency review, not by a test).** When a
  guard-enabled `realloc`/`realloc_aligned` promotes a bucket allocation onto the tree
  path, the port copied the old slot's *whole* inflated `elem_size`, including its
  trailing guard ramp. HPHA's own `memcpy` copies `elem_size - MEMORY_GUARD_SIZE`
  (`Cpp/hpha.h:1322`, `:1367`); the port had reasoned that copying the extra bytes was
  "harmless" because the new block is larger, overlooking that the new block's *own*
  ramp — already written by `tree_alloc` at `[size, size + MEMORY_GUARD_SIZE)` — lands
  inside that range whenever `elem_size > size` (a 256-byte slot promoted to a
  250-byte request), so the old ramp's tail overwrote it. Latent, because nothing
  checks guards from dispatch yet; it would have become a false corruption report the
  moment `free`/`realloc` verification is wired in. Both crossovers now copy only the
  payload (`deflate(elem_size)`, further capped at `size` on the aligned path). Two new
  regression tests per port (plain and aligned) failed before the fix, in both
  languages, and pass after it.

### Changed

- **Dropping an allocator now returns its idle memory to the OS, in every build.** Until now
  an `Orisnik` that went out of scope (or was `oris_destroy`ed, or an `Orisnitsa` that was
  `deinit`ed) leaked every OS page and arena it had mapped unless the caller had called
  `purge()` first; `oris_destroy`'s doc even said so, "matching HPHA" — which was wrong, as
  HPHA's destructor begins with `purge()`. `Drop` / `deinit` now does the equivalent, with
  no checks or output outside the debug allocator, so `oris_purge` before `oris_destroy` is
  no longer needed. A page that still holds a live allocation stays mapped (the allocation
  leaked; its memory is not reclaimed behind the caller's back), and a `static` allocator
  (the `#[global_allocator]` pattern) is never dropped and is unaffected. This is a
  behaviour change for code that dropped an allocator and kept using pointers into it —
  which was already outside the contract, since an allocation may not outlive its
  allocator.
- **Zig `// SAFETY:` coverage and Rust rustdoc links (pre-existing gaps closed).** The
  pre-v0.2.0 Zig code (`tree`, `block`, `bucket`, `align`, `os`, `rbtree`, `orisnitsa`,
  `allocator`, `list`) justified raw-pointer operations without the literal
  `// SAFETY:` tag `Zig/CONVENTIONS.md` requires; every such site now carries one
  (comment-only change, no behavior difference). In Rust, four broken intra-doc links
  reported by `cargo doc --document-private-items` (`tree.rs`, `rbtree.rs`,
  `orisnik.rs`) are fixed.
- **Phase 2 consistency pass (documentation, annotations, tests).** Applied both
  `CONVENTIONS.md` files to the Phase 2 code and removed prose the phase had made
  stale: `// SAFETY:` tags on the Zig guard/poison call sites (the older Zig code was
  brought into line in the separate entry below), a mis-used
  `// PROVENANCE:` and a malformed `// CAST:` in Rust, an unannotated test index,
  explanations of why the bucket wrappers' `inflate(..).unwrap_or(..)` fallback is
  unreachable, `INSTALL.md`'s "currently inert" claim, "later phase" wording in
  `spomen.zig`/`guard.zig`/`orisnitsa.zig`, missing field/`init` docs on
  `VintageRand` (Zig), and `CONVENTIONS.md` coverage of the `guard`/`spomen` module
  split, `rand`, and the `if (config.debug) T else void` conditional-field idiom.
- **`Cpp/ERRATA.md`'s E9 corrected — not a real defect.** While planning v0.2.0's debug
  allocator, direct re-reading of `hpha.cpp:908-910` (`allocator::debug_replace`'s own
  `if (!newPtr) return;` guard, one call frame above the snippet E9 quotes) and of
  `bucket_realloc`/`tree_realloc`'s every branch (`hpha.cpp:256-267`, `:522-587`) showed
  a failed `realloc` never frees or moves the original block and never reaches
  `debug_record_map::replace`'s unconditional overwrite with a NULL pointer — so the
  "lost record for a still-live block" E9 described does not occur in the 2007 source.
  Porting the 2012 `replace_begin`/`replace_end` split is therefore not required for
  v0.2.0's correctness (though it remains a reasonable shape on its own merits). See
  `Cpp/ERRATA.md`'s E9 entry and `Cpp/NOTICE.md` for the full correction.
  Documentation-only.
- **F8's remaining note closed.** `Cpp/oracle/README.md`'s build instructions (for
  both `oracle_trace.cpp` and the new `main_c_abi.cpp`) now state explicitly that
  the build must not define `_DEBUG` — `Cpp/hpha.h`'s `MEMORY_GUARD_SIZE` shifts
  from 0 to 16 the moment it is, which would silently move every size class and
  split relative to the non-debug allocator being compared against. Documentation
  only.
- **F4 closed, no further action.** The pre-v0.2.0 audit's two proposed follow-ups to
  v0.1.1's debug-only move-detection tripwire — a `Pin`-based API, and a
  marker/eager-self-link redesign — were both evaluated and rejected: the former cannot
  help the `static`/`GlobalAlloc` surface (already immovable by construction) or the
  plain owned-value surface the finding actually reproduces against without breaking
  `Orisnik::new()`'s `const fn` shape, and the latter is precluded by the same
  const-fn-constructor constraint that motivates the lazy-sentinel-init design in the
  first place. Promoting the tripwire to an always-on check was also rejected — it sits
  on the hot path `Rust/CONVENTIONS.md`'s "never `assert!` where `debug_assert!`
  suffices" rule forbids. See
  [`docs/audits/2026-08-29-pre-v0.2.0-audit.md`](docs/audits/2026-08-29-pre-v0.2.0-audit.md#f4)'s
  resolution note; both ports' `# Address stability` doc sections now record the
  conclusion directly. Documentation-only — no behavior changes in either port.

## [0.1.1] - 2026-08-29

A fidelity-and-soundness patch. Every change below either restores agreement with
`Cpp/hpha.h`/`hpha.cpp` or removes undefined behaviour, so all of it ships as a patch
under the *Fidelity fixes are patches* rule now recorded in
[`ROADMAP.md`](ROADMAP.md#fidelity-fixes-are-patches). No input that previously
behaved correctly changes. Both ports carry every fix, as the cross-port invariant
requires; findings are numbered as in
[`docs/audits/2026-08-29-pre-v0.2.0-audit.md`](docs/audits/2026-08-29-pre-v0.2.0-audit.md).

### Fixed

- **F1 — unchecked size arithmetic silently under-allocated on very large requests.**
  Every tree-path request passed through `round_up(size, 16)`, a bare mask with no
  overflow check, so `alloc(usize::MAX)` wrapped to a *zero-byte* block in a release
  build and panicked in `align.rs`/`std.mem.alignForward` in a checked one. Both ports
  now decline any request above a new `tree::MAX_ALLOCATION` / `tree.MAX_ALLOCATION`
  (roughly `usize::MAX - 64 KiB`, derived from the headroom each rounding step on the
  path to a mapped arena needs) before that arithmetic runs. HPHA performs the same
  arithmetic unchecked; the bound is above any allocation a real machine could serve,
  so it only refuses requests upstream would have corrupted the heap over.
- **F1, `calloc` half — an overflowing `count * size` was fatal, not merely wrong.**
  `calloc` passed HPHA's unchecked product to both the allocation *and* the zero-fill,
  so `calloc(2, usize::MAX)` acquired a few bytes and then memset exabytes over them —
  a segfault in release, reproduced during the audit. Now `checked_mul` /
  `@mulWithOverflow`, returning null on overflow.
- **F3 — `purge()` under-reclaimed bucket pages relative to HPHA.** Both ports broke
  out of the page-list walk at the first *partially-used* page; HPHA's `bucket_purge`
  breaks only at the first *full* one and keeps walking. Because a bucket's page list
  is re-sorted only on the full↔not-full transition, an empty page can sit behind a
  partially-used one, and those pages were never returned to the OS. The walk now
  mirrors HPHA exactly, latching each node's successor before unlinking it.
- **F5 — a zero `alignment` aborted where HPHA accepts it.** HPHA's own precondition is
  `assert((alignment & (alignment-1)) == 0)`, which *passes* for zero, so upstream
  routes `alloc(size, 0)` and `realloc(ptr, size, 0)` to the unaligned path — and
  Lazarov's own `main.cpp` benchmark calls `realloc(ptr, 0, 0)`. v0.1.0 checked
  `is_power_of_two`/`isPowerOfTwo` instead, which rejects zero and aborted every
  debug/`ReleaseSafe` build on that call. Both ports now port the original expression
  verbatim, as `is_hpha_alignment` / `isHphaAlignment`. `free_with_size_aligned` /
  `freeWithSizeAligned` maps a zero alignment to `DEFAULT_ALIGNMENT` so it names the
  same bucket the allocation came from — pinned by a test over the whole
  `1..=MAX_SMALL_ALLOCATION` range.
- **F6 — a zero-length `realloc`/`remap` freed the block and then reported failure.**
  `GlobalAlloc::realloc(ptr, layout, 0)` and the `std.mem.Allocator` vtable's
  `remap(_, 0)`/`resize(_, 0)` forwarded to a `realloc` that frees, then surfaced the
  resulting null — which both interfaces define as "failed, your pointer is still
  live", inviting a double free from a caller that respects the contract. All three
  now decline without touching the block. (Both interfaces forbid a zero length, so
  this is a caller bug either way; the guard makes it a harmless one.)
- **F10 — a zero `orig_size` underflowed the size-class index.** `free_with_size(ptr, 0)`
  and both zero-size forms of `free_with_size_aligned` reached
  `bucket_spacing_function(0)` — `((0 + 7) >> 3) - 1` — which underflows to
  `usize::MAX` and indexes a 32-element array. No allocation can have an original size
  of 0 (`alloc(0)` returns null), so this is a caller bug; but the consequence was not
  uniform. `orisnik` was contained to a bounds-check panic by Rust's always-on slice
  check, while **`orisnitsa`'s `ReleaseFast` build has no bounds check and wrote out of
  bounds silently** — in the build users ship. All three entry points in both ports now
  recover through `free`'s pointer-based dispatch, which re-derives bucket-vs-tree
  ownership from the pointer and so releases the block correctly regardless of the bad
  size. Deliberately not an assert: the recovery is correct rather than a guess, and
  asserting would reproduce the F5 failure shape (aborts in checked builds, works in
  release). HPHA has the identical underflow and no bounds check at all.

### Changed

- **F4 — `Orisnik`/`Orisnitsa` document their address-stability contract, and debug
  builds enforce it.** Both types bind three pieces of state to the instance's own
  address on first use (two lazily self-linked sentinels plus every bucket page
  marker), so moving one after its first allocation silently breaks bucket/tree
  dispatch. That constraint was documented only inside the private `list`/`rbtree`
  modules; it is now an `# Address stability` section on each public type. Debug and
  `ReleaseSafe` builds latch the instance address on first use and trip a named
  assertion on the first operation after a move, instead of corrupting quietly;
  `ReleaseFast`/release pay one word of storage and no instructions. A `Pin`-based API
  that would enforce this at compile time is deferred to v0.2.0. HPHA's C++
  `allocator` carries the same implicit constraint (it defines no move constructor).
- `Buckets::ptr_in_bucket`'s debug cross-check now distinguishes its two possible
  causes: a false *positive* is the known HPHA-inherited marker collision, while a
  false *negative* means the owning allocator was moved (F4).
- `SECURITY.md`'s CWE-190/CWE-131 row described checked size arithmetic that did not
  exist in v0.1.0 (**F2**). F1 implements it; the row now matches the code, and the
  CWE-476 row records the one documented exception to "OOM is a value, never a panic".
- `ROADMAP.md` gains an explicit *Fidelity fixes are patches* rule under the versioning
  policy, with the two conditions a change must meet to qualify.
- **F7 — `Zig/CONVENTIONS.md` and `Zig/CLAUDE.md` named the wrong verification tool.**
  Both listed `std.testing.checkAllAllocationFailures` as covering allocation-failure
  paths. It cannot: that helper wraps a `FailingAllocator` around a *backing*
  `std.mem.Allocator` and passes it **to** the code under test, so it exercises
  allocator *consumers*. `Orisnitsa` consumes no allocator — it calls `os.map` directly
  — so there is nothing to wrap. It was correspondingly never used anywhere in `src/`.
  Both documents now describe the injection seam that actually fits, and say why.
- **F8 — `Cpp/NOTICE.md` claimed "Modifications: None".** The reference `hpha.h` in fact
  differs from the archived original on one line (`#define MULTITHREADED` commented out —
  a build-configuration choice matching both ports' single-threaded scope, not an
  algorithm edit). `hpha.cpp` is byte-identical. The NOTICE now records this in a table,
  declares which revision of the reference governs, and points at the new errata
  register.

### Added

- **[`Cpp/ERRATA.md`](docs/errata/README.md)** — a register of defects found in the HPHA
  reference, split by what the ports actually do about each: fixed (E1–E5), deliberately
  preserved (E6–E7), unreachable through the ports' surface (E8), and already fixed by
  the author in a later revision (E9). Every entry carries a **Trace-visible** verdict —
  whether the v0.3.0 trace-corpus gate should expect the C++ oracle and the ports to
  disagree — so that gate has a list to work from instead of firing on each deviation.
  The register also records the evidence each fix met the *Fidelity fixes are patches*
  conditions.
- **E9, found while writing that register and open for v0.2.0:** the 2007 reference in
  `Cpp/` loses a live allocation's debug record when a `realloc` fails. Two of
  `realloc`'s three debug call sites pass a possibly-`NULL` `newPtr` into
  `debug_replace`, whose unconditional `*record = debug_record(newPtr, ...)` then
  overwrites the record of the still-live original block. The author fixed this himself
  in a 2012 revision (splitting `replace` into `replace_begin`/`replace_end`, guarded by
  `if (ptr)`), which is *not* the source this directory carries. Nothing to fix in
  v0.1.1 — no debug subsystem is ported yet — but v0.2.0 should port the 2012 form.
  > **Correction (added while planning v0.2.0, 2026-09-28):** this entry is wrong — see
  > `Cpp/ERRATA.md`'s E9 correction note and the `[Unreleased]` entry below.
- **F7 — an out-of-memory injection seam, and coverage for every OOM path.** `os::map`
  had no failure seam, so every `?` / `orelse return null` on a `system_alloc` result in
  `Buckets` and `Tree` was unexecuted by any test — the OOM early-outs existed only on
  paper. `os::test_vm::fail_map_after` / `os.test_vm.failMapAfter` supplies one, and both
  ports now cover: OOM on all four alloc paths plus `calloc`, recovery once the OS stops
  refusing, and — the one with teeth — that a `realloc` which cannot grow reports failure
  **and leaves the original allocation live and intact**.
- **F9 — the entire public surface now runs under Miri (`orisnik`).** Miri cannot
  interpret `VirtualAlloc`/`mmap`, so before v0.1.1 every test that actually allocated
  was `#[cfg_attr(miri, ignore)]`: 22 allocator-path tests, including all of `Orisnik`,
  the `oris_*` C-ABI, `GlobalAlloc` and the `Allocator` trait, sat outside the soundness
  gate. `os::test_vm` now serves `map`/`unmap` from a `PAGE_SIZE`-aligned heap
  allocation **under Miri only** — a native `cargo test` still exercises the real
  syscalls, so this adds coverage rather than replacing it. v0.1.0 skipped **26 of its
  83 tests** under Miri; v0.1.1 skips **5** — `os.rs`'s four real-syscall tests, which
  Miri genuinely cannot interpret, and the manual C++ oracle tool — with **93 passing**
  under `-Zmiri-strict-provenance -Zmiri-tree-borrows`.
  - Nine tests gained a `purge()` they had been missing: with the stand-in backing
    `map`, pages the allocator holds until asked (matching HPHA) show up to Miri as
    still-live memory. That is the documented embedder contract, so calling `purge()`
    is both what a well-behaved caller does and a stronger assertion. `capi.rs`'s test
    now demonstrates the `oris_purge`-before-`oris_destroy` pattern `oris_destroy`'s own
    doc prescribes.
- **F9 — a randomized stress workload in both ports**, modelled on the shape of
  Lazarov's own `main.cpp` benchmark: 20 000 allocations at its `r^8`-skewed size
  distribution, freed in its randomized `i + rand() % (N - i)` order, with and without
  alignment — plus the assertions `main.cpp` never had. Every block is stamped with a
  fingerprint derived from its index and verified on free, so a block handed out twice
  or overlapping another fails loudly; `purge()` must then reclaim everything. Path
  coverage (~71% bucket, ~29% tree) is asserted so the workload cannot silently
  degenerate into a single-path test. This is the coverage class the suites had none of:
  the only randomized test in either port previously exercised the `RB-tree`, not the
  allocator. `orisnik` scales the workload down under Miri rather than skipping it
  there — Miri's cost is near-linear in the block count (measured at 22.9 s / 45.7 s /
  83.7 s / 149.9 s for 100 / 250 / 500 / 1000, i.e. `t ~= 8.8 + 0.141*N` s), so the
  full run would cost ~47 min while `N = 150` costs ~30 s and still puts a randomized
  alloc/free interleaving across both size paths under the soundness gate.
  - The generator is the **Microsoft C runtime's `rand()` LCG**, from Eric Jacopin's
    "Vintage RNGs" chapter (*Game AI Pro 3*) — verified bit-identical to the real CRT
    over 200 000 draws across five seeds before being relied on, and pinned in both
    ports by a golden vector from that chapter's own `srand(0)` corpus plus the
    `srand(1234)` seed `main.cpp` uses. Both ports therefore drive **one identical
    stream**, and a future three-way C++/Rust/Zig comparison (`ROADMAP.md`'s v0.3.0
    trace corpus) can generate Lazarov's exact sequence independently in each language
    rather than shipping recorded traces. The size distribution uses an integer
    analogue of `powf(r, 8.0f)` — deliberately, since float `pow` is not
    bit-reproducible across language runtimes.
- Regression tests for every finding above, in both ports: oversized and
  overflowing-product requests, the F3 page-list state (an empty page behind a
  partially-used one), zero-alignment accept/alloc/free round trips, the
  bucket-index agreement the zero-alignment free relies on, the
  raw-vtable/`GlobalAlloc` zero-length realloc guard, and the zero-`orig_size`
  recovery across all three entry points on both the bucket and tree paths.
  94 Rust tests (from 79) and 96 Zig tests (from 81).

## [0.1.0] - 2026-08-17

### Added

- The Rust port (`orisnik`) of HPHA's non-debug, single-threaded allocator
  (`DEBUG_ALLOCATOR`/`MULTITHREADED` remain out of scope, see `ROADMAP.md`):
  - Cross-platform VM layer, alignment helpers, and a tagged-pointer helper
    (`os.rs`, `align.rs`, `tag.rs`).
  - An intrusive doubly-linked list and red-black tree, both faithful ports of
    HPHA's `intrusive_list`/`intrusive_multi_rbtree` (`list.rs`, `rbtree.rs`),
    cross-validated against the reference C++ via a standalone oracle harness.
  - The block header and the bucket (small-allocation) and tree (large-allocation,
    best-fit + coalescing) sub-allocators (`block.rs`, `bucket.rs`, `tree.rs`).
  - The top-level `Orisnik` dispatcher plus its three public surfaces: the
    `oris_*` C-ABI, `unsafe impl GlobalAlloc` (opt-in `#[global_allocator]`), and
    an optional `unsafe impl core::alloc::Allocator` behind the nightly-only
    `nightly` Cargo feature (`orisnik.rs`, `capi.rs`, `global_alloc.rs`,
    `allocator_trait.rs`).
  - 80+ tests (60+ Miri-covered under `-Zmiri-strict-provenance
    -Zmiri-tree-borrows`), including a debug-only exhaustive-scan verification of
    `ptr_in_bucket`'s marker-based dispatch (mirroring HPHA's own `#ifndef
    NDEBUG` check) added after integration testing reproduced the false-positive
    HPHA's own comment already anticipates.
- The Zig port (`orisnitsa`) of the same HPHA slice, module-for-module mirroring
  `orisnik`:
  - Cross-platform VM layer, alignment helpers, and a tagged-pointer helper
    (`os.zig`, `align.zig`, `tag.zig`).
  - An intrusive doubly-linked list and red-black tree, both faithful ports of
    HPHA's `intrusive_list`/`intrusive_multi_rbtree` (`list.zig`, `rbtree.zig`),
    cross-validated against `orisnik`'s own already-C++-oracle-validated trace via
    a matching 3000-step operation trace (byte-for-byte identical).
  - The block header and the bucket (small-allocation) and tree (large-allocation,
    best-fit + coalescing) sub-allocators (`block.zig`, `bucket.zig`, `tree.zig`),
    including `ptr_in_bucket`'s debug-only exhaustive-scan verification from the
    start (ported ahead of the false-positive `orisnik` only added after
    integration testing).
  - The top-level `Orisnitsa` dispatcher plus its three public surfaces:
    `Orisnitsa`'s own methods, a `std.mem.Allocator` vtable (`resize` never
    moves, `remap` may — matching the vtable's own contract), and the `oris_*`
    C-ABI (`orisnitsa.zig`, `allocator.zig`, `capi.zig`).
  - 80+ tests, verified in `Debug`/`ReleaseSafe` (`std.testing.allocator` leak
    detection, runtime safety checks on) and `ReleaseFast`, on all three CI OSes —
    Zig's analog of the Rust port's Miri gate.
- A shared C header, [`include/oris.h`](include/oris.h), declaring the `oris_*` prototypes
  behind an opaque `OrisAllocator*` handle, identical for both ports, plus the build
  changes that make the `oris_*` C-ABI actually linkable by a real C/C++ caller instead
  of only compiled into each port's own test binary:
  - `orisnik`: `crate-type = ["lib", "cdylib", "staticlib"]` in `Cargo.toml` — `cargo build
    --release` now also emits `liborisnik.so`/`.dylib`/`orisnik.dll` and
    `liborisnik.a`/`orisnik.lib`.
  - `orisnitsa`: `build.zig` now builds static and shared library artifacts
    (`liborisnitsa.so`/`.dylib`/`.a`, or `orisnitsa.dll`/`.lib` on Windows) from a module
    rooted directly at `capi.zig` — Zig only auto-exports `export fn`s that live in a
    module's own root file, so rooting the library artifacts at `root.zig` (as initially
    tried) silently produced a library with no `oris_*` symbols at all; verified with
    `dumpbin /exports` and a real C smoke test linked against both the static and shared
    artifacts before landing.
- Project scaffolding ahead of the v0.1.0 allocator implementation:
  - Initial Rust (`orisnik`, edition 2024 / MSRV 1.85) and Zig (`orisnitsa`,
    0.16.0) package skeletons — `Cargo.toml`/`build.zig.zon` manifests, a green
    `cargo test`/`zig build test` baseline — ahead of either allocator core.
  - `Grit-ORIS` coding conventions and AI-assist wiring (`CLAUDE.md`) for both ports.
  - CI for both ports (3-OS matrix; Rust adds a Miri soundness lane) with aggregator
    gate checks, crates.io **Trusted Publishing**, and a re-rooted Zig release asset
    with a recorded `zig fetch` hash.
  - `INSTALL.md`, `SECURITY.md`, README badges, Dependabot, and the Rust lint floor.
- Release engineering ahead of the tag:
  - `RELEASING.md`, the release-ceremony checklist, plus tag↔manifest version
    consistency gates in both `rust-publish.yml` and `zig-release.yml`.
  - A cross-platform C-ABI smoke-test workflow (`c-abi-ci.yml`) that builds both
    ports' real linkable libraries and links a real C caller against each via
    `zig cc`; `oris.h` vendored into both packages with a CI drift check.
  - CI coverage for the `nightly` `Allocator`-trait feature (test + clippy),
    previously verified only locally; both release workflows' own gauntlets
    extended to match (Miri re-run on the exact tagged commit, `ReleaseFast`
    tests, a packaged-tarball build-test for the Zig release asset).
  - `Orisnik`'s single-threaded/UB-if-multithreaded contract published on its
    public type doc (previously only in a private module's comment).
  - The C++ oracle harness (`Cpp/oracle/`) behind the three-way RB-tree
    cross-validation, reconstructed and re-verified live: all 3000 steps match
    byte-for-byte across every C++/Rust/Zig pairing.

[Unreleased]: https://github.com/PCfVW/oris/compare/v0.3.1...HEAD
[0.3.1]: https://github.com/PCfVW/oris/compare/v0.3.0...v0.3.1
[0.3.0]: https://github.com/PCfVW/oris/compare/v0.2.0...v0.3.0
[0.2.0]: https://github.com/PCfVW/oris/compare/v0.1.1...v0.2.0
[0.1.1]: https://github.com/PCfVW/oris/compare/v0.1.0...v0.1.1
[0.1.0]: https://github.com/PCfVW/oris/releases/tag/v0.1.0
