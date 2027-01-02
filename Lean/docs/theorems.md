# The theorems about `orisnik`, one by one

The full list behind [`../README.md`](../README.md), which says in a page what is proven, what is
assumed and what is not covered. Start there: the terms used below are in its glossary.

The list follows the order in which the layers are built: size arithmetic, the red-black tree as an
algorithm, its pointer code, then the memory `tree.rs` manages. The theorem that closes them is
`run_good`, under *Every run of the operations and of the program's writes*. The last part says
how the models are compared with the Rust code.

**Size arithmetic** (`Oris/Arith.lean`), on 64-bit words with Rust's exact operators:

- `round_up` computes the mathematical round-up whenever its addition does not overflow
  (`roundUp_spec`); it computes the same word as HPHA's `round_up` for every power-of-two
  alignment up to `2^30` (`hphaMask_eq`, `hphaRoundUp_eq`). Above that, HPHA's mask is undefined
  behaviour at `2^31` (`-INT_MIN`) and a defined but wrong 0 from `2^32` on.
- ERRATA E1, both sides: every request up to `MAX_ALLOCATION` normalizes without overflow to a
  block size that is a multiple of 16, at least the request and at least `MIN_BLOCK_SIZE`
  (`normalizeSize_spec`), and `Tree::grow` cannot overflow on it (`growSize_spec`; composed in
  `alloc_sizes_no_overflow`); HPHA's unchecked normalization of `SIZE_MAX`, computed with HPHA's
  own `round_up` and mask, really is zero (`hpha_normalize_SIZE_MAX`).
- `alloc_aligned`'s guard cannot underflow and leaves enough headroom (`alloc_aligned_guard`).
- The bucket size classes: every `bucket_spacing_function` input in `[1, 256]` maps to one of 32
  buckets whose element size is the smallest class that fits (`bucketSpacing_spec`), and on the
  plain allocation path a small request, clamped and guarded, lands in that bucket
  (`small_alloc_bucket`); the inverse is an inverse; the aligned shortcut agrees on every multiple
  of 8; `clamp_small_allocation` is `max(size, 8 - guard)` (HPHA's guard-aware clamp:
  `max(size, 8)` without the debug guard, the identity with it); and `is_small_allocation` cannot
  be fooled by wrap-around (`isSmall_iff`).
- The aligned bucket path, and ERRATA E11 (`../../docs/errata/E11-aligned-bucket-realloc.md`): the
  bucket `alloc_aligned` picks, `round_up(size + guard, alignment)`, holds the request and has an
  element size that is a multiple of the alignment, so every slot of every page-aligned page of
  it is aligned (`alignedBucket_spec`, `bucketSlot_aligned`, `alignedBucket_slots_aligned`);
  `realloc_aligned`'s bucket branch moves through that same bucket. The bucket HPHA's version of
  that branch moves to, chosen by the size alone, need not be: for a 24-byte request every odd
  slot is at 8 modulo 16 (`plainBucket_misaligned`).
- The tree path's block arithmetic (the memory layer's step 1): the header word's two fields stay
  apart (`hdr_fields`); `split_block`, `unlink` and `shift_block` compute the block sizes and
  positions they should, with no overflow, for blocks that end below `2^64` (`split_spec`,
  `merge_spec`, `shift_spec`), and so do `add_block`, `thread_slot` and the header back from a
  payload (`Oris.Arith.addBlock_spec`, `threadSlot_spec`, `headerOf_blockMem`); the alignment
  offset is below the alignment and lands on a multiple of it (`alignmentOffs_spec`), and a
  multiple of 16 for a `mem` that is one (`alignmentOffs_mod16`); for an address below `2^63`,
  `align_up`'s address does not wrap (`alignUp_spec`, `alignUp_needs_addrBound`); and the aligned
  path's fit test, padding split and shift gap (16, 32 or 48) hold (`alignedFit`,
  `alignedSplit_spec`, `alignedShift_spec`); `realloc`'s, `realloc_aligned`'s and `resize`'s
  neighbour sums do not overflow (`reallocSums_spec`, `resizeSum_toNat`), and growing into the
  previous block moves the payload down (`prevMove_below`); `whole_arena`'s span is `48 + f + bs`
  (`wholeArena_spec`); the `allocated_bytes` counters never wrap while the mapped regions are
  disjoint and below `2^63` (`allocated_map`, `allocated_unmap`). Each hypothesis that is not
  obviously needed has a `_needs_` theorem.

**The red-black tree insert** (`Oris/RB/Fixup.lean`):

- `insFix_toList`: the insert fix-up only rearranges (in-order sequence unchanged).
- `insFix_rotations`: at most two rotations.
- `insFix_balanced`: it restores the red-black invariant.
- `insert_spec`: `insert_counted` on an ordered, valid tree with a black root either finds an
  element equal to the key and chains (tree unchanged, no rotation) or returns a valid, ordered
  tree with a black root holding exactly the elements, in order, of the library's verified
  `RBNode.insert`, after at most two rotations.

**The red-black tree erase** (`Oris/RB/Fixup.lean`):

- `delFix_toList`: the erase fix-up only rearranges.
- `delFix_rotations`: at most three rotations.
- `delFix_balanced`: it restores the red-black invariant, starting from the "double black" a
  spliced-out black node leaves.
- `eraseAt_spec`, `erase_spec`: `erase_counted`'s `Node` branch (splice out the node or its
  in-order successor, `switch_with`, fix-up) on an ordered, valid tree with a black root, for a
  transitive comparison, erasing a key that some element compares equal to, finds that element
  and removes exactly it, keeps all others in order, and leaves a valid tree with a black root,
  after at most three rotations; the lookup fails only when no element compares equal to the
  key, and after it no element left compares equal to the key (`erase_unique`).

**HPHA's assertions, as theorems.** HPHA asserts four facts, at six sites, that the ports
check in debug builds only; each site is a theorem (each with a `_left` and a `_right` form):

- `insert_fixup`, `pp != &mHead`: under a red parent there is a grandparent
  (`hpha_grandparent_not_sentinel`);
- `erase_fixup`, `w != &mHead`, at all three sites: the sibling is never the sentinel at the loop
  top (`hpha_sibling_not_sentinel`), after the first case's block
  (`hpha_sibling_after_case1_not_sentinel`, and the loop top's theorem when the case did not
  run) and after the third (`hpha_sibling_after_case3_not_sentinel`);
- `erase_fixup`: a red sibling has black children (`hpha_red_sibling_children_black`), and before
  the fourth case the far child is red (`hpha_far_child_red`).

**The pointer layer** (`Oris/RB/Heap/`; design note: [`heap-layer.md`](heap-layer.md)).
The Rust's pointer code, transcribed write by write onto a model heap, performs the zipper steps
above. Each theorem takes a heap that represents a zipper state (`Located`: a subtree at a path),
and nothing more unless stated:

- `rotateAt_refines_left`, `rotateAt_refines_right`: `NodeBase::rotate` performs the zipper
  rotation.
- `attachTo_refines`: `attach_to` fills an empty hole with a red leaf (the node a real address
  off the path).
- `substituteWith_refines_left` and `_right`: `substitute_with` splices out a node with at most
  one child, and the child's `parent` word names the slot, the sentinel's scratch fields included.
- `switchWith_refines`: `switch_with` puts another address at a node's tree position, with the
  same subtrees and colour (the address outside the tree and its path).
- `insertFixupLoop_refines`, `insertFixup_refines`: `insert_fixup` performs `insFix`, the same
  tree and the same rotation count, from any located real node in a tree with a black root;
  `insertFixup_refines_depth`: fuel at least the tree's depth suffices.
- `eraseFixupLoop_refines`, `eraseFixupHpha_refines`: `erase_fixup`, in HPHA's reading (the root
  re-read), performs `delFix`, the same tree and the same rotation count, from any located
  subtree (the hole possibly empty: then the sentinel's scratch `parent` and side must name the
  slot) from which `delFix` never reaches its nil-sibling departure (`DelFixClean`, which
  `delFixClean_of_balanced` derives on a valid tree); `eraseFixupHpha_refines_depth`: fuel at
  least the tree's depth plus one suffices.
- `eraseFixup_cached_eq`: the Rust's `erase_fixup`, which reads the root once, and HPHA's, which
  re-reads it, return the same heap and the same rotation count on those inputs, in a tree with a
  black root (on a red root they can differ); hence `eraseFixup_refines` and
  `eraseFixup_refines_depth`, the two theorems above for the Rust's reading. Each hypothesis is
  needed: `eraseFixup_cached_eq_needs_delFixClean`, `_needs_hole` and `_needs_blackRoot` exhibit
  heaps on which the two readings differ without it.
- `insertDescent_refines`, `successorDescent_refines`: the counted operations' descents perform
  `zoom` and `leftmost`; fuel at least the depth of the subtree walked plus one suffices.
- `insertCounted_refines`: `insert_counted` performs `Oris.RB.insert` (the same kind, rotation
  count and tree), inserting a real address not in the tree into a tree with a black root, with
  fuel at least its depth plus one; in the `Chain` branch the tree is unchanged.
- `eraseCounted_refines`: `erase_counted`'s `Node` branch, at a located node that is not chained
  (`!chained h node`), performs `eraseAt` at the node's location, given a black root and
  `EraseAtClean` (`DelFixClean` at the hole `eraseAt` hands `delFix`), with fuel at least the
  tree's depth. It takes no hole-invariant hypothesis: its proof establishes the invariant
  `erase_fixup` needs from `substitute_with`'s and `switch_with`'s writes. Each hypothesis about
  the starting state is needed: `insertCounted_refines_needs_blackRoot`,
  `eraseCounted_refines_needs_blackRoot`, `_needs_notChained` and `_needs_eraseAtClean` exhibit
  heaps on which the conclusion fails without it.
- `Groups`, `Stored`: the equal-key chains. Each attached node heads a ring, along `next` and
  back along `prev`, through the other members of its group, which are not attached, are real
  addresses, and belong to one group; the multi-tree stores the attached nodes and the members.
  One theorem per branch of the counted operations gives the new tree, groups and stored set:
  `eraseCounted_link` (a member is unlinked; the tree is unchanged), `eraseCounted_promote` (an
  attached node with members hands its position to the first; needs `head ≠ null`),
  `eraseCounted_node` (an attached node alone in its group, so not chained: `eraseCounted_refines`,
  the other groups kept) and `insertCounted_groups` (in the `Chain` branch, the node joins, last,
  the group of an attached node whose key compares equal; in the `Node` branch, it is attached
  alone).
  The erased node leaves the stored set, the inserted one joins it, and nothing else changes.
  `Keyed`: the members compare equal to their attached node, which every branch keeps; so the
  member `Promote` puts in place compares equal to the erased node. The groups survive the `Node`
  branches because the fix-ups write no chain link and no record outside the tree and the
  sentinel (`Footprint`; the `_frame` cores of the fix-up and counted theorems). Each
  hypothesis about the starting state is needed: `eraseCounted_promote_needs_headNotNull`,
  `eraseCounted_node_needs_alone`, `_needs_eraseAtClean`, `_needs_blackRoot`, and
  `insertCounted_groups_needs_blackRoot`.
- `insertCounted_spec`, `eraseCounted_spec`, `eraseCounted_promote_spec`: the transfer
  theorems, `insert_spec` and `eraseAt_spec` for the pointer code. On a heap representing an
  ordered, valid red-black tree with a black root, `insert_counted` leaves the tree unchanged
  with no rotation (`Chain`, an element's key comparing equal to the node's) or returns a heap
  representing a tree with the same elements, in the same order, as the library's verified
  `RBNode.insert`, ordered and valid, after at most two rotations (`Node`); `erase_counted`'s
  `Node` branch, at a located node that is not chained, returns one representing a tree with
  the old elements but the node, in order, ordered and valid, after at most three rotations; its
  `Promote` branch, given groups that keep the keys, one with the member in the node's place,
  ordered and valid with the same black height, with no rotation. The `Link` branch leaves the
  tree as it is (`eraseCounted_link`), so every branch keeps the tree ordered and valid, under
  each theorem's hypotheses; `Tree.located_of_mem` locates any attached node for an erase. Step
  4a's hypotheses about the tree follow from validity by `Fixup.lean`'s `red?_of_balanced` and
  `eraseAtClean_of_balanced`, and the erase rests on `eraseAt_spec_fill`, `eraseAt_spec` at a
  node's location (`Fixup.lean`; it needs the tree ordered and valid:
  `eraseAt_spec_fill_needs_ordered`, `_needs_balanced`). Each hypothesis about the starting state
  is needed: `insertCounted_spec_needs_ordered`, `_needs_balanced`,
  `eraseCounted_spec_needs_ordered`, `_needs_balanced`, `_needs_notChained`, and
  `eraseCounted_promote_spec_needs_keyed`, `_needs_headNotNull`, `_needs_ordered`,
  `_needs_balanced`.

**The memory layer's list** (`Oris/Mem/Ring.lean`; step 3a of `memory-layer.md`), over any
memory with the laws:

- `pushBack_spec`: `push_back` adds a node at the end of the list. From the list's state through
  `xs` (`ListRing`: a fresh sentinel with no element, or a ring of two-word links through `xs`,
  the elements arena addresses whose words do not overlap), for an arena address apart from
  every element, the state through `xs ++ [node]`.
- `unlinkNode_spec`: `unlink_node` takes a node out: from the state through `l₁ ++ node :: l₂`,
  the state through `l₁ ++ l₂`.
- `pushBack_frame`, `unlinkNode_frame`: every word but the ones written reads as before. Each
  hypothesis about the starting state has a `_needs_` theorem.

**The memory layer's arenas** (`Oris/Mem/Tiled.lean`, `Oris/Mem/Layout.lean`; step 3b of
`memory-layer.md`), over any memory with the laws. `Tiled m base len xs`: the arena from
`base` to `base + len` is a front fence, the real blocks `xs` end to end, and a back fence, each
header's `next` the following one and its `prev` the one before, as `add_block` lays an arena
out; the list is determined by the memory (`Tiled.unique`).

- `splitBlock_tiled`: `split_block` cuts a block in two, `l ++ b :: r` becoming `l ++ b :: (b +
  16 + n) :: r`, for a size of at least 48 bytes that its contract allows.
- `shiftBlock_tiled`: `shift_block` moves a block's header up, its first bytes joining the block
  before; `unlink_tiled`: `BlockHeader::unlink` (`merge`) removes a block, with no other
  condition.
- Beneath them `linkAfter_tiled`, `setUsed_tiled` and `setUnused_tiled`, the blocks' sizes and
  flags afterwards, and the model's functions running to those memories. Each condition has a
  `_needs_` theorem: without it, no list tiles the arena afterwards.
- `Oris.Mem.addBlock_spec`: `add_block` lays out an arena over whatever its memory held, with
  one real block, unused, for a size of at least 96 bytes, a multiple of 16 (`grow` passes whole
  pages).
- Over every arena at once. `Layout m as`: each arena of the list `as` is tiled, on whole pages,
  and no two overlap. `split_layout`, `shift_layout` and `merge_layout`, on the model's
  functions: the run succeeds, edits one arena's block list, logs its event and changes no word
  outside that arena; `setUsed_layout` and `setUnused_layout` edit no list.
- `grow_spec`: given an answer of `os::map` on a page other than the first, ending below `2^63`
  and disjoint from every arena (assumed of the operating system), `grow` adds that arena to the
  layout and its bytes to `allocated_bytes`, which stays the sum of the arenas' lengths
  (`Counted`), and returns an unused block that holds the size asked for.
- The conditions that the conclusion does not state again have `_needs_` theorems
  (`addBlock_spec_needs_min`, `_needs_multiple`, `grow_spec_needs_size`, `_needs_disjoint`,
  `split_layout_needs_disjoint`, `shift_layout_needs_disjoint`); `memory-layer.md` §13
  lists the others.

**The memory layer's free tree** (`Oris/Mem/WriteBack.lean`, `Oris/Mem/FreeTree.lean`; step 4a of
`memory-layer.md`), over any memory with the laws. `FreeTree m t g L`: the memory holds, at
the sentinel, an ordered and valid red-black tree with equal-size chains whose nodes are exactly
`L`, each keyed by the size in the header before it, at least 48 bytes apart.

- `treeInsert_spec`: `insert_counted` adds a node clear of the others: from the free tree of `L`,
  that of `node :: L`, with at most two rotations, none when the node is chained.
- `treeErase_spec`: `erase_counted` removes an indexed node: from the free tree of `L`, that of
  `L.erase node`, with at most three rotations, none when the node had companions of its size.
- Both change no word outside the records of the sentinel and those nodes. `FreeTree.frame`: the
  free tree depends on those records and the nodes' sizes only.
- They rest on the heap layer, run on a view of the memory and written back. That the writing
  back is faithful is proven (`writeBack_readsBack`, `insertWritesWithin`, `eraseWritesWithin`).
- Each hypothesis of the two specs about the starting state has a `_needs_` theorem, and so do
  the sizes in `FreeTree.frame` and the two conditions of `writeBack_readsBack`.

**The memory layer's free blocks** (`Oris/Mem/Stores.lean`, `Oris/Mem/Coalesce.lean`; step 4b of
`memory-layer.md`), over any memory with the laws. `Inv s as xs hand` joins the layout, the
byte counter, the free tree and the list on their one memory, and adds: every free block is in
exactly one place, the cached block, the tree (above 256 bytes), the list (up to 256), or *in
hand*, held by the running operation; and no two neighbours are both free unless one is in hand.

- `inv_empty`: `Tree::new()` satisfies it, with nothing in hand.
- `attach_spec`: `attach` caches a block that was in hand, and moves the one cached so far to the
  tree or the list. `detach_spec`: `detach` takes a block out of the store it is in. Both change no
  header, and no word of the payload of a block that was in no store.
- `coalesceBlock_spec`: `coalesce_block` replaces a block in hand and its free neighbours by one
  free block, whose neighbours are used. Every used block survives, with its size and its payload.
- Each needs the block where it says it is (`attach_spec_needs_hand`, `detach_spec_needs_stored`,
  `coalesceBlock_spec_needs_stored`).

**The memory layer's best-fit searches** (`Oris/RB/Heap/Search.lean`, `Oris/Mem/Search.lean`;
step 5 of `memory-layer.md`).

- On any multi-tree, `lowerBound_spec` and `upperBound_spec`: `lower_bound` and `upper_bound`
  return the first node whose key is not below the one searched for, or is above it. `succ_spec`:
  `succ` returns the next node in order, the other members of a group before the tree's next node.
  `minOrMax_spec`: `min_or_max`, to the left from the root, returns the first node.
  `pred_of_smallest_diverges`: on a tree of one node, `pred_or_succ` to the left does not end,
  whatever the fuel (`../../docs/errata/README.md`, E14; nothing in `orisnik` calls it that way).
- `extract_spec`: from the invariant, `extract(size)` returns the cached block if it fits,
  otherwise a block of the smallest fitting size in the tree, now in hand; or `None`, and then no
  block of the cache or the tree fits. `extractAligned_spec`: the same for `extract_aligned`, where
  a block fits if `size` bytes remain after the padding that aligns its payload. Both keep the
  invariant, every header, and the payload of every block that was in no store.
- Neither looks at the list of small blocks, so `None` says nothing of blocks up to 256 bytes.
- The bounds need the tree ordered and each group to share one key, `succ` a sentinel that is not
  null, both `extract`s the invariant, and `extract_aligned` its caller's guard and an alignment
  that is not 0: each has a `_needs_` theorem.

**Every run of the operations and of the program's writes** (`Oris/Mem/Edit.lean`,
`Oris/Mem/Ops.lean`, `Oris/Mem/Realloc.lean`, `Oris/Mem/Purge.lean`, `Oris/Mem/Run.lean`,
`Oris/Mem/Router.lean`; steps 6 and 7 of `memory-layer.md`), on the large-allocation path
(`tree.rs`), over any memory with the laws.

- `alloc_spec`, `allocAligned_spec`: from the invariant, each returns the payload of a block that
  was not in use, of at least the size asked for, aligned (for an alignment that is a power of
  two); or `None`, and then the request is too large, or nothing in the cache or the tree fits and
  the OS refused. `free_spec`: `free` puts the block, joined with its free neighbours, in the
  cache. Each keeps the invariant and the data of every other live allocation.
- `realloc_spec`, `reallocAligned_spec`: each returns a payload, the old one or a new one, of at
  least the size asked for, that holds the old data as far as the old block and the request go; or
  `None`, with the old allocation as it was, and then the request is too large, or the OS refused
  and neither the block with its free neighbours nor the cache nor the tree could serve it. An
  aligned payload stays aligned, for a power of two. `resize_spec`: `resize` never moves the
  payload, keeps what is still in it, and returns its block's size.
- `purge_spec`: from the invariant, `purge` gives back to the OS arenas that are one free block,
  each once, and no other, with every allocation and its data kept. Where every arena's first block
  is near its base, as in every run, it leaves no such arena: its size filter skips none, for any
  alignment ever asked for. `purgeWith_spec`: all of it holds whatever the words of an arena become
  once it is unmapped, and `purge` writes none of them afterwards.
- `run_good`: from an empty `Tree`, take any sequence of these operations and of writes in which
  `free`, `realloc`, `realloc_aligned` and `resize` get live pointers, no alignment is 0, every
  write is of a word inside a live allocation, and the OS answers with fresh, page-aligned regions
  below `2^63`. Then no operation gets stuck, the invariant holds at the end, and every word the
  program wrote in an allocation still live is there, wherever reallocations have moved it. Between
  any two operations, any word outside the mapped regions may change, but the tree's own sentinels.
- `reallocAligned_only`: `Orisnik::realloc_aligned` calls `Tree::realloc_aligned` only with a
  pointer that the alignment divides, which that function's contract asks.
  `Orisnik.reallocAligned_spec`: given any live pointer of the tree, aligned or not, what it gets
  from the tree is aligned and holds the old allocation's bytes, as far as the old block and the
  request go.
- `Good.apart`: live allocations never overlap. `Good.no_leak`: once everything is freed, each
  arena is one free block. `Good.purge`: after `purge`, each region still mapped holds a live
  allocation; `Good.purge_all`: once everything is freed, it leaves nothing mapped.
- These contracts are needed (but for the page alignment and the bound, which the invariant states
  again), each shown by a run from an empty `Tree` that breaks only that one: `run_good_needs_live`
  (freeing twice), `run_good_needs_live_realloc` and `run_good_needs_live_resize` (through a freed
  pointer), `run_good_needs_inside` (writing through one), `run_good_needs_word` (a write at an
  address that is not a word's, which a move would lose), `run_good_needs_nonzero`,
  `run_good_needs_answer` (the OS answers the same region twice) and `run_good_needs_unmapped`
  (something else writes in a mapped region). `purge_spec_needs_fronts`: a first block 64 bytes
  after its arena's base would make `purge` skip an idle arena.

**The model agrees with the Rust code.** `rbtree.rs`'s ignored test
`print_lean_model_cross_check_trace` runs 20,000 inserts and erases and prints, after each, the
rotation count and kind, the whole tree of keys with every node's colour, the whole tree again
by node with every node's `parent` word and equal-key chain, and the sentinel's scratch
`parent` word, right child link and neighbour links. Keys repeat, so equal-key chains form (2,770
chained inserts, 1,554 `Link` and 1,188 `Promote` erases), and the tree's size goes through
phases that drain it to empty 75 times, so the fix-ups also run at the root (82 erases rotate at
the root; every rotation count from 0 to 3 occurs). A chain member not attached to the tree
appears only by id, in its group's chain: its children, side and colour, which `link_into_chain`
writes and `switch_with` overwrites before any read, are checked by reading the model only.
`lake exe xcheck` replays the same operations through two Lean models and fails on any
difference:

- the zipper model the theorems are about (`Oris/RB/Fixup.lean`), against the tree of keys;
- the heap model (`Oris/RB/Heap/Model.lean`), which runs the Rust's pointer code write by write
  on a model heap, against the whole line.

It also fails if the trace is truncated (it ends with an `XC-END` line giving its counts), or if
it stops exercising an operation kind, a rotation count, an emptied tree or a rotation at the
root (an erase of a node other than the root that changes the root: erasing the root itself
changes it without any rotation, so it does not count). Both models agree with the Rust on all
20,000 lines. (Until step 4c it also ran `erase_fixup` with HPHA's reading of the root on every
erase and required the same heap; `eraseCounted_spec` now covers that call, from an ordered,
valid tree.)
`xcheck` was checked to fail on a flipped side bit, a changed chain member or a changed sentinel
field in the trace (its right link included); on a truncated trace, a stale `XC-END` line, lines
after it, a trace missing a rotation count or never emptying the tree, and empty input; and,
injected into the heap model, on a black new node in `attach_to` and a chain link written the
wrong way in `link_into_chain`. (A wrong side bit in `rotateAt` no longer builds at all:
`rotateAt_refines_left` fails.) The run takes about 15 seconds after building.
