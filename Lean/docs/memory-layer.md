# Design note — the memory layer (`tree.rs`'s invariants)

*Status: complete, 2027-01-01 (agreed 2026-12-22, proposed 2026-12-21). §6's questions are settled;
§7 records the decisions. Steps 1, 2a, 2b and 3 done (2a 2026-12-22, 2b 2026-12-29, 3a and 3b-i
2026-12-31, 3b-ii 2027-01-01; §9 to §13, as built), step 4 (4a and 4b, 2027-01-01; §14 and §15),
step 5 (2027-01-01; §16), step 6 (6a and 6b, 2027-01-01; §17 and §18) and step 7 (2027-01-01; §19).*

*Numbering.* As in `heap-layer.md`: "step N" is a row of §5's plan, and "§4, theorem N" an item
of §4's list. A step of the heap layer is always called "the heap layer's step N".

The heap layer proves that `rbtree.rs`'s pointer code keeps a tree of free nodes ordered and
valid. It takes the nodes as given: where they live, what their keys mean and who calls
`insert_counted` and `erase_counted` are `tree.rs`'s business, and `README.md` lists them as not
yet proven. This layer proves `tree.rs` itself, the large-allocation path. It covers how blocks
are laid out in an arena, how they are split, shifted and coalesced, the three stores of free
blocks, the best-fit searches, and the public operations built from them. Its headline theorem
is an induction: from an empty `Tree`, every sequence of calls that meets the operations'
contracts keeps the whole state valid (`run_good`, steps 6 and 7). Alongside it
come the guarantees a program built on Oris needs: `tree.rs` never writes into a live allocation,
and a program that writes only inside its allocations never disturbs it (§4, theorem 8).

## 1. What the Rust does that the model must capture

From `Rust/src/tree.rs`, `block.rs` and `list.rs`. Both ports use the same block layout, and the
cross-port invariant freezes it. As for the heap layer, the proofs are about the Rust's code.

- **A block header is two words** (`BlockHeader`): `prev`, the physically previous block's
  header, and `size_and_flags`. Bit 0 of that word is `used` (`BL_USED`), bit 1 is reserved, and
  bits 2 and up (`SIZE_MASK`) are the payload size. A block's next neighbour is not stored:
  `next(bl) = bl + 16 + size(bl)`. `set_next` writes the size so that this sum lands on its
  argument.
- **An arena** (`add_block`, from `grow`) is one OS mapping of `round_up(size + 48, PAGE_SIZE)`
  bytes:
  - a front fence at the base: `prev` null, size 0, used;
  - one free block, whose header is at base + 16 and whose payload runs to the end fence;
  - an end fence 16 bytes before the end: size 0, used.

  Fences are always `used`, so coalescing never crosses them.
- **Every size is a multiple of 16, and a real block's is at least 48.** `normalize_size` gives
  a request at least 40 bytes (`MIN_BLOCK_SIZE`, `size_of::<FreeNode>()`), rounded up to a
  multiple of 16 (`Arith.lean`). A split leaves a remainder only when at least 56 bytes are left
  over (`SPLIT_REMAINDER_MIN`: a header plus a `FreeNode`), and every split point and gap is a
  multiple of 16. That this keeps every block's size a multiple of 16 and at least 48 is part of
  §4, theorems 1 and 2.
- **An indexed free block's payload holds its index entry.** That covers every free block except
  the cached one and a block an operation has just detached. A block bigger than 256 bytes
  (`MAX_SMALL_ALLOCATION`) holds a `FreeNode`, the heap layer's five-word node, at `mem(bl) = bl +
  16`. A smaller one holds a `SmallFreeNode`, a two-word `ListLink`. **The red-black tree's nodes
  and the block headers therefore share one memory.**
  - A node's key, its block's size, is read through the header 16 bytes before it
    (`FreeNode::cmp`).
  - `split_block` writes a new header inside a payload that may just have held a `FreeNode`.
  - A merged block's header becomes dead bytes of its neighbour's payload.
  - **An indexed block's `prev` word is written while it is still indexed.** `split` on a used
    block writes the `prev` of the block after it (`link_after`), which can be indexed until
    `coalesce_block` detaches it (`realloc`, `realloc_aligned` and `resize` shrinking in place).
    `merge` writes the `prev` of the next block before `detach(next)` (`realloc`'s and
    `realloc_aligned`'s growth into the previous block). Its size word is never written while
    it is indexed.
- **Three stores of free blocks** (`Tree`'s doc states the invariant): the single most recently
  freed block (`mr_free_block`), the tree (size > 256), and the list (size ≤ 256). Every free
  real block is in exactly one of them.
  - `attach(bl)` moves the cached block to the tree or the list and caches `bl`.
  - `detach(bl)` clears the cache if `bl` is the cached block, and erases it from the tree or the
    list otherwise.

  These are the only crossing points.
- **No two physical neighbours are both free.**
  - A block that is freed, or split off a used block, goes through `coalesce_block`, which
    absorbs a free next neighbour first, then merges into a free previous one.
  - A remainder or alignment padding split off a free block that was just extracted is attached
    directly (`alloc`, `alloc_aligned`, and the in-place growths of `realloc`, `realloc_aligned`
    and `resize`), relying on its neighbours being used.

  §4, theorem 5 must cover both kinds of path.
- **`shift_block` moves a header forward by an alignment gap of 16, 32 or 48 bytes.** It is used
  when the gap is too small to split off. The gap joins the previous block's payload, and that
  block can be the front fence: in record #0 of `examples/traces/handwritten/alloc-aligned.record`
  the fence grows to 32 bytes (`shift m0+0x10 32`).
- **The searches.**
  - `extract(size)` tries the cached block first. It then takes `lower_bound(size)`'s chain
    neighbour (`rbtree::next`), a duplicate when the size has several, so the erase usually takes
    the `Link` branch, without rotating.
  - `extract_aligned(size, alignment)` tries the cached block first too. It then walks the tree
    from `lower_bound(size)` to `upper_bound(size + alignment)` with `succ`, which walks a group's
    duplicates before moving on, and stops at the first block whose size covers `size` plus its
    own alignment offset. When none does, it takes the chain neighbour of the upper bound, which
    always fits, or returns `None` if there is no upper bound.
  - The list is never searched. Its blocks return to use only by merging into a neighbour
    (`coalesce_block`, or the in-place growths of `realloc`, `realloc_aligned` and `resize`).
- **`purge`** walks the tree from `lower_bound(min_purgeable)` with `succ`, reading each
  successor *before* `purge_block` erases the current node, and unmaps every free block that is a
  whole arena (`whole_arena`).
- **The public operations** (`alloc`, `alloc_aligned`, `realloc`, `realloc_aligned`, `resize`,
  `free`) are built from the above.
  - `realloc` and `realloc_aligned` grow in place into a free next neighbour, or into a free
    previous one (moving the data), before falling back to allocate, copy and free. They return
    `None`, changing nothing the caller can see, when the request is too large or the OS refuses.
  - `resize` never moves the block. It returns the block's resulting size, which is below the
    request when it could not grow.
- **Who calls.** A Rust program reaches these operations through `GlobalAlloc`
  (`global_alloc.rs`), which calls `Orisnik`'s methods; `orisnik.rs` then routes each call to
  the bucket path or the tree:
  - `GlobalAlloc::alloc` calls `Orisnik::alloc` for an alignment of 8 or less, and
    `Orisnik::alloc_aligned` otherwise;
  - `dealloc` calls `Orisnik::free`, ignoring the layout;
  - `realloc` calls `Orisnik::realloc` or `Orisnik::realloc_aligned` by the same rule, and
    returns null, freeing nothing, for a new size of 0;
  - `alloc_zeroed` calls `Orisnik::calloc`, or `Orisnik::alloc_aligned` and then writes the zeros
    itself.

  A planner is the brief's canonical caller. A Rust implementation of PWEAK (Jacopin & Puget,
  1990), already measured with `orisnik` as its global allocator, searches depth first: each
  branch clones the partial order, and the branch's changes are undone when it returns. So frees
  come last in, first out, each followed by allocations of the same sizes, which the cached block
  and coalescing serve, and a growing vector reallocates into the next block when that block is
  free. Most of a planner's allocations are small and take the bucket path (`BRIEF.md`); its
  large ones reach the tree. The program writes its data into its payloads, in the same memory as
  the headers that bound them.
- **Every state transition emits a `letopis` event** (`chronicle!`): `map t`, `unmap`, `split`,
  `shift`, `merge`, `tree+`/`tree-` (with the branch and the rotation count), `list+`/`list-` and
  `mr`. `examples/traces/EVENTS.md` lists where each one is emitted.

## 2. Modelling decisions (agreed, §7)

| Question | Proposal | Why |
|---|---|---|
| Memory | **One word-addressed memory**, `Mem := Addr → Word` (since step 2b one instance of `WordMem`, the model generic over the memory's representation; §10), holding headers, list links and tree nodes alike (§6, question 1) | §1: the tree's nodes live in block payloads, and a header write can land where a node was. The heap layer's `Heap := Addr → NodeRec` cannot express two objects overlapping, so on its own it cannot show that no write lands on a live one. |
| The tree inside it | A view `nodes : Mem → Heap`, reading the five words at an address (the tagged `parent` word decoded as `tag.rs`'s `TaggedPtr` does). A tree operation is the heap layer's function run on the view and written back where it wrote. | The heap layer's theorems then apply to the view. **Two obligations are new** (step 2a states them, step 4a proves them, §14): a write set for each counted operation, which is the sentinel, the tree, the groups and the inserted node (`insertWritesWithin`, `eraseWritesWithin`); and that write-back and view commute when node records do not overlap (`writeBack_readsBack`). Records 8 bytes apart share words, so the nodes must be at least 40 bytes apart and apart from the sentinel, and 48 so that no record covers another node's size. |
| Addresses and words | `Addr := Nat` with 0 as null, as in the heap layer; words are `BitVec 64`. Each `usize` sum on a size or an address is shown not to wrap (`CONVENTIONS.md` § *Machine arithmetic*), from bounds kept in the invariant. | The heap layer's addresses are `Nat`. The header word is bit-masked (`& SIZE_MASK`, `\| BL_USED`), so it is transcribed on `BitVec`, as `Arith.lean` does. "Every arena below `2^64`" is not enough: `align_up` on an address adds `alignment - 1`, which can reach `2^63` (the `MAX_ALLOCATION` bound does not limit it; `Arith.lean`'s `alignUp_needs_addrBound`), so arenas must lie below `2^63` (§6, question 5). |
| The sentinels | The tree's and the list's sentinels get fixed addresses outside every arena, standing for the `Tree` object | In the Rust they live inside `Tree` (`rbtree.rs`, "Sentinel design"; `IntrusiveList`), never in an arena. |
| The OS | `os::map` is an input to each operation: the base it returns, page-aligned and disjoint from every arena, or `None` | The theorems hold for any such answer. The replay (§6, question 2) supplies its own. |
| Rust functions | One Lean function per Rust function, one memory write per Rust write, in the Rust's order, each `chronicle!` an event appended to a log | `CONVENTIONS.md`, transcription rule 2. The log is what the replay compares. |
| Loops | Explicit fuel, as in the heap layer, for the searches' descents and walks (`lower_bound`, `upper_bound`, `succ`, `extract_aligned`, `purge`) | Keeps the model executable, for the replay. |
| Payload words | **Modelled**: they are words of `Mem` like any other (§6, question 3). The program's write is a model operation, `write a w`, allowed at a word of a live payload. `realloc`'s and `realloc_aligned`'s copies are word copies: overlapping (`copy_from`) when growing into the previous block, disjoint (`copy_from_nonoverlapping`) in the fallback. The zeroing done by `calloc` and by `alloc_zeroed` is modelled as the program's writes. The overlapping copy is a memmove (`ptr::copy`): its destination is at or below its source, so a copy word by word in ascending order is exact. | §4, theorem 8 is about these words. A payload starts on a multiple of 16 and its size is one, so a byte the program writes lies in a word inside the payload, and a copy of `bl_size` bytes is a copy of whole words. With the copies modelled, that `realloc` keeps the data comes with no further model. |

## 3. The invariant

The relation says when a memory *is* a valid `Tree` state. A sketch, to be fixed at steps 3b and 4
(the list's part is `Mem/Ring.lean`'s `ListRing`, step 3a; one arena's tiling, with the `aligned`
part, is `Mem/Tiled.lean`'s `Tiled`, step 3b-i; `arenas`, `disjoint` and `bytes` over every arena
are `Mem/Layout.lean`'s `Layout` and `Counted`, step 3b-ii; the tree's part is
`Mem/FreeTree.lean`'s `FreeTree`, step 4a; the whole is `Mem/Stores.lean`'s `Inv`, step 4b).
Between the steps of an operation, `stores` and `coalesced` leave out the free blocks the
operation holds, which are in no store (§15):

```lean
-- Sketch, not compiled.
structure Inv (m : Mem) (s : TreeState) : Prop where
  arenas   : ∀ a ∈ s.arenas, Tiled m a          -- fence, blocks end to end, fence; prev links
  aligned  : every header address and size is a multiple of 16; real sizes ≥ 48
  disjoint : the arenas are pairwise disjoint, within the address bound, apart from the sentinels
  stores   : every free real block is in exactly one of mr / tree / list, by its size
  tree     : Heap.Tree (nodes m) head t ∧ Ordered t ∧ Balanced t ∧ Groups … g ∧ Keyed …
             -- t's addresses and the members of its groups g are exactly mem(bl)
             -- for the tree's blocks
  list     : the list ring holds exactly the list's blocks
  coalesced: no two physically adjacent blocks are both free
  bytes    : allocated_bytes = Σ arena sizes
```

- **Keys are block sizes**, `key a = size(m, a - 16)`. The heap layer takes a fixed key function.
  An indexed block's size word is never written while it is indexed (§1; its `prev` word can
  be), and keys read only the size, so the keys are fixed between two tree operations. This is
  what turns the heap layer's trust-base assumption, that `FreeNode`'s comparison is a lawful
  total order, into a theorem: it compares two `usize` sizes.
- **Live objects do not overlap**: headers, used payloads, tree nodes and list links. Every write
  of the model is shown to land inside a dead region or an object it owns, with one exception,
  the `prev` word of an indexed block's header (§1), which no index entry overlaps. With one
  memory, this is part of what keeping `Inv` means, not an extra hypothesis.

## 4. The theorems, in order

Each theorem uses the ones before it; the steps of §5 that prove them are in brackets.

1. ✅ **The size arithmetic** [step 1]. The tree path's part of what `Arith.lean` lists as not
   modelled yet:
   - the split threshold (`SPLIT_REMAINDER_MIN`) and `split`'s `size + size_of::<BlockHeader>()`;
   - the alignment offsets of `extract_aligned`, `alloc_aligned` and `realloc_aligned`: below the
     alignment, a multiple of 16, and fitting when `size + offset` does;
   - `realloc`'s, `realloc_aligned`'s and `resize`'s neighbour sums (`bl_size + next_size`,
     `bl_size + prev_size + next_size`, plus the offset and a header);
   - `purge`'s `mem_end - mem_start` (`whole_arena`);
   - `align.rs`'s `align_up`, which is `round_up` on an address;
   - `tree.rs`'s `allocated_bytes` counter never wrapping.

   Added to that list: `shift`'s gap is 16, 32 or 48.

   As built (`Arith.lean`, section "The tree path"), each sum stated on the block positions it
   reads, with the hypothesis that the last block ends below `2^64`:
   - the header word: `set_size`, `set_used` and `set_unused` keep the other field
     (`hdr_fields`);
   - every pointer offset of `tree.rs` and `block.rs`: `mem`, `next` and `set_next`
     (`blockNext_toNat`, `setNextSize_toNat`); `split_block`'s point and remainder, at least 40
     bytes (`split_spec`, `splitTest_toNat`); `unlink`'s merged size (`merge_spec`);
     `shift_block`'s moved boundary (`shift_spec`), and its gap of 16, 32 or 48
     (`alignedShift_spec`); `add_block`'s fences and free block (`addBlock_spec`); the header
     back from a payload (`headerOf_blockMem`); `thread_slot` (`threadSlot_spec`); and
     `whole_arena`'s, below;
   - the alignment offset: below the alignment and landing on a multiple of it at any address
     (`alignmentOffs_spec`), a multiple of 16 for a `mem` that is one (`alignmentOffs_mod16`);
     `align_up`'s address not wrapping, from the address bound `mem < 2^63`
     (`alignUp_spec`, which `alignUp_needs_addrBound` shows needs it); `size + offset` not
     overflowing past `alloc_aligned`'s guard, with every block bigger than `size + alignment`
     fitting (`alignedFit`); the padding split (`alignedSplit_spec`, which needs the size to be
     at least 40: `alignedSplit_needs_minBlock`);
   - `realloc`'s and `realloc_aligned`'s neighbour sums (`reallocSums_spec`) and `resize`'s
     (`resizeSum_toNat`); and decision 1's no-clobber argument: growing into the previous block
     puts the new payload strictly below the old one (`prevMove_below`), which needs the failed
     test of the next block alone (`prevMove_below_needs_nextShort`);
   - `whole_arena`'s span, `48 + f + bs` (`wholeArena_spec`), and `min_purgeable = 65448`
     (`minPurgeable_toNat`);
   - the `allocated_bytes` counters (`allocated_map`, `allocated_unmap`), over a ghost list of
     the mapped regions: pairwise disjoint regions below `2^63` add up to at most `2^63`
     (`totalSize_le`), so the counter never wraps; `allocated_map_needs_disjoint` shows the
     disjointness is needed. The same theorems cover `bucket.rs`'s page counter.

   `align_up` is `alignUp`, `round_up` on the address. A pointer offset (`byte_add`) is an
   addition on the address, shown not to overflow.
2. ✅ **The block primitives** [step 3b]. `split_block`, `shift_block`, `BlockHeader::unlink`
   (`merge`), `link_after` and `add_block` keep each arena tiled. Each one turns the arena's block
   list into the expected one: a block cut in two, a boundary moved, two blocks joined, a fresh
   arena of one free block.

   As built, step 3b-i (`Mem/Tiled.lean`, over any memory with the laws):
   `Tiled m base len xs`, the arena from `base` to `base + len` tiled as the primitives keep it,
   its real blocks `xs` (§12). `splitBlock_tiled`: from `l ++ b :: r`, for a size `n` of at least
   48 bytes that `split_block`'s contract allows, `l ++ b :: (b + 16 + n) :: r`.
   `shiftBlock_tiled`: from `l ++ b :: r`, for an offset both call sites allow, `l ++ (b + offs)
   :: r`. `unlink_tiled`: from `l ++ t :: r`, `l ++ r`, with no other condition. Beneath them,
   `linkAfter_tiled`, `setUsed_tiled` and `setUnused_tiled`; what each leaves in the blocks it
   touches (`splitBlock_reads`, `shiftBlock_reads`, `unlink_pred`); the model's `splitBlock`,
   `shiftBlock`, `split`, `shift` and `merge` run to those memories (`splitBlock_run` and the
   others). Each condition of these theorems is needed (`splitBlock_tiled_needs_room` and twelve
   others): without it, no list tiles the arena afterwards.

   As built, step 3b-ii: `addBlock_spec` (`Mem/Tiled.lean`): over any prior contents, `add_block`
   leaves an arena of 96 bytes or more, a multiple of 16, tiled with one real block, unused, and
   returns its header. Over every arena at once (`Mem/Layout.lean`, `Layout`): `split_layout`,
   `shift_layout` and `merge_layout` edit one arena's list and leave every word outside it alone
   (`setUsed_layout` and `setUnused_layout` edit none), and `grow_spec` adds an arena, its bytes
   joining the counter (`Counted`). §13 lists the `_needs_` theorems and the conditions without
   one.
3. ✅ **The list** [step 3a]. `list.rs`'s `ListLink::link_before` and `ListLink::unlink`, under
   `push_back` and `unlink_node`, keep a ring of links whose elements are the expected list. It is
   the two-word counterpart of the heap layer's chains (the heap layer's step 4b).

   As built (`Mem/Ring.lean`, over any memory with the laws): `ListRing m xs`, the list's state,
   is the sentinel fresh (its `prev` null, as `Tree::new` leaves it) with no element, or a ring from
   the sentinel through `xs` and back (`Ring`, on `RingLinked`, `Linked`'s counterpart on link
   words), the elements pairwise apart (their two words do not overlap: `LinkApart`) and arena
   addresses. `pushBack_spec`: from `ListRing m xs`, for an arena address apart from every
   element, `ListRing (pushBack m node) (xs ++ [node])`. `unlinkNode_spec`: from `ListRing m
   (l₁ ++ node :: l₂)`, `ListRing (unlinkNode m node) (l₁ ++ l₂)`. Beneath them,
   `linkBefore_ring`, `linkUnlink_ring` and the sentinel's first touch (`listHeadPtr_ring`). What
   each leaves alone: every word but the ones it writes (`pushBack_frame`, `unlinkNode_frame`).
   Each hypothesis about the starting state is needed: `pushBack_spec_needs_listRing`,
   `pushBack_spec_needs_apart` (a node overlapping an element's words),
   `unlinkNode_spec_needs_member` (unlinking a stale link).
4. ✅ **`attach` and `detach`** [steps 4a and 4b]. They keep `Inv`, its `stores`, `tree` and `list`
   parts included, moving one block between the stores as §1 says. On the tree they act as the heap
   layer's transfer theorems say, which is where those theorems are finally used.

   As built, step 4a (`Mem/FreeTree.lean`, §14): the tree's part. `FreeTree m t g L`: the
   memory holds the multi-tree of the nodes `L`, keyed by their blocks' sizes.
   `treeInsert_spec` and `treeErase_spec`: `insert_counted` and `erase_counted` take it to that
   of `node :: L` and `L.erase node`, and write no word outside the records of the sentinel and
   those nodes.

   As built, step 4b (`Mem/Stores.lean`, §15): `Inv s as xs hand`, for the arenas `as`, the list's
   elements `xs` and the free blocks in hand, `hand`. `attach_spec`: a block in hand, or `None`,
   becomes the cached block, and the one cached so far goes to the tree or the list. `detach_spec`:
   a block of one of the stores leaves it and is in hand. Both change no header, and no word of the
   payload of a block that was in no store, used or in hand. Each needs the block where it says it
   is: `attach_spec_needs_hand`, `detach_spec_needs_stored`.
5. ✅ **`coalesce_block`** [step 4b]. It returns the block covering the maximal free run around its
   argument. It merges next before previous, which is the order the cross-port invariant counts
   (`merge` events). With the direct attaches of §1, it keeps `coalesced`.

   As built (`Mem/Coalesce.lean`, §15): `coalesceBlock_spec`. With its argument alone in hand, the
   block returned takes the place, in the arena's list, of the argument and its free neighbours,
   and is then alone in hand. Both its neighbours are used, and no two free neighbours are left.
   Every used block survives with its payload. `coalesceBlock_spec_needs_stored`: a free neighbour
   must be in a store. That the direct attaches of §1 meet `attach_spec`'s conditions is for
   steps 6a and 6b.
6. **The searches** ✅ [step 5]. This needs pointer code the heap layer did not cover:
   `lower_bound`, `upper_bound`, `succ` and `next`, proven against `RBNode` list operations
   (bounds, the in-order successor with duplicates first).
   - `extract` returns a stored block that fits: the cached block if it fits, otherwise a block
     of the smallest fitting size in the tree. It returns `None` only if no block in the cache
     or the tree fits.
   - `extract_aligned` is the same with alignment offsets. That it never misses a fitting block
     relies on every block bigger than `size + alignment` fitting (theorem 1).

   As built (`RB/Heap/Search.lean`, `Mem/Search.lean`, §16): `lowerBound_spec`,
   `upperBound_spec`, `succ_spec` and `next_spec` on any multi-tree; `extract_spec` and
   `extractAligned_spec`. `extract_aligned` too returns the smallest fitting size. Neither searches
   the list, so `None` says nothing of blocks of at most `MAX_SMALL_ALLOCATION` bytes.
7. **The public operations** [steps 6a, 6b]. What each guarantees:
   - `alloc` and `alloc_aligned` return a used block's payload, at least the size asked for and
     aligned, disjoint from every other live allocation, or `None`;
   - `free` returns the block to the stores;
   - `realloc` and `realloc_aligned` return `None` with the allocation unchanged, or a payload of
     at least the new size: the same one (shrinking, or growing into the next block), the
     previous block's (aligned) payload (growing into it), or a fresh allocation.
     `realloc_aligned`'s payload is aligned, given a pointer already aligned (below);
   - `resize` keeps the payload where it is and returns its resulting size, at least the request
     if and only if it could grow.

   As built for the first two items (`Mem/Ops.lean`, §17): `alloc_spec`, `allocAligned_spec` and
   `free_spec`. `None` is returned only for a request too large, or when nothing in the cache or
   the tree fits and the OS refused.

   Each keeps `Inv`, with no hypothesis on the pointer's alignment. Only one clause takes one,
   "`realloc_aligned`'s payload is aligned": the pointer passed is already aligned to the
   alignment, as its Rust contract says (`tree.rs`, `# Safety`). Without it, shrinking or
   growing into the next block returns the pointer unchanged, misaligned; a `_needs_` theorem on
   that clause shows it. A program does not have to supply it: the routing lemma of theorem 8
   does.
8. **What a program can rely on** [steps 6a, 6b].
   A payload's size here is `n`: what the caller asked for at `alloc`, `alloc_aligned`,
   `realloc` or `realloc_aligned`, or what `resize` last returned (less than the request when it
   could not grow).
   - **`tree.rs` never writes into a live allocation.** Each operation leaves every word of every
     live payload's first `n` bytes unchanged, except the one it frees or moves, and, past the new
     size, the one that `realloc`, `realloc_aligned` or `resize` shrinks in place. (A `shift`
     lengthens the payload before it by 16 to 48 bytes without writing them; growing in place
     adds bytes that hold the absorbed block's old header and index entry. Neither is within the
     first `n` bytes.) `realloc` and `realloc_aligned` keep the data: the first `min(n, n')`
     bytes of the payload they return are the old payload's, `n'` the new request, whether the
     block stays, grows into a neighbour or is reallocated. When `realloc` or `realloc_aligned`
     grows into the previous block, the new payload starts strictly below the old one, whether
     or not the old pointer is aligned. That move is taken only when growing into the next
     block alone falls short while the previous block, its header and the next block together
     suffice, so the alignment offset is less than the previous block's size plus its header.
     No write before the copy, header or index entry, lands in the data; the nearest, `merge`'s
     write of the following block's `prev` word, is just past its end.
   - **A program that writes only inside its live payloads never disturbs Oris.** Such a write
     keeps `Inv`.
   - **`Orisnik::realloc_aligned` returns an aligned payload from the tree for any live
     pointer,** aligned or not: the routing lemma below, with theorem 7.

   Then the headline theorem: **from an empty `Tree`, `Inv` holds after any sequence of
   operations and of the program's writes that meets the callers' contracts**. Every word of a
   live payload that the program wrote since the payload was allocated holds the last value it
   wrote, `realloc` and `realloc_aligned` carrying the first `min(n, n')` bytes to the new
   payload; the payload's other words are unspecified. The contracts:
   - a pointer that this `Tree` returned and that is still live at `free`, `realloc`,
     `realloc_aligned` and `resize`;
   - an alignment that is a power of two (any: `GlobalAlloc` and `orisnik.rs` send those up to 8
     to the unaligned path, but the tree serves them too);
   - every write of the program inside a live payload.

   As built (`Mem/Run.lean`, §17 to §19, `purge` included): `run_good`, with `Good.apart` (live
   payloads do not overlap) and, beyond this list, `Good.no_leak`. The induction asks only that the
   alignment is not 0; the returned payload's alignment takes the power of two (`allocAligned_spec`,
   `reallocAligned_spec`). It also asks that the program write at addresses of words, multiples of
   8, as the model's writes are of words.

   **The routing lemma** (decision 1). `Orisnik::realloc_aligned` calls `Tree::realloc_aligned`
   only with a pointer already aligned to the alignment, whatever pointer it was given: before
   its bucket test, it sends a misaligned pointer to allocate, copy and free, and the bucket
   test then sends a bucket pointer to the bucket path. This discharges the hypothesis of
   theorem 7's alignment clause; the induction above needs no alignment hypothesis on pointers
   either way. The lemma is stated on a transcription of that function's branches, with the
   bucket test (`ptr_in_bucket`) and the bucket path as inputs; `bucket.rs` stays outside the
   layer (§8). The case it covers, a reallocation with an alignment larger than the
   allocation's, does not arise through `GlobalAlloc`, whose layout is fixed: it arises
   through `Allocator::grow` (`allocator_trait.rs`) and the C API (`oris_realloc_aligned`).
   As built (`Mem/Router.lean`, §18): `reallocAligned_only`, and `Orisnik.reallocAligned_spec` for
   what the program then gets.

   Requests above `MAX_ALLOCATION` need no hypothesis: they return `None` before touching
   anything. `GlobalAlloc`'s safety contract gives the first two for the calls that reach the
   tree, once the routing tier shows that only the tree's pointers reach it (§6, question 4);
   the third is Rust's memory safety. So a single-threaded program with no `unsafe` code that
   uses Oris only as its `#[global_allocator]`, such as PWEAK, meets them as long as the standard
   library is sound. "Single-threaded" is the embedder's contract (`global_alloc.rs`), which
   neither the compiler nor `GlobalAlloc` checks, and calling `Orisnik::alloc_aligned` directly
   is excluded because it only `debug_assert!`s the power of two. As `CONVENTIONS.md`
   § *Statements say what the doc says* asks, each hypothesis about the starting state gets a
   `_needs_` theorem.
9. **`purge`** [step 7]. Its walk visits every tree block at least `min_purgeable` in size exactly
   once, although each visit may erase the node it stands on (promoting a duplicate, or
   switching in a successor). It unmaps exactly the whole-arena free blocks and keeps `Inv`.
   - **To be proven along the way:** `purge` never skips a whole idle arena of one page. Its free
     block is 65,488 bytes, less what `shift` gave the front fence, and `min_purgeable` is 65,448,
     so the fence must never hold more than 40 bytes (32, sizes being multiples of 16).
   - **A hand calculation, not yet a theorem**, given an alignment that is a power of two above 8
     and a page-aligned base. The front fence grows only by a `shift` whose previous block is the
     fence, in `alloc_aligned` or `realloc_aligned`; both compute the gap from the first payload.
     That payload starts at base + 32, which is 32 modulo 64. So the gap is 0 for alignment 16
     or 32, 32 for alignment 64 (a shift), and at least 96 above (a split). After that shift the
     payload is a multiple of 64, and every later gap at the front is 0 or at least 64 (a split).
     The fence takes nothing from any other path: it is `used`, so nothing merges into it, and
     no split targets it. The corpus agrees: its 14 shifts at the front are all 32 bytes.

   As built (`Mem/Purge.lean`, §19): `purge_spec`, which says what was unmapped, each arena once,
   and what was kept, not how the walk goes. The bound holds for any alignment but 0, a power of two
   or not (`alignedShift_front`), and every run keeps it (`GoodAt.fronts`).

## 5. Plan and checkpoints

As in the heap layer, the model is written and cross-checked before anything is proven about it.
One pull request per step, each finished as `CONVENTIONS.md` § *Finishing a step* says.

| Step | Content | Checkpoint |
|---|---|---|
| 0 | This note, agreed (§7) | Decisions recorded |
| 1 ✅ | Theorem 1, in `Arith.lean`; the address bound (§6, question 5) (2026-12-22) | `Arith.lean`'s "not modelled yet" list loses the tree path's items |
| 2a ✅ | The model: memory, the views, the primitives, the list, the tree searches, and every `tree.rs` function above, executable, with events; the write-back's two obligations stated (§2) (2026-12-22) | `lake build --wfail` and the audit pass |
| 2b ✅ | The cross-check (§6, question 2), in CI (2026-12-29) | Every trace of the corpus replays to its record's tree lines |
| 3a ✅ | Theorem 3, the list ring; the read-after-write lemmas (§11) (2026-12-31) | — |
| 3b-i ✅ | The tiling of one arena; theorem 2 for `link_after`, `split_block`, `shift_block`, `unlink` and the flag writes (§12) (2026-12-31, PR #48) | — |
| 3b-ii ✅ | Theorem 2 for `add_block`; `Inv`'s layout parts over every arena, each primitive lifted to them; `grow` (§13) (2027-01-01, PR #49) | — |
| 4a ✅ | The free tree on memory: the write-back's two obligations (§2), and `insert_counted` and `erase_counted` keep the tree, its groups and its keys (§14) (2027-01-01, PR #50) | The heap layer's transfer theorems used |
| 4b ✅ | `Inv`'s store, tree and list parts; theorems 4 and 5 (§15) (2027-01-01, PR #51) | The `Tree` doc comments of `tree.rs` and `tree.zig` corrected |
| 5 ✅ | Theorem 6, with the tree searches' pointer proofs (§16) (2027-01-01, PR #52) | `extract_aligned`'s comments in `tree.rs` and `tree.zig` corrected |
| 6a ✅ | Theorems 7 and 8 for `alloc`, `alloc_aligned`, `free` and the program's write; the induction, with its `_needs_` theorems; no leak (§17) (2027-01-01, PR #53) | `README.md`'s "no theorem states that induction" removed |
| 6b ✅ | Theorems 7 and 8 for `realloc`, `realloc_aligned`, `resize`: `realloc` keeps the data; the routing lemma (decision 1), with the router's copy from tree to tree (§18) (2027-01-01, PR #54) | The doc comments of the three in `tree.rs` and `tree.zig` corrected |
| 7 ✅ | Theorem 9, for any content of unmapped memory; `purge` in the runs (§19) (2027-01-01, PR #55) | `min_purgeable`'s comments in `tree.rs` and `tree.zig` corrected |

## 6. Questions to settle

*All settled on 2026-12-22 as proposed below, with question 4 widened by decision 1 (§7).*

1. **One memory, or separate maps?** Proposed: one word memory with the tree as a view (§2).
   - The alternative keeps three maps, one per kind of object (headers, list links, the heap
     layer's `Heap`), and adds a disjointness proof obligation to every write. It reuses more
     directly, but a write that clobbered a live node would go unseen unless that obligation is
     stated exactly right.
   - With one memory, a clobber breaks `Inv`, and the proof cannot go through.
2. **How to cross-check the model?** Proposed: **replay the trace corpus** (`examples/traces/`:
   22,110 operations in 20 traces, 22 of them `purge`; 7,489 entries have tree lines) and require
   each record's tree lines to come out identical:
   - `map t`, `unmap` of tree arenas, `split`, `shift`, `merge`;
   - `tree+`/`tree-` with branch and rotation count;
   - `list+`/`list-` and `mr`;
   - the results of the operations that reach the tree.

   The records were written by the HPHA oracle, so the model would be checked against HPHA
   itself, not only against `orisnik`. Addresses there are a mapping id plus an offset, and the
   corpus keeps alignments to at most a page (`docs/traces.md`, constraint C3), so a model giving
   each mapping its own page-aligned base produces the same offsets. The entry headers' `a=`
   totals also count bucket pages, so they are not compared.

   The replay must route each call as `orisnik.rs` does, which is not by size alone:
   - by size and alignment for allocations: an alignment of 8 or less takes the unaligned path,
     and a small size with an alignment above 256 goes to the tree;
   - by the pointer's owner for `free`, `realloc` and `size`, and by the original size and
     alignment for `free_sized_aligned`;
   - `calloc` reaches `alloc`; a `realloc` from the bucket path to the tree is a tree `alloc` and
     a bucket `free`; a tree pointer reallocated to a small size stays in the tree.

   Mapping ids are one counter shared with bucket pages (`m1` can be a bucket page and `m3` a
   tree arena), so the replay advances its counter on `map b` lines too, or takes the ids from
   the record. It covers the default build, as the trace gate does. The 20,000-operation
   `rbtree.rs` cross-check stays as it is.

   The alternative is a Rust-side trace of `tree.rs` alone, like `rbtree.rs`'s. It would be
   independent of HPHA and need no routing, and would add a second test hook in the Rust.
3. **Scope.**
   - Proposed in: `realloc`, `realloc_aligned` and `resize` (step 6b), `purge` (step 7), and the
     payload words and the program's writes (§2), so that theorem 8 can say that `tree.rs` never
     writes into a live allocation and that `realloc` keeps the data.
   - Out: `release_idle_on_drop` (`Drop`).
4. **Is `orisnik.rs`'s routing part of this layer?** Proposed: only as far as the replay needs it,
   plus the routing lemma of `realloc_aligned` (decision 1). Its other theorems (which requests
   reach the tree, the guard's `inflate`) belong with the bucket path, a tier of its own after
   this one.
5. **The address bound.** `align_up(addr, alignment)` computes `addr + alignment - 1` unchecked
   (`align.rs`'s `round_up`). The alignment is a power of two no larger than `MAX_ALLOCATION`,
   so at most `2^63`, and the sum wraps only for an address at or above `2^63`. Proposed: a
   hypothesis on `os::map`'s answers, that every arena lies below `2^63`, which every 64-bit
   OS's user address space meets (it is below `2^47` on x86-64 and AArch64 Linux); the
   invariant carries it, and theorem 1 shows from it that no address sum wraps.
6. **A real planner in the corpus?** The corpus's `planner` is `tracegen`'s synthetic best-first
   search. A recorded PWEAK run would add a real one, with its backtracking, its clones and its
   growing vectors, and the replay (question 2) would check the model on it. It would also answer
   what the PWEAK measurement left open: how many allocations a planner makes, of which sizes,
   and how they split between buckets and tree. The catch: `letopis::Recorder` cannot be a
   `#[global_allocator]`. It keeps its handle table in a `HashMap` and writes through a writer,
   both of which allocate, and its methods take `&mut self` where `GlobalAlloc` gives `&self`. So
   recording needs a shim around `orisnik` with a handle table and an output buffer that do not
   allocate, and interior mutability. A recorded run joins the corpus only if its trace meets the
   corpus's constraints (`docs/traces.md`; sizes up to `2^30`, alignments up to a page, ...), and
   its record is then written by the HPHA oracle like every other. Proposed: yes, as its own pull
   request outside this layer's steps, before step 2b if it is ready, after it otherwise.

## 7. Decisions

1. **`Tree::realloc_aligned`'s result is aligned given an aligned pointer, and a routing lemma
   in this layer discharges that hypothesis** (decided 2026-12-22). The hypothesis transcribes
   the Rust's own contract (`tree.rs`, `# Safety`, and its `debug_assert!`). It is needed only
   for the alignment of the result, and a `_needs_` theorem on that clause shows it: the
   in-place paths return the pointer unchanged. Keeping `Inv` and keeping the data need no
   such hypothesis. The routing lemma (§4, theorem 8) shows that `Orisnik::realloc_aligned`
   meets it for any live pointer, so the program's contract has no alignment clause on
   pointers. Before this decision, §4 put that clause in the program's contract, for the whole
   induction, and said `GlobalAlloc`'s contract gave it; it does only together with theorem 7,
   since `GlobalAlloc::realloc` promises the layout of the allocation, not an aligned pointer.
   §4 also credited the aligned pointer for keeping the data when `realloc_aligned` grows into
   the previous block. The fit test does that: growing into the next block alone falls short
   while the previous block, its header and the next block together suffice, which puts the
   new payload strictly below the old one.
2. **One word memory, with the tree as a view** (decided 2026-12-22; §6, question 1). A write
   that clobbers a live header, list link or tree node then breaks `Inv`, so no proof can hide
   it behind a disjointness side condition stated too weakly.
3. **The model is cross-checked by replaying the trace corpus** (decided 2026-12-22; §6,
   question 2). Each record's tree lines and the results of the operations that reach the tree
   must come out identical. The records come from the HPHA oracle, so the model is checked
   against the 2007 original, not only against `orisnik`. The `rbtree.rs` cross-check stays.
4. **Scope: `realloc`, `realloc_aligned`, `resize`, `purge` and the program's writes are in;
   `Drop` is out** (decided 2026-12-22; §6, question 3). Theorem 8 needs the payload words.
5. **`orisnik.rs`'s routing: only what the replay needs, plus decision 1's lemma** (decided
   2026-12-22; §6, question 4). The rest goes with the bucket path's tier.
6. **Every arena lies below `2^63`** (decided 2026-12-22; §6, question 5): a hypothesis on
   `os::map`'s answers, carried by the invariant, from which theorem 1 shows that no address sum
   wraps.
7. **A recorded PWEAK run is its own pull request, outside this layer's steps** (decided
   2026-12-22; §6, question 6). It needs a recording shim around `orisnik` that does not
   allocate. It does not block step 2b: it joins the corpus when it is ready.

## 8. What stays outside the memory layer

- **`bucket.rs`**, the small-allocation path, and `orisnik.rs`'s routing (§6, question 4),
  except the routing lemma of `realloc_aligned` (decision 1).
- **`Drop` and `release_idle_on_drop`**, undefined behaviour, provenance and aliasing. Miri
  remains the gate for those.
- **The OS**: `os::map` and `os::unmap` are inputs and effects, not modelled code.
- **`orisnitsa`**: as for the heap layer, the theorems carry over through the cross-port
  invariant, which the trace gate checks and nothing proves.

## 9. Step 2a: plan and as built

*Planned and built 2026-12-22, in PR #42. The plan as agreed, then "As built" at the end of the
section.*

Step 2a writes the executable model that steps 3 to 7 prove things about. It follows §2. These
choices were made on 2026-12-22, when the step was planned:

- **The tree's write-back covers a ghost list of the indexed nodes.** The model's state keeps
  the list of tree nodes, which the Rust does not keep (`CONVENTIONS.md` § *Proof devices*,
  ghost state), updated at each `tree+` and `tree-`. A tree operation runs the heap layer's
  `insertCounted` or `eraseCounted` on the view `nodes m`, then writes all five words of every
  node of `head :: node :: list` back into memory. Writing unchanged words is a departure that
  step 4's obligations settle.
- **`rbtree.rs`'s four searches go in `Oris/RB/Heap/Model.lean`**, with the rest of its pointer
  code: `lower_bound`, `upper_bound`, `succ` (`pred_or_succ`) and `next`. They only read, apart
  from the sentinel's lazy initialization.
- **A few runs of the model are checked by the kernel** (`rfl` or `decide`): small sequences
  whose memory and events are known from the corpus. They catch a transcription slip before
  step 2b's replay; if the kernel's reduction proves too slow, they are dropped and the
  decision recorded here.

**Files.** A new directory `Oris/Mem/`, with an overview module `Oris/Mem.lean`, in the namespace
`Oris.Mem`:

| File | Content |
|---|---|
| `Mem/Block.lean` | The memory, `Mem := Addr → Word`, addressed by byte with words at multiples of 8; `block.rs`'s header accessors, in the Rust's read and write order, built on `Arith.lean`'s header-word functions; `list.rs`'s `ListLink` and `IntrusiveList` (`link_before`, `unlink`, `push_back`, `unlink_node`, the lazy `head_ptr`) |
| `Mem/View.lean` | A node's five words (the parent word's colour in bit 0 and side in bit 1, as `tag.rs`); the view `nodes : Mem → Heap`; the key, a block's size read from memory; the write-back; §2's two obligations, stated as propositions for step 4 to prove |
| `Mem/Tree.lean` | The events; the state (the cached block, `allocated_bytes`, the ghost node list); every `tree.rs` function of §1, one memory write per Rust write and one event per `chronicle!`; the program's write |
| `Mem/Smoke.lean` | The kernel-checked runs |

Each public operation takes as input the OS's answer to its one possible `os::map` call: a base,
or none. The model zeroes the mapped words, which is the OS's effect, and `add_block`'s
read-modify-writes rely on it. `realloc`'s and `realloc_aligned`'s copies are word copies, in
ascending order when growing into the previous block (§2).

**Departures to list** (the module docs and `CONVENTIONS.md`'s table):
- the fuel of the loops: `none` when it runs out;
- addresses as `Nat`: equal to the Rust's wherever no sum wraps, which `Arith.lean`'s theorems
  give from the address bound;
- `set_next`'s subtraction, truncated where the Rust's `debug_assert!` rules it out;
- the OS's zeroing, as an effect of the model;
- the write-back's unchanged words.

The `debug_assert!`s are not modelled. `Drop`, `release_idle_on_drop` and `orisnik.rs`'s routing
stay out; the routing is step 2b's replay.

**Commits**, on the branch `lean/memory-step-2a`:
1. this plan;
2. the searches in the heap model;
3. the memory, `block.rs` and `list.rs`;
4. the view, its write-back and the obligations;
5. `tree.rs`, with events;
6. the kernel-checked runs;
7. the step's documentation (`CONVENTIONS.md` § *Finishing a step*);
8. a consistency pass by a fresh reviewer.

**Verification.** Every commit passes `lake build --wfail`, `lake exe audit` and
`lake env leanchecker --fresh Oris`, chained so that a failure stops the commit. Commit 2 changes
`Oris/RB/`, so the Rust-against-Lean cross-check also runs: 20,000 operations, 0 mismatches.

**Found on the way.** `block.rs`'s doc on `size_and_flags` says the size includes the header;
the code (`next = mem + size`) and `examples/traces/GRAMMAR.md` say it is the payload's. That is
a Rust doc fix, for a separate pull request.

**As built.** The files, commits and checks are as planned, with an overview module,
`Oris/Mem.lean`; the consistency pass is its own commit (commit 8). What the plan did not spell
out:
- An erase writes back over `treeHead :: L`, not `treeHead :: node :: L`: the erased node is
  already in `L`, and a list naming it twice could never meet the second obligation's "records
  apart". So `EraseWritesWithin` is stated over `treeHead :: L`.
- The model runs in `StateT State Option`: the state is the memory, the cached block,
  `allocated_bytes`, the ghost list and the log; the `Option` fails only when the fuel runs out,
  and each function gives its one fuel to every loop it runs.
- Code the Rust writes out in full in several functions (`realloc`'s, `realloc_aligned`'s and
  `resize`'s shrink, and their remainder splits) is written out in full here too, as
  `CONVENTIONS.md`'s transcription rule 4 asks.
- The searches return the sentinel for the Rust's `None` in `Heap/Model.lean`, and `Mem/View.lean`
  turns it into `none` (`ofSearch`).
- The kernel-checked runs (`Mem/Smoke.lean`) cover `alloc-aligned.record`'s records #0 and #1
  (the 32-byte shift into the front fence, the padding split off, `tree+`) and the whole of
  `tree-coalesce.record` (merges in both directions, `tree+` and `tree-`, `purge`'s unmap), each
  in about a second. They use `decide +kernel`: the elaborator's own evaluation timed out on the
  eleven-operation run, while the kernel's took a second. A deliberately wrong expectation
  fails, so the checks are not vacuous.

**Found by CI.** The smoke runs, compiled, made `lake exe xcheck` hang: it imports all of
`Oris`, and a program evaluates its compiled closed definitions when it starts. They are
`noncomputable` now (only the kernel evaluates them), and `CONVENTIONS.md` says so for future
runs; `xcheck` was not rerun after the commits that added `Oris/Mem/`, and `Lean/CLAUDE.md` now
asks for it when a module is added.

**Review.** A fresh reviewer read the diff against the Rust and `CONVENTIONS.md`. It found the
transcription faithful but for one read: `realloc` and `realloc_aligned` read a neighbour's size
even when the neighbour is used, where the Rust reads it only when it is free. That is fixed.
Its other findings were applied: `headerOf`'s truncating subtraction listed as a departure;
`purge`'s fuel owed at step 7; the smoke runs' claims narrowed (three runs, five theorems); the
keeping-in-step rule extended to the node layout (`NodeBase`, `tag.rs`), `MAX_SMALL_ALLOCATION`
and the records `Smoke.lean` copies; unproven facts in module docs worded as what the model
relies on. One was declined: `Heap/Model.lean`'s "this file's one departure" (from the Rust's
behaviour) predates this step and stays true, since the other listed departure there is a read.

## 10. Step 2b: plan and as built

*Planned 2026-12-22, built 2026-12-29, in PR #45. The plan as agreed, then "As built" at the end
of the section.*

**Goal.** Every trace of `examples/traces/` (handwritten and generated) replays through the
model, and each record's tree lines (`map t`, `unmap` of a tree arena, `split`, `shift`,
`merge`, `tree+`, `tree-`, `list+`, `list-`, `mr`) and the results of the operations that reach
the tree come out identical (decision 3). The entries' `a=` totals are not compared: they count
bucket pages. The traces under `rejected/` are not replayed.

**What planning found.** Compiled, the model's memory (`Mem := Addr → Word`, one closure per
write) gets slower with every write, and each tree operation writes back every indexed node.
That is what made `lake exe xcheck` hang in PR #42. The replay needs a faster memory, running the
same definitions.

**Decisions** (2026-12-22):
- **The model is generic over its memory.** A class `WordMem` (read a word, write a word, zero a
  region: the OS's effect) with its laws in `LawfulWordMem`. Proofs and the kernel-checked runs
  use the function memory, as now; the replay uses a hash map, whose laws are proven. The
  replay so runs the model's own definitions.
- **The routing is a proof module**, `Oris/Mem/Route.lean`: `orisnik.rs`'s public functions in
  the default build (no guard bytes), as far as the replay needs them (decision 5). The bucket
  path is an input, like the OS: whether a pointer is in a bucket page, and the bucket path's
  answer to an operation it serves. Step 6b's routing lemma (decision 1) is about this code.
- **The replay is a Lean executable**, `lake exe memreplay`, which reads a trace and its
  record; a `lean-ci.yml` job runs it over the corpus.

**Files.**

| File | Content |
|---|---|
| `Oris/Mem/Block.lean` | `WordMem`, `LawfulWordMem`, the function memory's instance; the accessors over any `WordMem` |
| `Oris/Mem/View.lean`, `Mem/Tree.lean`, `Mem/Smoke.lean` | Generic over the memory; the smoke runs on the function memory, their theorems unchanged |
| `Oris/Mem/HashMem.lean` | A memory over `Std.HashMap`, with its laws |
| `Oris/Mem/Route.lean` | `orisnik.rs`'s routing, the bucket path an input |
| `Tools/MemReplay.lean` | The replay: reader, routing inputs from the record, comparison |
| `.github/workflows/lean-ci.yml` | A job replaying the corpus |

**The replay's inputs.** Mapping `mK` is at `(K+1)·2^32`: page-aligned, disjoint, above the
sentinels and below `2^63` (decision 6). A pointer is in a bucket page when it lies in a mapping
the record opened with `map b`. When the model maps an arena, the OS answers with the base of
the id on the entry's `map t` line, or with an unused base when there is none, so a map the
record lacks shows as a mismatch. The bucket path's answers are the record's results.

**Departures** (of `Route.lean`): the bucket path and `ptr_in_bucket`'s page read are inputs;
`orisnik`'s own payload copies and `calloc`'s zeroing are not modelled (step 6b); the
`debug-allocator` build (its guard bytes and hooks) is out.

**Commits.**
1. `docs(lean): plan memory layer step 2b` (this section).
2. `refactor(lean): the model generic over its word memory`.
3. `feat(lean): a hash-map word memory, with its laws`.
4. `feat(lean): orisnik.rs's routing`.
5. `feat(lean): memreplay, the corpus through the model`.
6. `ci(lean): replay the trace corpus`.
7. `docs: memory layer step 2b` (finishing a step).
8. `chore: consistency pass` (a fresh reviewer, given `orisnik.rs` and `GRAMMAR.md` as the
   references).

**Verification.** Each commit passes `lake build --wfail`, the audit and the kernel replay, and
`xcheck` whenever a module is added (it must start at once, and report 0 mismatches). From
commit 5, `memreplay` replays every trace with 0 mismatches, and a deliberately altered record
line makes it fail.

**As built.** The commits are as planned (commit 6 titled `ci(lean): replay the trace corpus
through the memory model`), with one deviation and these details:
- **The record alone is read**, not the trace and the record: each entry's first line holds its
  operation in canonical form (GRAMMAR §2.3), and the trace gate already checks that a record
  belongs to its trace. `lake exe memreplay` takes record files.
- **The plan's risk was measured** right after `HashMem` was written: interpreted, 3,000
  allocations then 1,500 frees through the tree (1,523 indexed nodes, so some 7,600 words written
  back per tree operation) took about 15 s. The state's map is not copied on each write.
- **`WordMem` has four operations**: `empty` (every word 0, which `State.empty` needs), `rd`, `wr`
  and `zero`. `LawfulWordMem` states `rd_empty`, `rd_wr_self`, `rd_wr_ne` and `rd_zero`; both
  instances prove them. `HashMem`'s `zero` erases every byte address of the region.
- **`Buckets`** carries the bucket path's answer twice, as a pointer (`answer`) and as a number
  (`number`, for `resize` and `size`); the replay fills both from the entry's result.
- **The result.** 20 records, 22,110 operations, 7,489 of them with tree lines: 0 mismatches,
  in about 14 s. Three altered records (a rotation count, a dropped `merge`, a wrong result) each
  fail at the altered entry. The counts are §6's, question 2.

**Review.** A fresh reviewer read the diff against `orisnik.rs`, `GRAMMAR.md` and the
pre-change model. It found `Route.lean` faithful and the refactor mechanical, and four holes,
all fixed: `memreplay` dropped event lines it did not know (a bogus line, an `unmap` of an
unknown mapping) instead of failing, and it now fails on them; `Route.lean` claimed one
answering bucket call per operation, where `realloc_aligned`'s misaligned path makes two;
`Lean/CLAUDE.md` ran the replay only for `Mem/` changes, though it runs `Arith.lean` and the
heap layer too; the README did not show it. Its nits, applied: a bucket answer must now lie in a
`map b` mapping (a tree result can no longer be handed back to the model); a record must be
complete (entries in sequence, a summary whose `ops=` counts them); the CI job replays every
record outside `rejected/`, wherever it lives; `WriteBackReadsBack` assumes the laws; the "results
come out identical" wording narrowed to the operations reaching the tree. Declined: `HashMem`'s
zeroing erases byte by byte, fine at the corpus's arenas, slow for a 1 GiB one (noted in its
module doc); the CI job rebuilds `Oris` rather than sharing the proofs job's build.

**Not in this change.** Any proof (steps 3 to 7); a model of the bucket path (its own tier); the
`a=` totals; comparing payload data; the recorded PWEAK run (decision 7).

## 11. Step 3a: plan and as built

*Planned and built 2026-12-31, in PR #47. The plan as agreed, then "As built" at the end of the
section.*

**Goal.** Theorem 3 of §4: `list.rs`'s `ListLink::link_before` and `ListLink::unlink`, under
`IntrusiveList::push_back` and `unlink_node`, keep a ring of two-word links whose elements are
the expected list. It is the first theorem about the model of step 2a, so this step also builds
the read-after-write lemmas the later steps reuse.

**Decisions** (2026-12-31):
- **Step 3 is two pull requests**: 3a, this one, the list; 3b, `Inv`'s layout parts and theorem
  2 (§5).
- **An arena's blocks will be a ghost list of header addresses** (3b), from the front fence to
  the end fence. Each block primitive is then a list edit: a block cut in two, a boundary moved,
  two blocks joined. The Rust keeps no such list (`CONVENTIONS.md` § *Proof devices*).
- **One proof module per theorem**: `Oris/Mem/Ring.lean` here, `Oris/Mem/Tiled.lean` at 3b, both
  on a shared `Oris/Mem/Rd.lean`.

**Design.**
- `Oris/Mem/Rd.lean`, over any memory with the laws (`LawfulWordMem`): a read after a write as
  an `if`, the reads of a link's words after a write, and `toAddr (ofAddr a) = a` below `2^64`.
- `Oris/Mem/Ring.lean`:
  - two links are apart when their words do not overlap (`LinkApart`: 16 bytes apart);
  - `RingLinked m l`: along `l`, each link's `next` is the one after it, whose `prev` points
    back, as `Heap/Chains.lean`'s `Linked` on the heap layer's nodes;
  - `Ring m h xs`: the ring from the sentinel `h` through `xs` and back, `RingLinked m (h :: xs
    ++ [h])`;
  - `ListRing m xs`, the list's state: fresh (`Tree::new` leaves the sentinel's words 0, and
    `head_ptr` self-links it on the first touch) with no element, or a ring through `xs`; the
    elements pairwise apart and arena addresses (at least `65536`, below `2^63`), so apart from
    the sentinel `listHead`.
- Theorems, each on the memory functions of `Mem/Block.lean`, with what it leaves alone:
  - `linkBefore_ring` and `linkUnlink_ring`, the two link operations on a ring;
  - `pushBack_spec`: from `ListRing m xs`, a node apart from the others gives `ListRing m'
    (xs ++ [node])`; `unlinkNode_spec`: from `ListRing m (l₁ ++ node :: l₂)`, `ListRing m'
    (l₁ ++ l₂)`. Every word but those written reads as before;
  - `_needs_` theorems on concrete memories: `pushBack_spec` needs the node outside the ring and
    apart from the others; `unlinkNode_spec` needs the node in the ring.

**Risks, measured first.** The cost of reading after writes: each write needs address
disequalities, to be discharged by `omega` on `Nat` addresses. The read-backs of `link_before`'s
four writes are proven first, and the build time recorded here.

*Measured* (commit 2): `linkBefore_reads`, the four read-backs, is one `simp` call; `Mem/Rd.lean`
compiles in about 2 s, imports included. One finding: `omega` does not see through `Addr := Nat`
(as in step 2b), so the side conditions are discharged by `dsimp only [Addr, linkNextAddr] at *;
omega`. The risk is low.

**Commits.**
1. `docs(lean): plan memory layer step 3a` (this section; §5's row 3 split).
2. `lean: read-after-write lemmas (Mem/Rd.lean)`, with the risk measurement.
3. `lean: the list ring, theorem 3 (Mem/Ring.lean)`.
4. `docs: memory layer step 3a` (`CONVENTIONS.md` § *Finishing a step*).
5. `lean: step 3a consistency pass` (a fresh reviewer, given `list.rs` and `Mem/Block.lean`).
6. The pull request's number here.

**Verification.** `lake build --wfail`, `lake exe audit`, `lake env leanchecker --fresh Oris`,
the cross-check (a module is added) and `lake exe memreplay`, each as `Lean/CLAUDE.md` says.

**Not in this change.** Theorem 2 and the layout (3b); `Inv`'s store, tree and list parts and
`attach`/`detach` (step 4); any change to the model or to the Rust.

**As built.**
- `Mem/Rd.lean`: `rd_wr`, `toAddr_ofAddr`, and a link's two words after a write as `simp` lemmas
  (`linkPrev_wr_self`, `linkPrev_wr_ne`, `linkNext_wr_self`, `linkNext_wr_ne`), with
  `linkBefore_reads`, the measurement.
- `Mem/Ring.lean`: as §4, theorem 3, says. The theorems are stated on the memory functions of
  `Mem/Block.lean` (`linkBefore`, `linkUnlink`, `listHeadPtr`, `pushBack`, `unlinkNode`), not on
  `tree.rs`'s `attach` and `detach`, which step 4 builds on them.
- Not in the plan: the frames take no hypothesis (every word but the ones written reads as
  before, in any memory); which words those are under the specs' hypotheses (the last element,
  the node's neighbours) is in their docs, through `Ring.prev_head`. A third `_needs_` theorem,
  for `ListRing` in `pushBack_spec`, joins the two planned. `pushBack_spec_needs_apart`
  falsifies the ring itself, not only the "apart" field: a node overlapping an element's words
  (`65544`, whose `prev` word is `65536`'s `next`) overwrites that element's `next`. The
  planned "pushing a member again" does not show the hypothesis needed, since a ring listing one
  element twice is false in any memory; and an overlap does not always break the ring.
  `ListRing` and `Ring` are decidable, so the counterexamples are checked by `decide
  +kernel`. The list lemmas of `Heap/Chains.lean` (`exists_concat_of_ne_nil`, `nodup_around`,
  `nodup_concat_iff`) are reused.

**Review.** A fresh reviewer read the diff against `list.rs`, `Mem/Block.lean` and
`CONVENTIONS.md`. It found the transcription faithful write for write, `ListRing` covering every
state the Rust reaches (fresh, self-linked, a ring, emptied back to a self-linked sentinel) and
the frames exact, and one hole, fixed: the first `pushBack_spec_needs_apart` pushed an element a
second time, which falsifies a conclusion no memory meets, so it showed nothing; it now uses an
overlapping node that breaks the ring, which the reviewer found, and this section's claim about
it is corrected. Its nits, applied: the fresh state is the sentinel's `prev` null (`head_ptr`'s
test), not both its words; the elements' apartness from the tree's sentinel follows from their
bound and is no longer claimed separately; the changelog, the README and `Mem.lean` say the same
of what else is proven; the general `rd_wr_of_ne` moved to `Mem/Rd.lean`; `Rd.lean`'s module
doc lists `linkBefore_reads` with the lemmas; `unlinkNode_spec_needs_member` names the instance
it falsifies (the list left unchanged).

## 12. Step 3b-i: plan and as built

*Planned and built 2026-12-31, PR #48. The plan as agreed, then "As built".*

**Goal.** The tiling of one arena, as a relation on the memory, and theorem 2 of §4 for every
block primitive but `add_block`: `link_after`, `split_block`, `shift_block`, `BlockHeader::unlink`
(`merge`) and the flag writes keep the arena tiled, each as an edit of its list of blocks.

**Decisions** (2026-12-31):
- **Step 3b is two pull requests**: 3b-i, this one; 3b-ii, `add_block`, `Inv`'s layout parts over
  every arena (disjoint, page-aligned, at least `65536`, below `2^63`), and each primitive lifted
  to them (§5).
- **The ghost list holds an arena's real blocks only.** The chain is `base :: xs ++ [end]`, the
  fences given by the arena's base and length, as the list's sentinel is in `Ring` (step 3a).
- **A `_needs_` theorem shows that no list tiles the arena** after the operation. Step 3a's
  review found a counterexample whose conclusion was false in every memory; here, once a
  hypothesis is dropped, the expected list is often impossible in every memory too. So each
  counterexample concludes that no ghost list at all tiles the arena, through a walk along
  `next` and a lemma that a tiling's list is that walk.
- **The relation carries the arena's extent**: a base that is a multiple of 16, and `base + len
  < 2^63` (§2, decision 6). Each theorem about one arena is then self-contained.

**What planning found** (the note checked against the code):
- §4 says theorem 2 builds on `Arith.lean`'s `split_spec`, `shift_spec`, `merge_spec` and
  `addBlock_spec`. Those are stated on `Usize` addresses, and the model's addresses are `Nat`
  (`Mem/Block.lean`). What carries over is `hdr_fields`, the header word's two fields, and the
  facts that a size sum does not wrap (`splitBlock`'s `(n + 16).toNat`, `addBlock`'s `(size -
  16).toNat`). The positions are `Nat` arithmetic.
- `shift_block`'s `offs > 0` is a `debug_assert!`: a shift by 0 unlinks the block and links it
  back in place, which keeps the tiling, so the theorem does not take it. Its preconditions, from
  both call sites (`alloc_aligned`, `realloc_aligned`), are an offset that is a multiple of 16
  and a shifted block keeping at least a normalized size, so at least 48. Its predecessor can be
  the front fence (record #0 of `alloc-aligned.record`).
- `split_block`'s size is a normalized size (at least 48) or a padding block's `offs - 16`, with
  `offs ≥ 56` a multiple of 16, so at least 48 too.

**Design.**
- `Mem/Rd.lean`, extended: a header's `prev`, `size` and `used` after a write elsewhere and after
  its own writes (`setSize` writes the size and keeps the flag, for a size that is a multiple of
  4, through `hdr_fields`; `setUsed` and `setUnused` keep the size); `linkAfter_reads`, the six
  facts `link_after` establishes.
- `Mem/Tiled.lean`:
  ```lean
  -- Sketch.
  def endFence (base len : Addr) : Addr := base + len - 16
  def HdrLinked (m : σ) : List Addr → Prop  -- next m x = y ∧ prev m y = x, along the list
  structure Tiled (m : σ) (base len : Addr) (xs : List Addr) : Prop where
    chain  : HdrLinked m (base :: xs ++ [endFence base len])
    extent : base % 16 = 0 ∧ base + len < 2^63
    front  : prev m base = null ∧ used m base = true ∧ (size m base).toNat % 16 = 0
    back   : used m (endFence base len) = true ∧ size m (endFence base len) = 0
    real   : ∀ x ∈ xs, 48 ≤ (size m x).toNat ∧ (size m x).toNat % 16 = 0
  ```
  - lemmas: every header a multiple of 16, strictly between the fences, in increasing order; a
    memory that agrees on the arena's bytes keeps it tiled (the frame); the walk along `next`
    (a proof device), a tiling's chain being that walk, so the list is unique and `Tiled` and
    "some list tiles the arena" are decidable;
  - theorem 2, each with its edit and its write set (every other word reads as before):
    `link_after` inserts a header (`l ++ r` to `l ++ this :: r`); `unlink` removes one (`l ++ t
    :: r` to `l ++ r`, the predecessor grown, its flags kept); `set_used` and `set_unused` keep
    the list; `split_block` cuts a block (`l ++ b :: r` to `l ++ b :: (b + 16 + n) :: r`, for
    `n` a multiple of 16, `48 ≤ n` and `n + 56 ≤ size b`, the new block unused); `shift_block`
    moves a boundary (`l ++ b :: r` to `l ++ (b + o) :: r`, for `o` a multiple of 16 and `o + 48
    ≤ size b`, the predecessor, fence or real, grown by `o`);
  - the `M` functions (`splitBlock`, `shiftBlock`, `merge`, `split`, `shift`): the run succeeds
    and changes only the memory, and the log by its one event;
  - `_needs_` theorems on concrete arenas, each concluding that no list tiles the arena:
    `split_block` without each of its three conditions, `shift_block` without each of its two,
    `unlink` of an address that is not a header, and `split_block` from an untiled arena.

**Risks, measured first.** Reading header words after `set_next`'s read-modify-write, through
`hdr_fields` and `BitVec.ofNat` (`linkAfter_reads`, commit 2, with its build time); `decide
+kernel` on `Tiled` for a concrete arena (commit 3).

*Measured, commit 2:* `linkAfter_reads` is one `simp` over the header lemmas, its side
conditions discharged by `omega`, and `Mem/Rd.lean` builds in 1.6 s with it. The read-modify-write
costs nothing beyond `hdr_fields` and one `BitVec.toNat_ofNat`. `omega` ignores a goal `a ≠ b`
between `Addr`s even where it reads the hypotheses, so the discharger unfolds `Addr` in the goal
as well (`dsimp only [Addr] at *`).

*Measured, commit 3:* `decide +kernel` settles `Tiled` and "some list tiles the arena" (through
`walk`) on concrete function memories in well under a second each: a 256-byte arena with two
real blocks, a 65536-byte arena with one, and each with a size made wrong (no list tiles it),
in a scratch file. The `_needs_` theorems can be decided as planned. In the tree, commit 6's
eight `_needs_` theorems run the same decisions: `lake env lean Oris/Mem/Tiled.lean`, imports
and those included, takes about 4.3 s.

**Commits.**
1. `docs(lean): plan memory layer step 3b-i` (this section; §5's row 3b split).
2. `lean: header reads after writes (Mem/Rd.lean)`, with the risk measurement.
3. `lean: the tiling of an arena (Mem/Tiled.lean)`.
4. `lean: link_after, unlink and the flag writes keep an arena tiled`.
5. `lean: split_block and shift_block keep an arena tiled`, with the `M` functions.
6. `lean: the _needs_ theorems of theorem 2's primitives`.
7. `docs: memory layer step 3b-i` (`CONVENTIONS.md` § *Finishing a step*).
8. `lean: step 3b-i consistency pass` (a fresh reviewer, given `block.rs`, `tree.rs`,
   `Mem/Block.lean` and `Mem/Tree.lean`).
9. The pull request's number here.

**Verification.** `lake build --wfail`, `lake exe audit`, `lake env leanchecker --fresh Oris`,
the cross-check and `lake exe memreplay`, each as `Lean/CLAUDE.md` says, before each commit.

**Not in this change.** `add_block`, the layout over every arena and `grow` (3b-ii); `Inv`'s
store, tree and list parts, `attach`, `detach` and `coalesce_block` (step 4); any change to the
model or to the Rust.

### As built

- **`Mem/Rd.lean`**, beyond the plan: the write sets, `unlink_frame` (no hypothesis) and
  `linkAfter_frame` (under `linkAfter_reads`'s conditions, since the addresses `link_after`
  writes come from what it reads); `hdr_of_rd`, which turns a word's frame into a header's
  fields; and `toNat_size_setNext_self`, `set_next`'s size as a number.
- **`Mem/Tiled.lean`** holds the relation, the theorems and the `_needs_` theorems, and imports
  `Mem/Tree.lean` for the model's functions. One tool serves every edit: `HdrLinked.splice`
  re-links the chain between two headers, given what the new memory reads there and what it
  leaves alone elsewhere; the headers being multiples of 16 apart and in order, the write sets
  keep the other headers' words.
- **`linkAfter_tiled`'s conditions** are `nw` a multiple of 16, at least 48 bytes before the
  next header, and `link + 16 ≤ nw` with `link = base ∨ link + 64 ≤ nw`: the front fence can
  hold 0 bytes, and `shift_block` links a block back after it (a shift by 0, or the first
  block). The Rust's parameter `this` is `nw` there: an anonymous `have` in a proof would bind
  `this`.
- **Beyond the plan**: `splitBlock_reads` and `shiftBlock_reads` (what the two blocks hold
  afterwards, and their flags), `unlink_pred` (the predecessor grows by the block, header
  included), `Tiled.lt_end` and `Tiled.next_bound`. The `M` functions run by `rfl`
  (`splitBlock_run`, `shiftBlock_run`, `merge_run`, `split_run`, `shift_run`).
- **Deviation**: the plan named "`unlink` of an address that is not a header" as a `_needs_`
  theorem. A zeroed payload word, or a stale header whose neighbours still match, can be
  unlinked without breaking the tiling, so `unlink_tiled_needs_member` repeats a merge on a
  stale header after its block merged again, which does break it.
- **The `_needs_` theorems** drop one condition each and show the others hold:
  `splitBlock_tiled_needs_room`, `_needs_min`, `_needs_multiple`, `_needs_tiled`,
  `shiftBlock_tiled_needs_room`, `_needs_multiple`, `unlink_tiled_needs_member`,
  `linkAfter_tiled_needs_multiple`, `_needs_room`, `_needs_real`, `_needs_link`,
  `setUsed_tiled_needs_member` and `setUnused_tiled_needs_member`. That the arena is tiled to
  begin with is needed trivially; one witness shows it (`splitBlock_tiled_needs_tiled`).
- **Write sets**: stated for `link_after` and `unlink` (`linkAfter_frame`, `unlink_frame`),
  which `split_block` and `shift_block` compose with the flag writes; no separate theorem
  states theirs.
- **Departures**: none added. Within these primitives on a tiled arena, `set_next`'s
  subtraction never truncates (each call's target is at or after the payload); that it never
  does in any run waits for the whole invariant (step 4).

**Review** (a fresh reviewer, given `block.rs`, `tree.rs`, the model files and
`CONVENTIONS.md`): one must-fix, `cexStale`'s doc described a history its words did not match
(the second stale header's `prev` held `65616`, where a merge writes `65552`); it is now built by
the two `unlink`s it describes (`cexBeforeMerges`). Applied nits: `_needs_` theorems for
`linkAfter_tiled` and the flag writes, which the README's "each condition" covered; the trivial
tiled witness and the write sets recorded above; doc comments on `decHdrLinked`, the `Tiled`
instance and `hdrLinked_cons_cons`; `cexArena`'s doc names its theorems; the departure row for
`set_next`'s subtraction no longer claims what no theorem states. Declined: stating
`setUsed_tiled` for the fences too (the Rust sets fence flags only in `add_block`, step 3b-ii).

## 13. Step 3b-ii: plan and as built

*Planned and built 2027-01-01, PR #49. The plan as agreed, then "As built".*

**Goal.** Theorem 2 of §4 for `add_block`, which completes it, and the layout part of `Inv`
(§3) over every arena at once: `split`, `shift`, `merge`, the flag writes and `grow` keep it.

**Decisions** (2027-01-01):
- **The byte counter is proven here**: `allocated_bytes` is the sum of the arenas' sizes (`Inv`'s
  `bytes`), since `grow` is the only tree function that maps memory and `Arith.lean`'s
  `allocated_map` does the arithmetic over the same ghost list.
- **Every arena is a whole number of pages long**, as `grow` maps it and as `whole_arena`'s
  `debug_assert_eq!` checks (step 7).
- **The theorems over every arena are about the model's functions**: the run succeeds, one
  arena's list is edited, and every other field of the state is stated.

**What planning found** (the note checked against the code):
- `add_block`'s contract allows a 48-byte arena, whose real block holds 0 bytes, where `Tiled`
  asks for 48. Its theorem takes a size of at least 96, a multiple of 16. `grow`, its only
  caller outside the tests, passes whole pages.
- It assumes nothing about the prior contents: every read-modify-write ends in a known size
  and flag.
- Its `coalesce_block` does nothing: both neighbours are fences, so it writes nothing, emits
  nothing and uses no fuel.
- `grow`'s `size + 48`, rounded up to a page, can wrap (`2^64 - 48` would map 0 bytes). The
  theorem takes `growSize_spec`'s bound, which both callers meet.

**Design.** `Mem/Layout.lean`, over any memory with the laws:
```lean
-- Sketch.
structure Arena where  base : Addr;  len : Addr;  blocks : List Addr
structure Layout (m : σ) (as : List Arena) : Prop where
  tiled    : ∀ a ∈ as, Tiled m a.base a.len a.blocks
  placed   : ∀ a ∈ as, 65536 ≤ a.base ∧ a.base % 65536 = 0 ∧ a.len % 65536 = 0
  disjoint : as.Pairwise (ArenaDisjoint on (base, len))
def Counted (s : State σ) (as : List Arena) : Prop := s.allocated.toNat = totalSize (spans of as)
```
- `addBlock_spec`: from any memory, `add_block` returns `base + 16` and changes only the memory,
  no word of it outside the arena, which is then tiled with the one block `base + 16`, unused
  and `size - 48` bytes long.
- Each block primitive writes only inside its arena (§12 left this unstated).
- `Layout.edit`: when only one arena's bytes change and a new list tiles it, the layout holds
  with that list in its place (`Tiled.frame` and disjointness).
- `split_layout`, `shift_layout`, `merge_layout`, and for the flag writes, which the model runs
  on the memory, `setUsed_layout` and `setUnused_layout`.
- `grow_spec`: for an answer of `os::map` as §2 assumes it (page-aligned, disjoint from every
  arena, in the address bounds), the new arena joins the layout and the counter; the log gains
  `map t`. `grow_none`: without an answer nothing changes.
- For step 4: a block belongs to one arena only, and no sentinel word lies in an arena.
- `_needs_` theorems by `decide +kernel`: `add_block` without 96 bytes or a multiple of 16;
  `grow` without the size bound, or with an answer overlapping an arena; `split` on two
  overlapping arenas. A hypothesis that the conclusion would only restate (an unaligned base)
  gets no witness.

**Risks, measured first.** Reading back `add_block`'s 11 nested writes (commit 2); `decide
+kernel` on a whole `grow` run and on the layout of several arenas (commit 4).

- *`add_block`'s writes* (commit 2): low. One `simp` call over `Mem/Rd.lean`'s header lemmas
  reads back all nine header fields; `Tiled.lean` with `addBlock_spec` in it compiles in 4.5 s.
- *`decide +kernel` on a `grow` run and on overlapping arenas* (commit 4, on a draft of commit
  7's theorems): low. `Layout.lean` with all of them in it compiles in 2.2 s.

**Commits.**
1. `docs(lean): plan memory layer step 3b-ii` (this section).
2. `lean: add_block lays out an arena`, with the first measurement.
3. `lean: the block primitives write only in their arena`.
4. `lean: the layout over every arena (Mem/Layout.lean)`, with the second.
5. `lean: split, shift, merge and the flag writes keep the layout`.
6. `lean: grow adds an arena to the layout`.
7. `lean: the _needs_ theorems of step 3b-ii`.
8. `docs: memory layer step 3b-ii`, then `lean: step 3b-ii consistency pass` (a fresh reviewer).
9. The pull request's number here.

**Verification.** The gates of `Lean/CLAUDE.md`, before each commit.

**Not in this change.** `Inv`'s store, tree and list parts, `attach`, `detach` and
`coalesce_block` in general (step 4); `whole_arena` and removing an arena (step 7); any change to
the model or to the Rust.

### As built

- **`add_block`** (`Mem/Tiled.lean`): `addBlockMem` names the memory after its eleven writes (a
  proof device; `addBlock_eq` shows that `addBlock` performs exactly them, then
  `coalesce_block`), `addBlockMem_tiled` and `addBlockMem_frame` are about it, and
  `coalesceBlock_of_used` shows that `coalesce_block` between two used neighbours returns its
  block, the state unchanged, with any fuel. `addBlock_spec` puts them together.
- **The write sets**: `setUsed_outside`, `setUnused_outside`, `unlink_outside`,
  `linkAfter_outside`, `splitBlock_outside` and `shiftBlock_outside`, each for every word outside
  the arena. `split_block`'s does not need its minimum size. `Tiled.prev_bound` joins
  `Tiled.next_bound`.
- **`Mem/Layout.lean`** is the plan's sketch. `disjoint` is stated on `Arena.span`, the pairs
  `Arith.lean`'s `ArenaDisjoint` and `totalSize` take. `Layout.edit` and `Counted.edit` carry the
  layout and the counter across an edit of one arena's blocks; the lifted theorems give the
  final state as an update of the first, so the fields they do not name are unchanged. They also
  give the sizes and flags of the blocks they touch, and every word outside the arena.
- **`grow_spec`** puts the new arena at the head of the ghost list; the list's order means
  nothing.
- **For step 4**: `Layout.arena_unique`, `Layout.block_unique`, `Layout.sentinels_outside`, and
  `layout_empty` (the empty tree has the empty layout).
- **The `_needs_` theorems**: `addBlock_spec_needs_min` (80 bytes, which the Rust's contract
  allows), `addBlock_spec_needs_multiple`, `grow_spec_needs_size`, `grow_spec_needs_disjoint`,
  `split_layout_needs_disjoint`. Beyond the plan: `shift_layout_needs_disjoint`.
- **Conditions without one**, because the conclusion states them again: the alignment of
  `add_block`'s base and the address bound; the placement of `grow`'s answer, its starting
  layout and its starting counter; the `placed` part of every starting layout; the disjointness
  in `merge_layout`, `setUsed_layout` and `setUnused_layout`, which write only words of their
  arena's own headers, and no arena at another base shares one (`Tiled.base_eq_of_header`).
- **Departures**: none added.

**Review** (a fresh reviewer, given `block.rs`, `tree.rs`, the model files and
`CONVENTIONS.md`): no false theorem; six must-fixes, all in docs. `split_block`'s contract was
said to ask for 48 bytes, which only its call sites give (since step 3b-i); a 32-byte block was
said to be too small for an index entry, which the list's 16-byte one is not; the reason why
`merge_layout` gets no disjointness witness rested on a fact no theorem stated, now
`Tiled.base_eq_of_header`, and its list was incomplete; two rows of `CONVENTIONS.md`, a section
doc and a sentence of `README.md` were stale. Applied nits: the `_needs_` theorems state every
other condition and the failed one; `addBlockMem_frame` asks for 48 bytes, not 96; the two
theorems named `addBlock_spec` are qualified in `README.md`; `CONVENTIONS.md`'s ghost state names
the arenas. No finding was declined.

## 14. Step 4a: plan and as built

*Planned and built 2027-01-01 (PR #50). The plan as agreed comes first, then "As built".*

**Goal.** `tree.rs`'s free tree as it sits in the payloads of free blocks: `insert_counted` and
`erase_counted`, run on the view and written back (§2), write only the indexed nodes' records
and give back a valid tree. This proves §2's two obligations, and is where the heap layer's
transfer theorems are first used.

**Decision** (2027-01-01). Step 4 is two pull requests: 4a, this one; 4b, `Inv` with its three
stores, `attach`, `detach` and `coalesce_block` (theorems 4 and 5), with its own plan.

**What planning found** (the note checked against the code):
- Most write sets exist: `insertCounted_refines_frame` and `eraseCounted_refines_frame`
  (`Heap/Counted.lean`) carry a `Footprint` for the `Node` branches. The `Chain`, `Link` and
  `Promote` branches have exact result heaps, whose writes are read off the groups' rings.
- Obligation 2, as `WriteBackReadsBack` states it, asks that every pointer of every written
  record be a multiple of 8. For the sentinel's scratch `parent` word and the erased node's
  leftover record, nothing says so. The encoding needs less: every pointer below `2^64`, and the
  `parent` one a multiple of 4, for its two tag bits. Any record read from memory has that.
- `Footprint` says where the tree's writes land, not what they write, and the write-back needs
  both: each changed pointer holds the sentinel or a node of the tree.
- Records 40 bytes apart are not enough. A node's key is its block's size, 8 bytes before the
  node, so nodes 40 bytes apart could have one's record cover the other's key. The relation asks
  for 48 bytes, a record and a size word (the plan said 56, more than is needed); the headers of
  real blocks are at least 64 apart (`Tiled`).
- The sentinel is all zero until its first touch (`treeHeadPtr`), so the relation has a fresh
  case, as `ListRing` does.

**Design.**
- `Heap/Footprint.lean`: `Footprint` gains `values`: a record's `left`, `right` and `parent` are
  each unchanged, or the sentinel, or an address of `L`. Proven for the building blocks; the
  fix-ups' proofs compose them.
- `Mem/View.lean`: `WriteBackReadsBack` with the weaker hypothesis. No function of the model
  changes.
- `Mem/FreeTree.lean`, new, over any memory with the laws:
```lean
-- Sketch.
structure FreeTree (m : σ) (t : RBNode Addr) (g : Addr → List Addr) (L : List Addr) : Prop where
  tree     : a fresh sentinel and t = nil, or Heap.Tree (nodes m) treeHead t
  ordered, balanced, groups, keyed   -- the heap layer's, with key m and cmpWord
  stored   : ∀ x, Stored t g x ↔ x ∈ L
  nodup    : L.Nodup
  apart    : L.Pairwise (48 bytes apart)
  arena    : every node a multiple of 8, past the first page, its record ending below 2^63
```
- Obligation 2 from the round trip of one record, its tag bits included; obligation 1 from
  `FreeTree`.
- `treeInsert_spec`: for a node apart from all of `L` and fuel at least `L.length + 1`, the
  insert succeeds, with a `FreeTree` on `node :: L`, at most 2 rotations, none when chained, and
  no word written outside the records of `treeHead :: node :: L`.
- `treeErase_spec`: for a node of `L`, the same on `L.erase node`, at most 3 rotations, none for
  `Link` and `Promote`, and no word written outside the records of `treeHead :: L`.
- `FreeTree.frame`: a memory that agrees on the records and on the nodes' size words has the same
  `FreeTree` (step 4b needs it: a header's `prev` word is written while its block is indexed).
- `_needs_` theorems by `decide +kernel`: inserting a node whose record covers another's size
  word, or a node already indexed; erasing one that is not; a tree whose keys changed.

**Risks, measured first.** (a) `values` breaks the fix-ups' proofs instead of passing through
them. (b) The tag word's round trip (a pointer, a colour and a side in one word) is slow or
awkward on 64-bit words.

- *Risk (a)* (commit 2): low. Every proof of the fix-ups went through unchanged. The field is
  `writes`, a relation of its own (`Writes`), which the chain branches can use too.
- *Risk (b)* (commit 3): low. `tagWord_fields` takes a few lines of bitwise rewriting and a case
  split on the two tags. Obligation 2 is a module of its own, `Mem/WriteBack.lean`, which checks
  in under 2 seconds.

**Commits.**
1. `docs(lean): plan memory layer step 4a` (this section; §5's row 4 split).
2. `lean: footprints say what the tree writes`, with risk (a).
3. `lean: the write-back reads back` (obligation 2), with risk (b).
4. `lean: the free tree on memory (Mem/FreeTree.lean)`.
5. `lean: insert and erase write within the indexed nodes` (obligation 1).
6. `lean: insert_counted keeps the free tree`.
7. `lean: erase_counted keeps the free tree`.
8. `lean: the _needs_ theorems of step 4a`.
9. `docs: memory layer step 4a`, then `lean: step 4a consistency pass` (a fresh reviewer).
10. The pull request's number here.

**Verification.** The gates of `Lean/CLAUDE.md`, before each commit.

**Not in this change.** `Inv`, the cached block, the list as a store, `attach`, `detach` and
`coalesce_block` (4b); the searches (step 5); any change to what the model computes or to the
Rust.

### As built

- **The heap layer's part is a module of its own, `Heap/Multi.lean`**, which the plan did not
  foresee. `MultiTree` gathers the tree, its order, its balance, its groups and their keys.
  `MultiTree.insert` and `MultiTree.erase` say that the counted operations keep it, whichever
  branch they take, and what they write: no record but the sentinel's, the inserted node's and the
  stored nodes', and in them no new pointer but null or one of their addresses
  (`insertCounted_writes`, `eraseCounted_writes`).
- **Obligation 2** is `writeBack_readsBack` (`Mem/WriteBack.lean`), for records that share no
  word and can be encoded (`Encodable`). `encodable_readRec` and `encodable_of_writes` give the
  second for what the tree writes.
- **Obligation 1** is `insertWritesWithin` and `eraseWritesWithin` (`Mem/FreeTree.lean`), after
  the sentinel's first touch.
- **`FreeTree`** has four fields: `state` (a fresh sentinel and an empty tree, or `MultiTree`
  on the view), `stored`, `apart` and `arena`. The sketch's `nodup` follows from `apart`
  (`nodup_of_nodesApart`). `arena` is `NodeAt`, which step 4b has to give for a block's payload.
- **`treeInsert_spec`** and **`treeErase_spec`** are as planned, and so is **`FreeTree.frame`**.
  The fuel they ask for is the number of indexed nodes (one more for an insert), which bounds
  the tree's depth (`FreeTree.depth_le`).
- **The `_needs_` theorems**: `treeInsert_spec_needs_apart`, `_needs_fresh`, `_needs_page`,
  `_needs_aligned`, `_needs_fits`, `_needs_freeTree`; `treeErase_spec_needs_member`,
  `_needs_freeTree`; `FreeTree.frame_needs_sizes`; `writeBack_readsBack_needs_apart`,
  `_needs_encodable`. For the two specs, what fails is `Holds`, `FreeTree` without its conditions
  on `L` itself, so that no theorem only restates the hypothesis it drops. Their starting memories
  are runs of the model, which the specs prove to hold the free tree; for the two
  `_needs_freeTree`, such a run with one size overwritten, which holds none.
- **Not shown needed**: the records of `FreeTree.frame`, which hold the tree itself, and the
  hypotheses of `insertWritesWithin` and `eraseWritesWithin`.
- **Departures**: none added. The write-back's is settled: a record it rewrites unchanged keeps
  its five words (`writeBack_keeps`).

**Review** (a fresh reviewer, given `rbtree.rs`, `tree.rs`, `tag.rs`, `block.rs`, the model and
`CONVENTIONS.md`): no false theorem; the eight insert and erase counterexamples, rerun on copied
data, fail as their docs say. Two must-fixes. `insertWritesWithin` asked for a whole `NodeAt`
where a real address other than the sentinel is enough, and the docs claimed every hypothesis
shown needed; this section said of all the `_needs_` theorems what holds of the specs' only.
Applied nits: `writeBack_keeps`, which the departure rested on without a theorem; `Writes` speaks
of the pointers that change, not of every one written; the fresh case asks for a null right child
word, not an all-zero sentinel; step tags.

## 15. Step 4b: plan and as built

*Planned and built 2027-01-01, PR #51. The plan as agreed, then "As built".*

**Goal.** The invariant `Inv` (§3) with its three stores of free blocks, and theorems 4 and 5:
`attach`, `detach` and `coalesce_block` keep it. It joins what steps 3a (`ListRing`), 3b
(`Layout`, `Counted`) and 4a (`FreeTree`) prove separately, on the one memory they share.

**Decisions** (2027-01-01). One pull request. It also corrects the doc comment of `Tree` in
`tree.rs` and of its twin in `tree.zig` (comments only).

**What planning found** (the note and the Rust's docs checked against the code):
- "Every free block is in exactly one store" is false in mid-operation. `alloc` splits an
  extracted block and attaches the remainder before `set_used`, so `attach` runs while another
  free block is in no store. `realloc` and `realloc_aligned` merge a used block into a detached
  free one. The invariant therefore takes a list of free blocks *in hand*, and "no two neighbours
  both free" is relative to it.
- `Tree`'s doc comment says that every path that splits a block runs it through `coalesce_block`
  first. Five operations attach a remainder or padding directly (§1), which is right because its
  neighbours are used or in hand.
- `coalesce_block`'s contract does not say that a free neighbour must be indexed. `Inv` with only
  its argument in hand says it.
- `Tiled.frame` asks for a whole arena unchanged, where the stores write in payloads: a version
  that asks only for the header words is needed. `ListRing` has no frame theorem yet.
- Two rows of `CONVENTIONS.md` promised for this step that a case is unreachable in every run,
  which takes the induction of step 6a.

**Design.** `Mem/Stores.lean`, new: separation, `Inv`, `attach`, `detach`. `Mem/Coalesce.lean`,
new: theorem 5. Both over any memory with the laws.
```lean
-- Sketch. `as`: the arenas; `xs`: the list's nodes; `hand`: free blocks in no store.
def held (s) (xs hand) : List Addr :=           -- headers of every free block
  s.mr.toList ++ s.indexed.map headerOf ++ xs.map headerOf ++ hand
def Coalesced (m) (as) (hand) : Prop :=         -- of two free neighbours, one is in hand
  ∀ a ∈ as, ∀ b ∈ a.blocks, used m b = false → used m (next m b) = false →
    b ∈ hand ∨ next m b ∈ hand
structure Inv (s : State σ) (as : List Arena) (xs hand : List Addr) : Prop where
  layout    : Layout s.m as
  counted   : Counted s as
  tree      : ∃ t g, FreeTree s.m t g s.indexed
  list      : ListRing s.m xs
  stored    : ∀ b, b ∈ held s xs hand ↔ b is a real block of `as`, unused
  once      : (held s xs hand).Nodup
  large     : every node of s.indexed is mem b with 256 < size b
  small     : every node of xs is mem b with size b ≤ 256
  coalesced : Coalesced s.m as hand
```
- *Separation*: a real block's payload overlaps no header, no other block's payload, in any
  arena, and no sentinel. Frames for `Layout` (header words only) and `ListRing` follow.
- `inv_empty`: `Tree::new()` satisfies `Inv` with nothing in hand.
- `attach_spec`: from `Inv s as xs (bl.toList ++ hand)`, with `Coalesced` already true relative to
  `hand`, `attach bl` succeeds and gives `Inv s' as xs' hand`, `bl` cached.
- `detach_spec`: for a stored block `b`, `detach b` succeeds and gives `Inv s' as xs' (b :: hand)`.
- Both change no header and no word of a used block's payload (for theorem 8, step 6a).
- `coalesceBlock_spec`: from `Inv s as xs [b]`, `coalesce_block b` succeeds and returns a free
  block `c` with `Inv s' as' xs' [c]`, where `as'` has `c` in place of the run around `b`. Both
  neighbours of `c` are used, so the run is maximal; the `merge` events are next first, then
  previous; no word of a used payload changes.
- `_needs_` theorems by runs of the model: attaching a block already stored; attaching next to a
  stored free block; detaching a block in hand; coalescing when a free neighbour is in no store.

**Risks, measured first.** (a) Separation across arenas makes `omega`'s goals too large or slow.
(b) `held`, a list in four parts, makes each move between stores a long permutation proof.

**Commits.**
1. `docs(lean): plan memory layer step 4b` (this section).
2. `lean: payloads and headers do not overlap`, with risk (a).
3. `lean: the invariant of the three stores`, with risk (b).
4. `lean: attach keeps the invariant`.
5. `lean: detach keeps the invariant`.
6. `lean: coalesce_block returns the maximal free run`.
7. `lean: the _needs_ theorems of step 4b`.
8. `docs: state the free-block invariant as the code keeps it` (`tree.rs`, `tree.zig`).
9. `docs: memory layer step 4b`, then `lean: step 4b consistency pass` (a fresh reviewer).
10. The pull request's number here.

**Verification.** The gates of `Lean/CLAUDE.md`, before each commit; for commit 8, also those of
the two ports that a comment can affect.

**Not in this change.** The searches (step 5); `split`, `shift`, `grow`, `set_used` and
`set_unused` lifted to `Inv`, the public operations and the induction (steps 6a and 6b); `purge`
(step 7); any change to what the model computes or to the ports' code.

**As built** (2027-01-01).
- **The risks, measured first.** Neither came true. (a) `omega` proves the separation across
  arenas directly, from one lemma about a block and any header (`Layout.clear`). (b) Counting
  occurrences (`List.perm_iff_count`) proves each move between the stores in two lines. No
  fallback was needed.
- **`Inv`** is as sketched; `Coalesced` speaks of the real blocks (`Real`) rather than of each
  arena's list. `Inv.move` gives it for a state that holds the same blocks, moved between the
  stores and the hand, and is what both specs end on.
- **`attach_spec`** and **`detach_spec`** are as planned, with their events (`Attached`,
  `Detached`). The fuel is the number of indexed nodes, one more for `attach`, as for the tree's
  insert and erase.
- **What both keep** is more than planned: every word of the payload of a block that was in no
  store (`KeepsPayloads`), not only of the used ones. When `realloc` grows into the previous
  block, the data it has yet to move lies in a free block in hand while the next one is detached.
- **`merge_inv`**, which the plan did not foresee: `merge` keeps `Inv` when neither the absorbed
  block nor the absorbing one is in a store. `realloc` and `realloc_aligned` merge this way too:
  a detached next block into a used one, and a used block into a detached previous one.
- **`coalesceBlock_spec`** is as planned. What it keeps of the used blocks is `UsedKept`: each is
  still a real block, used, of the same size, with the same payload words.
- **The `_needs_` theorems**: `attach_spec_needs_hand`, `detach_spec_needs_stored`,
  `coalesceBlock_spec_needs_stored`, `merge_inv_needs_prev` and `merge_inv_needs_unstored`, on runs
  of the model with no indexed block, where the kernel decides the invariant.
- **Without a `_needs_` theorem**: `attach_spec`'s `Coalesced` for what stays in hand, which the
  conclusion states again, no header having changed. The plan's counterexample, attaching next to
  a stored free block, would only have restated it. Nor has the fuel, as at step 4a.
- **The doc comments** of `Tree` and of `coalesce_block` (`coalesceBlock`), in `tree.rs` and
  `tree.zig`, now say that the two invariants hold between operations, which splits are coalesced
  and which are attached directly, that a free neighbour must be in a store, and (`attach`'s
  too) that the argument must be in none.
- **Departures**: none added.

**Review** (a fresh reviewer, given `tree.rs`, `block.rs`, `list.rs`, `tree.zig`, the model and
`CONVENTIONS.md`): no false theorem; the figures in the `_needs_` docs rerun and confirmed. Three
must-fixes. The specs kept only the used payloads, too little for `realloc`'s data (above).
`merge_inv` asked for the absorbed block in hand, which excluded the merge of a used one. The new
comment of `Tree` said that only a block in hand may have a free neighbour, where of two free
neighbours at least one is in hand. Applied nits: named fields instead of positional projections
(`SameHeader`, `MergeKeeps`), `simp only` in the middle of proofs, one counting lemma
(`count_held`), the dropped condition stated in every `_needs_` theorem, and `attach`'s contract.

## 16. Step 5: plan and as built

*Planned and built 2027-01-01, PR #52. The plan as agreed, then "As built".*

**Goal.** Theorem 6: `extract` and `extract_aligned` return a block that fits, now in hand, with
`Inv` kept, or `None` only if no block in the cache or the tree fits. With it, the pointer proofs
of the tree searches they call: `lower_bound`, `upper_bound`, `succ`, `next`.

**Decisions** (2027-01-01). One pull request. It also corrects three inexact sentences in
`extract_aligned`'s comments, in `tree.rs` and in its twin in `tree.zig` (comments only).

**What planning found** (the note and the Rust's docs checked against the code):
- Theorem 6 agrees with the code, and can say more: `extract_aligned` too returns a block of the
  smallest fitting size, since its walk goes up in size and stops at the first fit.
- `succ` passes through a group's chain before it moves to the tree's next node, and
  `lower_bound` and `upper_bound` return attached nodes, so a walk misses no duplicate.
- The searches are not read-only: `head_ptr` may initialise the sentinel. `FreeTree.touch`
  covers it.
- `extract_aligned` adds `size + alignment` without a check. `alloc_aligned`'s guard makes it
  safe, so the theorem takes that guard, and a power of two, as hypotheses.
- The three sentences: "without more than `size` bytes of slack" (at least `size` bytes must
  remain after the gap); the walked range `[size, size + alignment)` (its end is included);
  "nothing in the tree is as large as `size_upper`" (larger than).
- The list of small blocks is never searched: `None` does not mean that no free block fits.

**Design.** `RB/Heap/Search.lean`, new, for any key and comparison:
```lean
-- Sketch. The order a walk follows: each attached node, then its duplicates.
def inOrder (t : RBNode Addr) (g : Addr → List Addr) : List Addr :=
  t.toList.flatMap fun a => a :: g a
-- lowerBound: the first attached node with key ≥ k, or head
-- upperBound: the first attached node with key > k, or head
-- succ: if inOrder t g = A ++ x :: B then succ fuel h x = some (B.headD head)
-- next: a member of the same group
```
`Mem/Search.lean`, new, over any memory with the laws: the same four on `FreeTree`, then
- `extract_spec`: from `Inv s as xs hand`, `extract size` succeeds, changes no header and no
  payload of a block in no store. Either it returns a block `b` of the cache or the tree, with
  `size ≤ size b` and `Inv s' as xs' (b :: hand)`; if `b` was not the cached block, that one did
  not fit, and `b` has the smallest fitting size in the tree. Or it returns `None`, no block of
  the cache or the tree fits, `Inv` holds as before and no event is logged.
- `extractAligned_spec`: the same, where a block fits if `size` bytes remain after the gap that
  aligns its own payload. The walk is an induction along `inOrder`; past it, `alignedFit` shows
  that the upper bound fits.
- `_needs_` theorems by runs. Candidates: `lowerBound` without the order; `succ` from an address
  the tree does not store; `extractAligned` without the guard, and with an alignment that is not
  a power of two.

**Risks, measured first.** (a) `succ` climbs `parent` pointers, where `Rep` is defined from the
top down. (b) The walk of `extract_aligned` runs in the state monad and touches the sentinel at
each step.

**Commits.**
1. `docs(lean): plan memory layer step 5` (this section).
2. `lean: lower_bound and upper_bound find the bounds`.
3. `lean: succ and next walk the multi-tree in order`, with risk (a).
4. `lean: the searches on the free tree in memory`.
5. `lean: extract returns the smallest fitting block`.
6. `lean: extract_aligned returns the smallest fitting block`, with risk (b).
7. `lean: the _needs_ theorems of step 5`.
8. `docs: say exactly what extract_aligned walks` (`tree.rs`, `tree.zig`).
9. `lean: step 5 consistency pass` (a fresh reviewer).
10. `docs: memory layer step 5`, then the pull request's number here.

**Verification.** The gates of `Lean/CLAUDE.md`, before each commit; for commit 8, also those of
the two ports that a comment can affect.

**Not in this change.** `purge`'s walk, which erases while it walks (step 7); `alloc`,
`alloc_aligned`, `free` and the induction (step 6a); `realloc` and the rest (step 6b); any change
to what the model computes or to the ports' code.

**As built** (2027-01-01).
- **The risks, measured first.** Neither came true. (a) One induction on `Rep` says where a step
  from any node of a subtree lands: on the next node of the subtree, or, from its last node, where
  a climb from the subtree's root does. (b) After the first touch `head_ptr` changes nothing
  (`treeHeadPtr_of_multi`), so the walk leaves the state as it is.
- **`FirstIn p l r`** (the first address of a list that satisfies a test, or `none`) states all the
  searches, at both layers, and the walk of `extract_aligned` (`extractAlignedLoop_spec`).
- **`Searched`** is the outcome both theorems share, and `SearchKeeps` what both keep: every
  header, every payload of a block that was in no store, and a tree that did not grow.
- **The alignment.** The plan asked for a power of two. The proof needs only an alignment that is
  not 0: the offset is less than any other alignment (`alignmentOffs_lt`, new in `Arith.lean`).
  That the offset lands on a multiple of the alignment does take a power of two
  (`alignmentOffs_spec`), which step 6a uses.
- **The fuel**: the tree's depth plus one for the two bounds, its depth for `succ`, and one more
  than the number of indexed nodes for `extract` and `extract_aligned`.
- **The `_needs_` theorems**: `lowerBound_spec_needs_ordered`, `lowerBound_spec_needs_keyed`, the
  same two for `upperBound_spec`, `succ_spec_needs_headNotNull`, `extract_spec_needs_inv`,
  `extractAligned_spec_needs_inv`, `_needs_guard` and `_needs_nonzero`.
- **Without a `_needs_` theorem**: `succ_spec`'s `Tree` and `Groups`, which say what the tree and
  the groups are, so the plan's `succ` from an address that is not stored has nothing to
  contradict; and the fuel, as at step 4a.
- **The comments** of `extract_aligned` (`extractAligned`), in `tree.rs` and `tree.zig`, now say
  what must remain after the padding, and that the walk includes its upper end.
- **What step 7 still needs.** `purge` erases while it walks. `succ_spec` gives the next node
  before an erase, but `detach_spec` does not relate the walk's order after it to the order
  before.
- **Departures**: none added.

**Review** (a fresh reviewer, given `rbtree.rs`, `tree.rs`, the model and `CONVENTIONS.md`): no
false theorem; the searches of the model agree with the Rust's, line by line. Two must-fixes.
`Searched`'s doc said that the stores are as before when nothing is found, which its statement did
not say of the cached block and the indexed nodes: it now does. `extract_spec`'s doc said that the
invariant needs no counterexample since the conclusion states it again, but the conclusion can hold
without it at the start: both theorems now have one. Applied nits: one lemma per branch of
`pred_or_succ`'s climb, and the wording of five docs.

## 17. Step 6a: plan and as built

*Planned and built 2027-01-01 (PR #53).*

**Goal.** Theorems 7 and 8 for `alloc`, `alloc_aligned`, `free` and the program's write, then the
headline theorem for them: from an empty `Tree`, `Inv` holds after any sequence of these that meets
the callers' contracts, and every word the program wrote in a live payload is still there. Added to
the note's theorems: **nothing leaks**, every used block is a live allocation.

**Decisions** (2027-01-01). One pull request. It includes the no-leak result, and corrects two
inexact comments of `alloc_aligned`, in `tree.rs` and in its twin in `tree.zig` (comments only).

**What planning found** (the note and the comments checked against the code):
- The model's three operations agree with `tree.rs`.
- §4's contract "a power of two above 8" asks too much: for 1, 2, 4 and 8 the offset is 0, every
  payload being a multiple of 16. Theorem 9's hand calculation keeps its own assumption.
- `shift` lengthens the block before it, which can be live. So step 4b's `UsedKept`, which keeps
  the size, is too strong here. What holds: the block is still used, at least as large, and the
  words of its old payload are the same.
- The remainder is attached without coalescing. That is right because the found block's neighbours
  are used. Once `alloc_aligned` has split the gap off, the previous one is free, so the lemma on
  the common tail may assume only that the next one is used.
- The two comments: the test `alignment_offs >= SPLIT_REMAINDER_MIN` is said to be `split_block`'s
  size precondition, which comes from the block covering `size + alignment_offs`, with `size` at
  least 40; and `extract_aligned` is said to return a block "freshly spliced" into a chain, when it
  takes the block out of its store and leaves the chain alone.

**Design.**
- `Mem/Edit.lean`, new: the layout edits lifted to `Inv`. One lemma, `Inv.relayout`, carries the
  stores to a new layout in which every stored block is as it was. From it, `split`, `shift`,
  `set_used`, `set_unused`, `grow` and the program's write.
- `Mem/Ops.lean`, new: `alloc_spec`, `allocAligned_spec`, `free_spec`. From `Inv s as xs []`, each
  succeeds and keeps `Inv` and every other used block's data. The payload returned belongs to a
  block that was not used, has at least the size asked, is aligned, and overlaps no used block's;
  `None` comes only when the request is too large, or when nothing in the cache or the tree fits
  and the OS refused. `coalesceBlock_spec` gains a clause: no block became used.
- `Mem/Run.lean`, new: the program and the induction.
```lean
-- Sketch.
inductive Op | alloc (os) (size) | allocAligned (os) (size align) | free (ptr) | write (a) (w)
structure World σ where        -- ghost state beside the model's
  s : State σ
  live : List (Addr × Nat)     -- each live payload, with the size asked for
  wrote : Addr → Option Word   -- the last word written there since the payload was allocated
-- Meets w op: the contract. A live pointer; a power of two; a write inside a live payload; an OS
--   answer on whole pages, disjoint from what the log says is mapped.
theorem run_good : Allowed fuel empty ops → 2 * ops.length ≤ fuel →
  ∃ w, run fuel ops empty = some w ∧ Good w
```
- `_needs_` theorems by runs: freeing twice, writing after a free, an alignment that is not a power
  of two, an OS answer that overlaps an arena; for the lifted edits, a block that is in a store.

**Risks, measured first.** (a) One lemma serves all six edits. (b) The kernel can run the
counterexamples, several operations long. (c) `allocAligned`'s three branches unfold in one monadic
term.

**Commits.**
1. `docs(lean): plan memory layer step 6a` (this section).
2. `lean: the layout edits keep the invariant`, with risk (a).
3. `lean: alloc keeps the invariant and every live payload`.
4. `lean: alloc_aligned returns an aligned payload`, with risk (c).
5. `lean: free returns the block to the stores`.
6. `lean: the program's writes keep the invariant`.
7. `lean: the induction over every run`, with the no-leak result.
8. `lean: the _needs_ theorems of step 6a`, with risk (b).
9. `docs: say where alloc_aligned's split precondition comes from` (`tree.rs`, `tree.zig`).
10. `lean: step 6a consistency pass` (a fresh reviewer).
11. `docs: memory layer step 6a`, then the pull request's number here.

**Verification.** The gates of `Lean/CLAUDE.md`, before each commit; for commit 9, also those of
the two ports that a comment can affect.

**Not in this change.** `realloc`, `realloc_aligned`, `resize` and the routing lemma (step 6b);
`purge` (step 7); any change to what the model computes or to the ports' code.

**As built** (2027-01-01).
- **The risks, measured first.** (a) `Inv.relayout` serves all six edits. (b) The kernel runs the
  counterexamples in seconds. Three first ran without end, for a reason of their own: a hypothesis
  quantified over every size, which `decide` tried one by one, `2^64` of them. (c) `bind_run` steps
  through a monadic run, and `alignBlock` and `carve`, the parts of `alloc_aligned` cut out as
  functions, keep its branches apart (`allocAligned_run`).
- **The alignment.** The gap is a multiple of 16 for any alignment (`alignmentOffs_mod16`, which
  used to ask for a power of two), so the invariant needs only an alignment that is not 0. The
  returned payload is aligned for a power of two (`allocAligned_spec`).
- **`Evolves`**, not the plan's `Survives`: it says what a step does to the used blocks, both ways,
  which of them it may free or write, and what it adds to the mapped regions.
- **What is mapped** (`mapped`) is read from the log, as planned, `unmap` included, for step 7.
- **`Good`** says that the invariant holds and what is live. That an allocation succeeds, and why it
  may not, is said by `alloc_spec` and `allocAligned_spec`.
- **The `_needs_` theorems**: for the edits, `split_inv_needs_unstored`, `shift_inv_needs_prev`,
  `_needs_hand`, `setUsed_inv_needs_hand`, `setUnused_inv_needs_used`, `_needs_real`,
  `write_inv_needs_used`, `_needs_real`; for the operations, `alloc_spec_needs_inv`,
  `allocAligned_spec_needs_inv`, `_needs_power`, `_needs_nonzero`, `free_spec_needs_inv`; for the
  runs, `run_good_needs_live`, `_needs_inside`, `_needs_nonzero`, `_needs_answer`. The fuel has
  none, as before.
- **The comments** of `alloc_aligned` and `realloc_aligned` in `tree.rs` and `tree.zig` say where
  `split_block`'s precondition comes from, and that taking a block out of its store leaves the
  arena's chain alone. `realloc_aligned`'s said that the block was detached from that chain.
- **Departures**: none added.

**Review** (a fresh reviewer, given `tree.rs`, `block.rs`, the model, this note and
`CONVENTIONS.md`): no false or vacuous theorem, and the model agrees with the Rust's code branch by
branch. Five must-fixes, all applied: two docs said where the remainder and the gap go, which their
theorems do not state; `run_good`'s doc cited the wrong theorem for "every used block is live";
four `_needs_` theorems left out conditions; `setUnused_inv` had none for a real block. Of the
nits, one declined: `Meets` constrains the OS's answer even when the operation does not ask, which
its doc now says; such a run can be given `None`.

**What step 6b needs**, from the review.
- A composition of `Evolves` for three steps, each with a block of its own: `realloc`'s fallback
  allocates, copies and frees.
- The words of the free block in hand kept by `shift_inv` and `alignBlock_spec`: when
  `realloc_aligned` grows into the previous block, the old data lies there.
- `merge` of a used block into a free one, and of a free block into a used one, on the whole
  invariant: `absorb_next` takes the block in hand.
- In `World`, growth in place clears `wrote` on the bytes it adds, and a move carries the data.
- Fuel for three insertions, not two, in `realloc_aligned`'s fallback.
- The fallback passes on a size already normalized, which `alloc` normalizes again: one more case
  to check against `MAX_ALLOCATION`.

## 18. Step 6b: plan and as built

*Planned and built 2027-01-01 (PR #54).*

**Goal.** Theorems 7 and 8 for `realloc`, `realloc_aligned` and `resize`; the headline theorem
extended to them; the routing lemma (decision 1).

**Decisions** (2027-01-01). One pull request. It corrects the doc comments of `realloc`,
`realloc_aligned` and `resize` in `tree.rs` and `tree.zig` (comments only). It models the copy that
`Orisnik::realloc_aligned` makes when it moves a misaligned tree allocation to another one, and
proves that the data arrives.

**What planning found** (the note and the comments checked against the code):
- The model's three functions agree with `tree.rs`, and `Mem/Route.lean`'s `reallocAligned` with
  `orisnik.rs`, but for the copy it leaves out.
- §17's list says that nothing covers the `merge` of a used block. `merge_inv` does, in both
  directions, with the payload absorbed; what is missing is what it does to the used blocks
  (`Evolves`).
- `split_inv`, `shift_inv` and `alignBlock_spec` say nothing of the words of the free block in hand.
  In `realloc_aligned`'s move, the live data lies there.
- The copies move words of 8 bytes. A model write at an address that is not a multiple of 8 is not
  the machine's, and a move would lose it: the contract of a write (`Meets`) gains this condition.
- The fallback of `realloc_aligned` can index three more nodes, one more than any operation so far.
- The fallback normalizes the size a second time. `MAX_ALLOCATION` is 15 modulo 16, so a request
  just below it rounds above it, and the inner `alloc` returns `None`.
- The comments: `resize`'s omits that it shrinks the block; the two others say "in place" of a
  growth into the previous block, which moves the data.

**Design.**
- `Mem/Edit.lean`: the payload clauses missing above; what `merge` does to the used blocks; two
  compositions of `Evolves`; `copyWords_inv`, a copy into a used block.
- `Mem/Realloc.lean`, new: the code common to the three operations cut into proof devices (shrink,
  grow into the next block, grow into the previous one), then `realloc_spec`, `reallocAligned_spec`
  and `resize_spec`. A reallocation returns a used block's payload, of at least the new size, that
  holds the first bytes of the old one, as many as the smaller of the old block and the new size;
  or `None`, with the old allocation as it was, and the reason.
- `Mem/Run.lean`: the three operations join the runs. A live pair becomes the new one, and the words
  the program wrote go with it, as far as both sizes reach.
- `Mem/Route.lean`: the copy from tree to tree, whole words and then the last partial word, in
  little-endian order (a new departure).
- `Mem/Router.lean`, new: the routing lemma, and for any live tree pointer, aligned or not, an
  answer from the tree that is aligned and holds the data, byte by byte. The copies from or to a
  bucket and `calloc`'s zeroing stay a departure: for the tree they are writes inside a live
  allocation, which the runs allow.
- `_needs_` theorems: reallocating and resizing through a freed pointer, a write that is not at a
  word's address, an alignment of 0, an OS answer that overlaps, an unaligned pointer, an alignment
  that is not a power of two, a copy between ranges in the wrong order, and the invariant.

**Risks, measured first.** (a) The payload clauses, on which the data of a move in place rests.
(b) The growth into the previous block as one monadic run. (c) The last partial word, without
`bv_decide`.

**Commits.**
1. `docs(lean): plan memory layer step 6b` (this section).
2. `lean: the layout edits keep the payload in hand`, with risk (a).
3. `lean: a copy into a live block keeps the invariant`.
4. `lean: resize keeps the payload where it is`.
5. `lean: realloc keeps the data`, with risk (b).
6. `lean: realloc_aligned returns an aligned payload`.
7. `lean: the induction with realloc, realloc_aligned and resize`.
8. `lean: the router's copy from tree to tree`, with risk (c).
9. `lean: the routing lemma of realloc_aligned`.
10. `lean: the _needs_ theorems of step 6b`.
11. `docs: say how realloc and resize use the neighbours` (`tree.rs`, `tree.zig`).
12. `lean: step 6b consistency pass` (a fresh reviewer).
13. `docs: memory layer step 6b`, then the pull request's number here.

**Verification.** The gates of `Lean/CLAUDE.md`, before each commit; for commit 11, also those of
the two ports that a comment can affect.

**Not in this change.** `purge` (step 7); the bucket path, and the copies from or to a bucket; any
change to the ports' code.

**As built** (2027-01-01).
- **The risks, measured first.** (a) The payload clauses are short: `split_inv` and `shift_inv`
  write no word of the payload that stays in hand, and `alignBlock_spec` inherits it. (b) The growth
  into the previous block is one run, cut in two: `gather` (the merges) and `moveTo` (the copy and
  what is left over), with the alignment between them in `realloc_aligned`. (c) The last partial
  word is a proof on bits (`mergeLow_low`).
- **`Mem/Edit.lean`**: one composition, `Evolves.comp`, for any two steps, not two; `trans` and
  `after` follow from it. A copy is `copyWords_inv` (the invariant), `copyWords_rd` (what it brings,
  for which the order of the ranges matters) and `copyWords_frame` (what it leaves).
- **`Mem/Realloc.lean`**: `shrinkTo`, `growNext`, `gather`, `moveTo` and `moveOut`, proof devices,
  with one lemma each, and the operations shown equal to them. `freeMoved_spec`, the end of a move,
  serves the router's too. `putBack_spec`, in `Mem/Ops.lean`, is cut out of `free_spec`: a shrink
  puts its remainder back the same way.
- **What a reallocation returned** (`Moved`) is as planned, and the specifications also say when the
  pointer stays: when the block, with the next one if that is free, has the bytes.
- **`realloc` asks less of the OS** than `Meets`: an answer matters only if the normalized size is
  at most `MAX_ALLOCATION`. The router needs that, as it passes on `realloc_aligned`'s condition.
- **`resize`** keeps every word still in the block, up to the size returned. Nothing bounds that
  size from above: a remainder too small to split off stays in the block.
- **That a copy goes down** (§4, theorem 7) is used in the proof of `moveTo_spec`, not stated by the
  operations' theorems, which say that the data arrives.
- **The runs** ask for a fuel of three per operation.
- **`Mem/Router.lean`**: the routing lemma replaces `Tree::realloc_aligned` in the router by any
  function that agrees with it on aligned pointers, and gets the same router
  (`reallocAligned_only`). `Orisnik.reallocAligned_spec` holds for any alignment, 8 and below
  included; only its alignment clause asks for a power of two.
- **The `_needs_` theorems**: `copyWords_rd_needs_order`; `resize_spec_needs_inv`,
  `realloc_spec_needs_inv`, `reallocAligned_spec_needs_inv`, `_needs_aligned`, `_needs_power`,
  `_needs_room`; for the runs, `run_good_needs_live_realloc`, `_live_reallocAligned`,
  `_live_resize`, `_needs_word`, `_needs_nonzero_reallocAligned`, `_needs_answer_allocAligned`,
  `_needs_answer_realloc`, `_needs_answer_reallocAligned`; for the router,
  `reallocAligned_only_needs_power`, `copyBytes_rd_needs_dst`, `_needs_src`, `_needs_apart`, and
  `Orisnik.reallocAligned_spec_needs_tree`, `_needs_answer`, `_needs_nonzero`, `_needs_power`. The
  fuel has none, as before.
- **The comments** of the three operations in `tree.rs` and `tree.zig` say how each uses the
  neighbours, when the data moves, and that `resize` also shrinks.
- **Departures**: one added, the byte order of the router's last partial word (little-endian). The
  one on the router's copies is now only on those from or to a bucket.

**Review** (a fresh reviewer, given `tree.rs`, `orisnik.rs`, the model, this note and
`CONVENTIONS.md`): no false or vacuous theorem, and no difference between the model and the Rust.
Five must-fixes, all applied. `realloc_spec` did not say when the pointer stays, so a `realloc` that
always moved would have met it. `copyWords_rd` and `Orisnik.reallocAligned_spec` asked for a
condition that part of their conclusion does not need. Two docs cited theorems on the OS's answer
that did not exist. `MovedBytes` said that `None` changes nothing, more than it states. Of the nits,
one declined: the `_needs_inv` theorems say that no invariant holds afterwards, and leave the damage
to their docs.

**What step 7 needs**, from the review.
- **A bound on the front fence** (§4, theorem 9): at most 40 bytes, or `purge` would skip an idle
  arena of one page. `Evolves` speaks of real blocks only, so this is a clause to add to `GoodAt`,
  or an invariant of the runs of its own, carried through `allocAligned_spec` and
  `reallocAligned_spec`, whose `shift` can lengthen the fence. The hand calculation in §4 takes
  alignments that are powers of two; the runs ask only that they are not 0. The reviewer evaluated
  the alignments from 0 to 399: from the first payload of an arena, the only shift is of 32 bytes,
  and none follows it. That is evidence, not a proof.
- **A lemma that takes an arena out of `Inv`**, its blocks out of the stores.
- Ready: `Evolves` with nothing excepted and nothing added, `mapped`, which handles `unmap`, and
  `step_good`, if `purge` indexes at most three more nodes.

## 19. Step 7: plan and as built

*Planned and built 2027-01-01 (PR #55).*

**Goal.** Theorem 9: `purge` unmaps exactly the arenas that are one free block, misses none, and
keeps the invariant and the program's data. `purge` then joins the runs, which completes the memory
layer.

**Decisions** (2027-01-01). One pull request. The proof shows that no result depends on what an
unmapped arena's words become, inside `purge` and between two operations: the model leaves them in
place, where the program would fault. The comments on `min_purgeable` in `tree.rs` and `tree.zig`
are corrected (comments only).

**What planning found** (the note and the comments checked against the code):
- The model's `purge` agrees with `tree.rs`.
- **The bound on the front fence needs no power of two**, which §4 and §18 assume. If a payload is
  32 modulo 64, the gap is a multiple of 32; if it is 0 modulo 64, a multiple of 64; for any
  alignment. A shift is of fewer than 56 bytes, so an arena's first block moves by 32 bytes once,
  then never. The contracts of the runs stay as they are.
- The bound is a fact about the ghost layout: an arena's first block starts 16 or 48 bytes after its
  base. That is stronger than the clause "every arena has a block" of `Evolves`, and replaces it.
- The three branches of `erase_counted` name the tree and the groups they leave, so the order of a
  walk after an erase can be read from them; `MultiTree.erase` hides them.
- The comments on `min_purgeable` say that the smallest free block that is a whole arena is a page
  less two fences and a header. The constant also subtracts a `FreeNode`, and the smallest block has
  65,456 bytes, as the fence can hold 32: the margin is what makes the filter right.

**Design.**
- `RB/Heap/Multi.lean`, `Mem/FreeTree.lean`, `Mem/Stores.lean`: erasing a node takes it out of the
  walk and leaves the order of the others, for `erase_counted`, then for `detach`.
- `Arith.lean`, `Mem/Edit.lean`, `Mem/Ops.lean`: the gap modulo 32 and 64; the clause on the first
  block, carried by `Evolves`.
- `Mem/Purge.lean`, new. `whole_arena` finds the free block that is alone in its arena, and the
  arena's base and length. An arena leaves the invariant, whatever its words become. `purge_spec`,
  on `purge` with an arbitrary change to an arena's words when it is unmapped (a proof device).
- `Mem/Run.lean`: `purge`, and a write by something else than the program or Oris, outside what is
  mapped, join the runs. Once everything is freed, `purge` leaves nothing mapped.
- `_needs_` theorems: the invariant, the bound on the fence, and where an outside write may be.

**Risks, measured first.** (a) The order after an erase, where a node with two children is replaced
by its successor. (b) The new clause in every proof about `Evolves`. (c) The successor read before
an arena is unmapped, still right after it.

**Commits.**
1. `docs(lean): plan memory layer step 7` (this section).
2. `lean: an erase keeps the walk's order`, with risk (a).
3. `lean: an arena's first block stays near its base`, with risk (b).
4. `lean: a whole arena leaves the invariant`.
5. `lean: purge returns every idle arena`, with risk (c).
6. `lean: the induction with purge and outside writes`.
7. `lean: the _needs_ theorems of step 7`.
8. `docs: say why min_purgeable's margin is enough` (`tree.rs`, `tree.zig`).
9. `lean: step 7 consistency pass` (a fresh reviewer).
10. `docs: memory layer step 7`, then the pull request's number here.

**Verification.** The gates of `Lean/CLAUDE.md`, before each commit; for commit 8, also those of the
two ports that a comment can affect.

**Not in this change.** `release_idle_on_drop` (decision 3); `Buckets::purge` and the bucket path;
any change to the ports' code.

**As built** (2027-01-01).
- **The risks, measured first.** (a) The walk after an erase is the old one less the erased node, in
  all three branches (`MultiTree.erase`, `treeErase_spec`, `detach_spec`). (b) The clause on the
  first block replaced the old one in every proof about `Evolves` with no new argument but
  `alignBlock_spec`'s. (c) The successor read before the erase is the next node of what is left.
- **`Arith.lean`**: `alignmentOffs_modPow`, the gap modulo any power of two, of which
  `alignmentOffs_mod16` is now a case; `alignedShift_front`, a first block moves once, by 32 bytes.
- **`Mem/Edit.lean`**: `Near` and `Arena.Fronted`, and `Evolves.fronts` in place of
  `Evolves.blocks`. `shift_inv` takes the one condition it needs for that.
- **`Mem/Purge.lean`**: `wholeArena_eq`, `Inv.unmap`, `purgeLoopWith_spec` (the walk, by induction
  on the nodes left to visit) and `purge_spec`, whose conclusion is a structure, `Purged`. Its fuel
  is two more than the number of indexed nodes: the flush may index one.
- **Unmapped memory.** `purgeWith scrub` is `purge` with each arena's words changed by `scrub` when
  it is unmapped; the proof is for every `scrub`, and `purgeWith_id` says that `purge` is the one
  that changes nothing. In the runs, `Op.outside` writes any word past the sentinels and outside
  what is mapped (`Inv.elsewhere`). What is shown is that the guarantees hold whatever those words
  are, and that `purge` writes in no arena it has unmapped. That it reads none is not stated.
- **Beyond the plan**: `Unmapped`, the calls to the OS, each region once; `attach` and `detach`
  write nothing outside the arenas and the sentinels (`KeepsOutside`); and `Good.purge`, after
  `purge` each region still mapped holds a live allocation, from which `Good.purge_all` follows.
  `GoodAt.idle_or_live` carries it, and `Good.no_leak` too.
- **The `_needs_` theorems**: `shift_inv_needs_near`; `purge_spec_needs_inv`,
  `purge_spec_needs_fronts`, `purgeWith_spec_needs_scrubs`; `run_good_needs_unmapped`,
  `run_good_needs_past_sentinels`. The fuel has none, as before.
- **The comments** on `min_purgeable` in `tree.rs` and `tree.zig` say that the smallest whole-arena
  block has 65,456 bytes, and which margin covers the 32 bytes of a shift.
- **Departures**: none added. The one on `os::unmap` is discharged.

**Review** (a fresh reviewer, given `tree.rs`, `rbtree.rs`, the model, this note and
`CONVENTIONS.md`, and asked for a wrong `purge` that meets the theorems): no unsound proof, and no
difference between the model and the Rust. It found two such `purge`s, and compiled both: one that
unmaps a region twice, since the theorem read the log through `mapped` only, and one that writes in
an arena after unmapping it. `Purged` now rules both out. `Op.outside` lacked the multiple of 8 that
the program's writes have: 4 bytes before a region, a write reaches into it on the machine, and not
in the model. The stale lines it listed are updated, and its other remarks, on wording and on
proofs, applied.

**The layer is complete.** What stays outside it is in §8, with `Drop` (`release_idle_on_drop`,
decision 3).
