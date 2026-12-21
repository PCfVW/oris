# Design note — the memory layer (`tree.rs`'s invariants)

*Status: proposed, 2026-12-21. Nothing is agreed yet: §6 lists the questions to settle before
step 1, and §7 will record the decisions.*

*Numbering.* As in `heap-layer.md`: "step N" is a row of §5's plan, and "§4, theorem N" an item
of §4's list. A step of the heap layer is always called "the heap layer's step N".

The heap layer proves that `rbtree.rs`'s pointer code keeps a tree of free nodes ordered and
valid. It takes the nodes as given: where they live, what their keys mean and who calls
`insert_counted` and `erase_counted` are `tree.rs`'s business, and `README.md` lists them as not
yet proven. This layer proves `tree.rs` itself, the large-allocation path. It covers how blocks
are laid out in an arena, how they are split, shifted and coalesced, the three stores of free
blocks, the best-fit searches, and the public operations built from them. Its headline theorem
is the induction that `README.md` says no theorem states yet: from an empty `Tree`, every
sequence of calls that meets the operations' contracts keeps the whole state valid.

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
- **Every state transition emits a `letopis` event** (`chronicle!`): `map t`, `unmap`, `split`,
  `shift`, `merge`, `tree+`/`tree-` (with the branch and the rotation count), `list+`/`list-` and
  `mr`. `examples/traces/EVENTS.md` lists where each one is emitted.

## 2. Modelling decisions (proposed)

| Question | Proposal | Why |
|---|---|---|
| Memory | **One word-addressed memory**, `Mem := Addr → Word`, holding headers, list links and tree nodes alike (§6, question 1) | §1: the tree's nodes live in block payloads, and a header write can land where a node was. The heap layer's `Heap := Addr → NodeRec` cannot express two objects overlapping, so on its own it cannot show that no write lands on a live one. |
| The tree inside it | A view `nodes : Mem → Heap`, reading the five words at an address (the tagged `parent` word decoded as `tag.rs`'s `TaggedPtr` does). A tree operation is the heap layer's function run on the view and written back where it wrote. | The heap layer's theorems then apply to the view. **Two obligations are new** (step 2a states them, step 4 proves them): a write set for each counted operation, which the heap layer proves only for the fix-ups and the `Node` branches (`Heap/Footprint.lean`), the rest being the sentinel, the tree, the groups and the inserted node; and that write-back and view commute when node records do not overlap (records 8 bytes apart share words, so the nodes must be at least 40 bytes apart and apart from the sentinel). |
| Addresses and words | `Addr := Nat` with 0 as null, as in the heap layer; words are `BitVec 64`. Each `usize` sum on a size or an address is shown not to wrap (`CONVENTIONS.md` § *Machine arithmetic*), from bounds kept in the invariant. | The heap layer's addresses are `Nat`. The header word is bit-masked (`& SIZE_MASK`, `\| BL_USED`), so it is transcribed on `BitVec`, as `Arith.lean` does. "Every arena below `2^64`" is not enough: `align_up` on an address adds `alignment - 1`, which can reach `2^63` (`Arith.lean` says the `MAX_ALLOCATION` bound does not limit it), so arenas must lie below `2^63` (§6, question 5). |
| The sentinels | The tree's and the list's sentinels get fixed addresses outside every arena, standing for the `Tree` object | In the Rust they live inside `Tree` (`rbtree.rs`, "Sentinel design"; `IntrusiveList`), never in an arena. |
| The OS | `os::map` is an input to each operation: the base it returns, page-aligned and disjoint from every arena, or `None` | The theorems hold for any such answer. The replay (§6, question 2) supplies its own. |
| Rust functions | One Lean function per Rust function, one memory write per Rust write, in the Rust's order, each `chronicle!` an event appended to a log | `CONVENTIONS.md`, transcription rule 2. The log is what the replay compares. |
| Loops | Explicit fuel, as in the heap layer, for the searches' descents and walks (`lower_bound`, `upper_bound`, `succ`, `extract_aligned`, `purge`) | Keeps the model executable, for the replay. |
| Payload contents | **Not modelled** (§6, question 3) | Only `realloc`'s and `realloc_aligned`'s copies read or write them, and only a theorem about preserved data would need them. |

## 3. The invariant

The relation says when a memory *is* a valid `Tree` state. A sketch, to be fixed at step 3:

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

1. **The size arithmetic** [step 1]. The tree path's part of what `Arith.lean` lists as not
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
2. **The block primitives** [step 3]. `split_block`, `shift_block`, `BlockHeader::unlink`
   (`merge`), `link_after` and `add_block` keep each arena tiled. Each one turns the arena's block
   list into the expected one: a block cut in two, a boundary moved, two blocks joined, a fresh
   arena of one free block.
3. **The list** [step 3]. `list.rs`'s `ListLink::link_before` and `ListLink::unlink`, under
   `push_back` and `unlink_node`, keep a ring of links whose elements are the expected list. It is
   the two-word counterpart of the heap layer's chains (the heap layer's step 4b).
4. **`attach` and `detach`** [step 4]. They keep `Inv`, its `stores`, `tree` and `list` parts
   included, moving one block between the stores as §1 says. On the tree they act as the heap
   layer's transfer theorems say, which is where those theorems are finally used.
5. **`coalesce_block`** [step 4]. It returns the block covering the maximal free run around its
   argument. It merges next before previous, which is the order the cross-port invariant counts
   (`merge` events). With the direct attaches of §1, it keeps `coalesced`.
6. **The searches** [step 5]. This needs pointer code the heap layer did not cover:
   `lower_bound`, `upper_bound`, `succ` and `next`, proven against `RBNode` list operations
   (bounds, the in-order successor with duplicates first).
   - `extract` returns a stored block that fits: the cached block if it fits, otherwise a block
     of the smallest fitting size in the tree. It returns `None` only if no block in the cache
     or the tree fits.
   - `extract_aligned` is the same with alignment offsets. That it never misses a fitting block
     relies on every block bigger than `size + alignment` fitting (theorem 1).
7. **The public operations** [steps 6a, 6b]. What each guarantees:
   - `alloc` and `alloc_aligned` return a used block's payload, at least the size asked for and
     aligned, disjoint from every other live allocation, or `None`;
   - `free` returns the block to the stores;
   - `realloc` and `realloc_aligned` return `None` with the allocation unchanged, or a payload of
     at least the new size: the same one (shrinking, or growing into the next block), the
     previous block's (aligned) payload (growing into it), or a fresh allocation;
   - `resize` keeps the payload where it is and returns its resulting size, at least the request
     if and only if it could grow.

   Each keeps `Inv`. Then the headline theorem: **from an empty `Tree`, `Inv` holds after any
   sequence of calls that meets the callers' contracts**: a pointer that this `Tree` returned and
   that is still live at `free`, `realloc`, `realloc_aligned` and `resize`; an alignment that is
   a power of two above 8 (`orisnik.rs` sends smaller ones to the unaligned path); and, at
   `realloc_aligned`, a pointer already aligned to it. Requests above `MAX_ALLOCATION` need no
   hypothesis: they return `None` before touching anything. As `CONVENTIONS.md` § *Statements say
   what the doc says* asks, each hypothesis about the starting state gets a `_needs_` theorem.
8. **`purge`** [step 7]. Its walk visits every tree block at least `min_purgeable` in size exactly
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

## 5. Plan and checkpoints

As in the heap layer, the model is written and cross-checked before anything is proven about it.
One pull request per step, each finished as `CONVENTIONS.md` § *Finishing a step* says.

| Step | Content | Checkpoint |
|---|---|---|
| 0 | This note, agreed (§7) | Decisions recorded |
| 1 | Theorem 1, in `Arith.lean`; the address bound (§6, question 5) | `Arith.lean`'s "not modelled yet" list loses the tree path's items |
| 2a | The model: memory, the views, the primitives, the list, the tree searches, and every `tree.rs` function above, executable, with events; the write-back's two obligations stated (§2) | `lake build --wfail` and the audit pass |
| 2b | The cross-check (§6, question 2), in CI | Every trace of the corpus replays to its record's tree lines |
| 3 | `Inv`'s layout parts; theorems 2 and 3 | — |
| 4 | `Inv`'s store, tree and list parts; theorems 4 and 5; the write-back's obligations | The heap layer's transfer theorems used |
| 5 | Theorem 6, with the tree searches' pointer proofs | — |
| 6a | Theorem 7 for `alloc`, `alloc_aligned`, `free`; the induction, with its `_needs_` theorems | `README.md`'s "no theorem states that induction" removed |
| 6b | Theorem 7 for `realloc`, `realloc_aligned`, `resize` | — |
| 7 | Theorem 8 | — |

## 6. Questions to settle

1. **One memory, or separate maps?** Proposed: one word memory with the tree as a view (§2).
   - The alternative keeps three maps, one per kind of object (headers, list links, the heap
     layer's `Heap`), and adds a disjointness proof obligation to every write. It reuses more
     directly, but a write that clobbered a live node would go unseen unless that obligation is
     stated exactly right.
   - With one memory, a clobber breaks `Inv`, and the proof cannot go through.
2. **How to cross-check the model?** Proposed: **replay the trace corpus** (`examples/traces/`:
   22,084 operations in 19 traces, 21 of them `purge`; 7,488 entries have tree lines) and require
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
   - Proposed in: `realloc`, `realloc_aligned` and `resize` (step 6b), and `purge` (step 7).
   - Proposed out: payload contents, so no theorem that `realloc` preserves the data (it could
     come later, with bytes added to the model).
   - Out: `release_idle_on_drop` (`Drop`).
4. **Is `orisnik.rs`'s routing part of this layer?** Proposed: only as far as the replay needs it.
   Its theorems (which requests reach the tree, the guard's `inflate`) belong with the bucket path,
   a tier of its own after this one.
5. **The address bound.** `align_up(addr, alignment)` computes `addr + alignment - 1` unchecked
   (`align.rs`'s `round_up`). The alignment is a power of two no larger than `MAX_ALLOCATION`,
   so at most `2^63`, and the sum wraps only for an address at or above `2^63`. Proposed: a
   hypothesis on `os::map`'s answers, that every arena lies below `2^63`, which every 64-bit
   OS's user address space meets (it is below `2^47` on x86-64 and AArch64 Linux); the
   invariant carries it, and theorem 1 shows from it that no address sum wraps.

## 7. Decisions

None yet.

## 8. What stays outside the memory layer

- **`bucket.rs`**, the small-allocation path, and `orisnik.rs`'s routing (§6, question 4).
- **`Drop` and `release_idle_on_drop`**, undefined behaviour, provenance and aliasing. Miri
  remains the gate for those.
- **The OS**: `os::map` and `os::unmap` are inputs and effects, not modelled code.
- **`orisnitsa`**: as for the heap layer, the theorems carry over through the cross-port
  invariant, which the trace gate checks and nothing proves.
