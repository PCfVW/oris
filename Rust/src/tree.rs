// SPDX-License-Identifier: MIT OR Apache-2.0
//! The large-allocation path: best-fit over a red-black tree of free blocks, with
//! physical-neighbour coalescing.
//!
//! Ports `Cpp/hpha.h`/`hpha.cpp`'s `allocator::{split_block, shift_block,
//! coalesce_block, tree_*}`. Every free block's payload doubles as either a
//! [`FreeNode`] (tree-indexed, for blocks bigger than [`MAX_SMALL_ALLOCATION`]) or a
//! [`SmallFreeNode`] (plain-listed — never queried by size, so a list is cheaper) —
//! see `block.rs`'s module doc. On top of that, the single most-recently-freed block
//! is cached outside both structures (`mr_free_block`) as a fast path for the very
//! common "free then immediately realloc/alloc a similar size" pattern.
//!
//! # Fence blocks
//! Every OS-backed arena this module grows ([`Tree::add_block`]) is bracketed by two
//! zero-sized, permanently-`used` fence block headers — one before the first real
//! block (`prev() == null`), one after the last (`size() == 0`). Real blocks'
//! `prev()`/`next()` walks (in [`Tree::coalesce_block`], [`Tree::purge_block`]) terminate at
//! these without needing a separate "is this the arena boundary" check: a fence is
//! simply always `used()`, so coalescing never merges across it, exactly like a real
//! allocated block.

use crate::align::round_up;
use crate::block::{self, BlockHeader, FreeNode, SmallFreeNode};
use crate::bucket::MAX_SMALL_ALLOCATION;
use crate::home::Home;
#[cfg(feature = "trace")]
use crate::letopis::{Event, MapKind, Tap};
use crate::list::{self, IntrusiveList};
use crate::os;
use crate::rbtree::{self, IntrusiveMultiRbTree};
use core::cell::Cell;
use core::ptr::NonNull;

/// The minimum block size: large enough to hold a [`FreeNode`] in its payload once
/// free. Ports the `if (size < sizeof(free_node)) size = sizeof(free_node);` clamp
/// repeated at the top of every `tree_*` sizing path.
const MIN_BLOCK_SIZE: usize = size_of::<FreeNode>();

/// The minimum leftover a split must produce to be worth splitting off as its own
/// free block — a header plus room for a [`FreeNode`]. Ports the
/// `sizeof(block_header) + sizeof(free_node)` threshold repeated throughout
/// `hpha.cpp`'s `tree_*` functions.
const SPLIT_REMAINDER_MIN: usize = size_of::<BlockHeader>() + size_of::<FreeNode>();

/// The largest request this module's own size arithmetic can carry without an
/// intermediate step wrapping `usize`.
///
/// Every term is one rounding step on the path from a caller's `size` to a mapped
/// arena, subtracted so that step's headroom is guaranteed:
///
/// - `os::PAGE_SIZE` — [`Tree::grow`]'s `round_up(_, PAGE_SIZE)`
/// - `3 * size_of::<BlockHeader>()` — [`Tree::grow`]'s two fences plus one fake block
/// - `size_of::<BlockHeader>()` — [`normalize_size`]'s own `round_up(_, 16)`
///
/// # Deviation from HPHA, and why it is not one
/// Recorded as `docs/errata/README.md` E1.
///
/// HPHA performs this arithmetic unchecked, so a sufficiently large request wraps and
/// yields a block far smaller than asked for (`tree_alloc(SIZE_MAX)` normalizes to
/// zero). That is not behaviour this port preserves: **no request at or below this
/// bound changes behaviour**, and every request above it was already unsatisfiable —
/// HPHA merely corrupted the heap instead of saying so. The bound is roughly
/// `usize::MAX - 64 KiB`, so no allocation any real machine could serve is affected.
/// Rejecting is therefore a strict refinement of undefined behaviour, not a change of
/// contract, and it touches no state transition the cross-port invariant counts.
pub(crate) const MAX_ALLOCATION: usize =
    usize::MAX - os::PAGE_SIZE - 3 * size_of::<BlockHeader>() - size_of::<BlockHeader>();

/// Rounds `size` up to a valid block payload size: at least [`MIN_BLOCK_SIZE`], and a
/// multiple of `size_of::<BlockHeader>()` (so every block boundary this produces stays
/// `BlockHeader`-aligned — see `block.rs`'s alignment note). Ports the
/// `if (size < sizeof(free_node)) size = sizeof(free_node); size = round_up(size,
/// sizeof(block_header));` pair opening every `tree_alloc*`/`tree_realloc*`/`tree_resize`.
///
/// Returns `None` when `size` exceeds [`MAX_ALLOCATION`] — the one place this port
/// declines to reproduce HPHA's unchecked arithmetic; see that constant's own doc.
#[must_use]
const fn normalize_size(size: usize) -> Option<usize> {
    if size > MAX_ALLOCATION {
        return None;
    }
    let size = if size < MIN_BLOCK_SIZE {
        MIN_BLOCK_SIZE
    } else {
        size
    };
    Some(round_up(size, size_of::<BlockHeader>()))
}

/// Splits `bl` at `size` bytes into its payload, turning the remainder (at least
/// [`SPLIT_REMAINDER_MIN`] bytes, header included) into a new, unused block linked
/// right after it. Ports `allocator::split_block`.
///
/// # Safety
/// `bl` must be live, with `size + SPLIT_REMAINDER_MIN <= BlockHeader::size(bl)`, and
/// `size` must be a multiple of `size_of::<BlockHeader>()` (every call site in this
/// module upholds this — see `normalize_size` and the alignment-offset splits in
/// [`Tree::alloc_aligned`]/[`Tree::realloc_aligned`], which rely on every block's
/// `mem()` being `size_of::<BlockHeader>()`-aligned, itself a consequence of every
/// block size being a multiple of `size_of::<BlockHeader>()`).
unsafe fn split_block(bl: *mut BlockHeader, size: usize) {
    debug_assert_eq!(size % size_of::<BlockHeader>(), 0);
    // SAFETY: `bl` is live (this function's contract); the split point is within
    // `bl`'s own span (this function's size precondition).
    let split_point = unsafe { bl.cast::<u8>().byte_add(size + size_of::<BlockHeader>()) };
    // ALIGN: `bl` is a live `BlockHeader`, hence 8-aligned; `size` is a multiple of
    // `size_of::<BlockHeader>()` (16) per this function's contract, and so is
    // `size_of::<BlockHeader>()` itself, so `split_point` stays 8-aligned.
    #[allow(clippy::cast_ptr_alignment)]
    let new_bl = split_point.cast::<BlockHeader>();
    // SAFETY: `new_bl` is aligned, and its whole header fits in `bl`'s own payload, which
    // has `SPLIT_REMAINDER_MIN` bytes left there (this function's contract), a multiple of 4
    // from its start and from its end since both sizes are; `bl` and its successor are live.
    // `new_bl` derives from `bl`, as the pointer `BlockHeader::next(bl)` gives to that
    // successor does, so it gives access to it too.
    unsafe { BlockHeader::link_after(new_bl, bl) };
    // SAFETY: `new_bl` is live (just linked above).
    unsafe { BlockHeader::set_unused(new_bl) };
}

/// Moves `bl` forward by `offs` bytes in place, splicing it out of its old physical
/// position and into a new one immediately after its old predecessor. Used to align a
/// block's payload when the exact alignment offset is too small to be worth leaving
/// behind as its own free block. Ports `allocator::shift_block`.
///
/// # Safety
/// `bl` must be live and attached to a live physical chain (live `prev()`/`next()`).
/// `offs` must be a positive multiple of `size_of::<BlockHeader>()`, and
/// `bl.byte_add(offs)` must stay within `bl`'s own span (i.e.
/// `offs <= BlockHeader::size(bl)`, though in practice always far smaller — see the
/// alignment-offset call sites).
#[must_use]
unsafe fn shift_block(bl: *mut BlockHeader, offs: usize) -> *mut BlockHeader {
    debug_assert!(offs > 0);
    // SAFETY: `bl` is live (this function's contract).
    let prev = unsafe { BlockHeader::prev(bl) };
    // SAFETY: `bl` is live, attached to a live chain (this function's contract).
    unsafe { BlockHeader::unlink(bl) };
    // SAFETY: `bl` is live; `offs` stays within its own span (this function's
    // contract), so the shifted position is still valid memory this call owns.
    let shifted = unsafe { bl.cast::<u8>().byte_add(offs) };
    // ALIGN: `bl` is 8-aligned; every alignment-offset call site in this module only
    // ever shifts by a multiple of `size_of::<BlockHeader>()` (see `split_block`'s
    // contract doc for why every block's `mem()` is always `BlockHeader`-aligned, the
    // same reasoning applies to shift offsets, which are alignment gaps between two
    // such positions).
    #[allow(clippy::cast_ptr_alignment)]
    let bl = shifted.cast::<BlockHeader>();
    // SAFETY: `bl` (the shifted position) is aligned, and its whole header fits before the
    // old successor, since `offs` is at most the old block's size, at a multiple of 4 from
    // it (this function's contract). It lies in the payload of `prev`, which is live and
    // took over the old block's span in the unlink above, at a multiple of 4 from its start
    // since every block size and `offs` are; the successor is live too. `bl` derives from the
    // old position, as the pointer `BlockHeader::next` gave there to that successor does, so
    // it gives access to it too.
    unsafe { BlockHeader::link_after(bl, prev) };
    // SAFETY: `bl` is live.
    unsafe { BlockHeader::set_unused(bl) };
    bl
}

/// The large-allocation path's state: the free-block index (a size-keyed tree for
/// blocks bigger than [`MAX_SMALL_ALLOCATION`], a plain list for smaller ones), the
/// most-recently-freed-block fast-path cache, and the running allocated-byte total.
/// Ports the tree-related slice of `allocator` (`mMRFreeBlock`, `mFreeTree`,
/// `mSmallFreeList`, `mTotalAllocatedSizeTree`, and the free `tree_*` methods).
///
/// # Invariants
/// The first two hold between operations. While one runs, it may also hold free blocks
/// that are in no store yet, or no longer (*in hand*: detached, just split off or just
/// freed), and of two free neighbours at least one is such a block.
/// - Every currently-free block is indexed in exactly one place: `mr_free_block`, or
///   `free_tree` (size `>` [`MAX_SMALL_ALLOCATION`]), or `small_free_list` (size `<=`
///   [`MAX_SMALL_ALLOCATION`]) — never more than one, and never none while unused.
///   [`Tree::attach`]/[`Tree::detach`] are the only crossing points between these three.
/// - No two physically-adjacent blocks are both free, so a free block's `prev()`/`next()`
///   are always themselves either used or a fence. A block that is freed, or split off
///   where its next neighbour may be free, goes through [`Tree::coalesce_block`] before
///   [`Tree::attach`]. The other split-off remainders and alignment gaps are attached
///   directly: their neighbours are used, or in hand and about to be used.
/// - `allocated_bytes` is exactly the sum of `size` arguments passed to
///   [`Tree::system_alloc`] minus those passed to [`Tree::system_free`] — the total
///   bytes this `Tree` currently has mapped from the OS.
#[allow(clippy::struct_field_names)]
// `free_tree` ending in the struct's own name ("Tree") is the clearest name
// available for "the tree of free blocks" specifically (as opposed to
// `small_free_list`, `mr_free_block` — the other two free-block stores this type
// owns); renaming it to satisfy the lint would make the three less parallel, not more
// readable.
pub(crate) struct Tree {
    /// The single most recently freed block, checked before searching the tree/list
    /// at all — HPHA's fast path for "free, then immediately reallocate a similar
    /// size." Never itself a member of `free_tree`/`small_free_list`; a plain
    /// pointer, not part of any self-referential structure, so (unlike the
    /// list/tree sentinels) a bare `Cell` needs no `UnsafeCell`-lazy-init treatment
    /// — see `list.rs`'s `IntrusiveList` doc for that contrast.
    mr_free_block: Cell<Option<NonNull<BlockHeader>>>,
    /// Free blocks bigger than [`MAX_SMALL_ALLOCATION`], keyed by size.
    free_tree: IntrusiveMultiRbTree<FreeNode>,
    /// Free blocks at most [`MAX_SMALL_ALLOCATION`] — never queried by size, so a
    /// plain list is cheaper than tree bookkeeping for them.
    small_free_list: IntrusiveList<SmallFreeNode>,
    /// Total bytes currently mapped for the tree path (whole `PAGE_SIZE`-multiple
    /// arenas, fences included).
    allocated_bytes: Cell<usize>,
    /// Where this value stood when it first mapped an arena; lets `Drop` refuse to walk
    /// sentinels that a later move left pointing at the old address (see [`Home`]).
    home: Home,
    /// Where this path's transition events go (`letopis`; empty unless a replay installed
    /// a log). Present only with the `trace` feature.
    #[cfg(feature = "trace")]
    tap: Tap,
}

impl Tree {
    #[must_use]
    pub(crate) const fn new() -> Self {
        Self {
            mr_free_block: Cell::new(None),
            free_tree: IntrusiveMultiRbTree::new(),
            small_free_list: IntrusiveList::new(),
            allocated_bytes: Cell::new(0),
            home: Home::new(),
            #[cfg(feature = "trace")]
            tap: Tap::new(),
        }
    }

    /// This path's event tap, for `Orisnik::with_letopis`.
    #[cfg(feature = "trace")]
    pub(crate) fn tap(&self) -> &Tap {
        &self.tap
    }

    /// [`split_block`], emitting its `split` event. Ports the `allocator::split_block`
    /// member function, which is where HPHA performs the transition — so every split this
    /// module makes goes through here.
    ///
    /// # Safety
    /// As [`split_block`].
    // `self` carries the event tap, which exists only with `trace`.
    #[cfg_attr(not(feature = "trace"), allow(clippy::unused_self))]
    unsafe fn split(&self, bl: *mut BlockHeader, size: usize) {
        // PROVENANCE: addresses read for their value only, to name memory in the record.
        chronicle!(
            self.tap,
            Event::Split {
                block: bl.addr(),
                size
            }
        );
        // SAFETY: forwarded from this function's own contract.
        unsafe { split_block(bl, size) };
    }

    /// [`shift_block`], emitting its `shift` event. Ports `allocator::shift_block`.
    ///
    /// # Safety
    /// As [`shift_block`].
    #[must_use]
    // `self` carries the event tap, which exists only with `trace`.
    #[cfg_attr(not(feature = "trace"), allow(clippy::unused_self))]
    unsafe fn shift(&self, bl: *mut BlockHeader, offs: usize) -> *mut BlockHeader {
        // PROVENANCE: addresses read for their value only, to name memory in the record.
        chronicle!(
            self.tap,
            Event::Shift {
                block: bl.addr(),
                offset: offs
            }
        );
        // SAFETY: forwarded from this function's own contract.
        unsafe { shift_block(bl, offs) }
    }

    /// Absorbs `bl` into its physical predecessor ([`BlockHeader::unlink`]), emitting its
    /// `merge` event. Every block that disappears this way — in `coalesce_block`, and in
    /// the in-place growths of `realloc`/`realloc_aligned`/`resize` — goes through here,
    /// matching HPHA's `block_header::unlink` call sites one for one.
    ///
    /// # Safety
    /// As [`BlockHeader::unlink`].
    // `self` carries the event tap, which exists only with `trace`.
    #[cfg_attr(not(feature = "trace"), allow(clippy::unused_self))]
    unsafe fn merge(&self, bl: *mut BlockHeader) {
        // PROVENANCE: addresses read for their value only, to name memory in the record.
        chronicle!(self.tap, Event::Merge { block: bl.addr() });
        // SAFETY: forwarded from this function's own contract.
        unsafe { BlockHeader::unlink(bl) };
    }

    /// `false` iff this value mapped an arena and has been moved since, so that its
    /// sentinels are stale and must not be walked (see [`Home`]).
    #[must_use]
    pub(crate) fn is_at_home(&self) -> bool {
        self.home.holds(self)
    }

    /// Total bytes currently claimed from the OS by the tree path. Ports the tree
    /// half of `allocator::allocated`.
    #[must_use]
    pub(crate) fn allocated(&self) -> usize {
        self.allocated_bytes.get()
    }

    /// Coalesces `bl` (which must currently be unused) with either physical neighbour
    /// that is also free, detaching any neighbour absorbed this way from whichever
    /// index it was in. Returns the (possibly different) block header now
    /// representing the merged span. Ports `allocator::coalesce_block`.
    ///
    /// # Safety
    /// `bl` must be live, unused, and attached to a live physical chain. It must be in none
    /// of the three stores, and a free neighbour must be in one: it is detached from there.
    #[must_use]
    unsafe fn coalesce_block(&self, bl: *mut BlockHeader) -> *mut BlockHeader {
        // SAFETY: `bl` is live (this function's contract).
        debug_assert!(!unsafe { BlockHeader::used(bl) });
        // SAFETY: `bl` is live.
        let next = unsafe { BlockHeader::next(bl) };
        // SAFETY: `next` is live (this function's contract: `bl` attached to a live chain).
        if !unsafe { BlockHeader::used(next) } {
            // SAFETY: `next` is live and unused, hence currently indexed (in the
            // tree, the small list, or the MR cache) — a live free block always is.
            let next = unsafe { NonNull::new_unchecked(next) };
            self.detach(next);
            // SAFETY: `next` is live.
            unsafe { self.merge(next.as_ptr()) };
        }
        // SAFETY: `bl` is live.
        let prev = unsafe { BlockHeader::prev(bl) };
        let mut bl = bl;
        // SAFETY: `prev` is live (this function's contract).
        if !unsafe { BlockHeader::used(prev) } {
            // SAFETY: `prev` is live and unused, hence currently indexed (same
            // reasoning as `next` above).
            let prev_nn = unsafe { NonNull::new_unchecked(prev) };
            self.detach(prev_nn);
            // SAFETY: `bl` is live.
            unsafe { self.merge(bl) };
            bl = prev;
        }
        bl
    }

    /// Maps `size` bytes (a multiple of `os::PAGE_SIZE`) for the tree arena. Ports
    /// `allocator::tree_system_alloc`.
    #[must_use]
    fn system_alloc(&self, size: usize) -> Option<NonNull<u8>> {
        debug_assert_eq!(size % os::PAGE_SIZE, 0);
        let ptr = os::map(size)?;
        self.home.latch(self);
        self.allocated_bytes.set(self.allocated_bytes.get() + size);
        // PROVENANCE: addresses read for their value only, to name memory in the record.
        chronicle!(
            self.tap,
            Event::Map {
                kind: MapKind::Tree,
                base: ptr.addr().get(),
                bytes: size,
            }
        );
        Some(ptr)
    }

    /// Returns a tree arena mapping to the OS. Ports `allocator::tree_system_free`.
    ///
    /// # Safety
    /// `ptr`/`size` must be a still-live result of [`Tree::system_alloc`] on `self`.
    unsafe fn system_free(&self, ptr: NonNull<u8>, size: usize) {
        // PROVENANCE: addresses read for their value only, to name memory in the record.
        chronicle!(
            self.tap,
            Event::Unmap {
                base: ptr.addr().get(),
                bytes: size,
            }
        );
        // SAFETY: forwarded from this function's own contract.
        unsafe { os::unmap(ptr, size) };
        self.allocated_bytes.set(self.allocated_bytes.get() - size);
    }

    /// Lays out a freshly-mapped `size`-byte arena as two fence blocks bracketing one
    /// large free block, then coalesces (a no-op here, since both neighbours are
    /// fences and therefore `used`, but kept for fidelity — see the module doc).
    /// Ports `allocator::tree_add_block`.
    ///
    /// # Safety
    /// `mem` must be live, exclusively owned, for exactly `size` bytes, `size` a
    /// multiple of `size_of::<BlockHeader>()` and at least `3 * size_of::<BlockHeader>()`.
    #[must_use]
    unsafe fn add_block(&self, mem: NonNull<u8>, size: usize) -> *mut BlockHeader {
        debug_assert_eq!(size % size_of::<BlockHeader>(), 0);
        debug_assert!(size >= 3 * size_of::<BlockHeader>());
        // ALIGN: `mem` is `os::map`'s result, PAGE_SIZE-aligned, hence 8-aligned.
        #[allow(clippy::cast_ptr_alignment)]
        let fence0 = mem.as_ptr().cast::<BlockHeader>();
        // SAFETY: `fence0` is live (this function's contract: `mem` valid for `size`
        // bytes, at least one `BlockHeader` of which this is); writes one field via
        // each of the three calls below.
        unsafe { BlockHeader::set_prev(fence0, core::ptr::null_mut()) };
        // SAFETY: `fence0` is live.
        unsafe { BlockHeader::set_size(fence0, 0) };
        // SAFETY: `fence0` is live.
        unsafe { BlockHeader::set_used(fence0) };

        // SAFETY: `fence0` is live.
        let real_front = unsafe { BlockHeader::mem(fence0) };
        // ALIGN: `fence0` is 8-aligned; `BlockHeader::mem` adds `size_of::<BlockHeader>()`
        // (a multiple of 8), so `real_front` stays 8-aligned.
        #[allow(clippy::cast_ptr_alignment)]
        let real_front = real_front.cast::<BlockHeader>();
        // SAFETY: `real_front` is within `mem`'s own span (this function's
        // size-precondition guarantees at least `3 * size_of::<BlockHeader>()` bytes,
        // and `real_front` is only `size_of::<BlockHeader>()` in).
        unsafe { BlockHeader::set_prev(real_front, fence0) };
        // SAFETY: `real_front` is live.
        unsafe { BlockHeader::set_size(real_front, 0) };
        // SAFETY: `real_front` is live.
        unsafe { BlockHeader::set_used(real_front) };

        // SAFETY: `mem` is valid for `size` bytes (this function's contract);
        // `size - size_of::<BlockHeader>()` stays within that range (`size` is at
        // least `3 * size_of::<BlockHeader>()`, this function's contract).
        let end_fence = unsafe { mem.as_ptr().byte_add(size - size_of::<BlockHeader>()) };
        // ALIGN: `mem` is 8-aligned; `size` and `size_of::<BlockHeader>()` are both
        // multiples of 8, so `end_fence` stays 8-aligned.
        #[allow(clippy::cast_ptr_alignment)]
        let end_fence = end_fence.cast::<BlockHeader>();
        // SAFETY: `end_fence` is within `mem`'s own span (established above).
        unsafe { BlockHeader::set_size(end_fence, 0) };
        // SAFETY: `end_fence` is live.
        unsafe { BlockHeader::set_used(end_fence) };

        // SAFETY: `real_front` is live.
        unsafe { BlockHeader::set_unused(real_front) };
        // SAFETY: `real_front` is live; `end_fence` is at/after `real_front.mem()`
        // (`real_front` is the second `BlockHeader`-sized slot in `mem`, `end_fence`
        // the last, and `size >= 3 * size_of::<BlockHeader>()`).
        unsafe { BlockHeader::set_next(real_front, end_fence) };
        // SAFETY: `end_fence` is live.
        unsafe { BlockHeader::set_prev(end_fence, real_front) };

        // SAFETY: `real_front` is live, unused (just set above), and attached to the
        // live chain just built (fence0 <-> real_front <-> end_fence).
        unsafe { self.coalesce_block(real_front) }
    }

    /// Maps a fresh arena sized to comfortably fit one `size`-byte block (`size`
    /// already the exact block payload size being requested, header excluded), lays
    /// it out via [`Tree::add_block`]. Ports `allocator::tree_grow`.
    #[must_use]
    fn grow(&self, size: usize) -> Option<*mut BlockHeader> {
        let size = size + 3 * size_of::<BlockHeader>(); // two fences plus one fake
        let size = round_up(size, os::PAGE_SIZE);
        let mem = self.system_alloc(size)?;
        // SAFETY: `mem` is live, exclusively owned, for exactly `size` bytes
        // (`system_alloc`'s own guarantee); `size` is a multiple of `os::PAGE_SIZE`
        // (just rounded up to it), hence of `size_of::<BlockHeader>()` (`PAGE_SIZE`
        // is 65536, a multiple of 16), and at least `3 * size_of::<BlockHeader>()`
        // (rounded up from a value that already included that much).
        Some(unsafe { self.add_block(mem, size) })
    }

    /// Extracts a free block of at least `size` bytes: the MR-cached block if it
    /// fits, otherwise the smallest fitting block in the tree (walking one step to an
    /// equal-key chain neighbour first when possible, since removing a plain chain
    /// link is cheaper than removing a tree-attached node). Ports
    /// `allocator::tree_extract`.
    #[must_use]
    fn extract(&self, size: usize) -> Option<*mut BlockHeader> {
        if let Some(best) = self.mr_free_block.get() {
            // SAFETY: `best` is live (the MR cache only ever holds a live free block).
            if unsafe { BlockHeader::size(best.as_ptr()) } >= size {
                self.detach(best);
                return Some(best.as_ptr());
            }
        }
        let best_node = self.free_tree.lower_bound(&size)?;
        // Improves removal time: an equal-key chain link is O(1) to remove, while the
        // tree-attached representative needs a full erase_fixup.
        let best_node = rbtree::next(best_node);
        // SAFETY: `best_node` is live (just returned by the tree above).
        let best_block = unsafe { FreeNode::get_block(best_node.as_ptr()) };
        // SAFETY: `best_block` is live.
        let best_block = unsafe { NonNull::new_unchecked(best_block) };
        self.detach(best_block);
        Some(best_block.as_ptr())
    }

    /// Extracts a free block that still has `size` bytes left after the padding that
    /// aligns its `mem()` to `alignment`. Same MR-cache-first, chain-neighbour-preferred
    /// strategy as [`Tree::extract`], but must additionally walk candidates in
    /// `[size, size + alignment]` since a merely-big-enough block might not leave room
    /// for the alignment padding; any larger block does. Ports
    /// `allocator::tree_extract_aligned`.
    #[must_use]
    fn extract_aligned(&self, size: usize, alignment: usize) -> Option<*mut BlockHeader> {
        if let Some(best) = self.mr_free_block.get() {
            // SAFETY: `best` is live.
            let mem = unsafe { BlockHeader::mem(best.as_ptr()) };
            let alignment_offs = crate::align::align_up(mem, alignment).addr() - mem.addr();
            // SAFETY: `best` is live.
            if unsafe { BlockHeader::size(best.as_ptr()) } >= size + alignment_offs {
                self.detach(best);
                return Some(best.as_ptr());
            }
        }
        let size_upper = size + alignment;
        // `cur`/`last_node` are `Option`-typed throughout (rather than `best_node`
        // alone as in HPHA's C++, which has a real sentinel `end()` sentinel value to
        // compare pointers against): `None` here is exactly that sentinel. Every
        // comparison and advance below mirrors the C++ `while (bestNode != lastNode)`
        // loop's *shape* precisely, including which node's fit is (and is not)
        // checked, which is why this can't be simplified to iterator adapters.
        let mut cur = self.free_tree.lower_bound(&size);
        let last_node = self.free_tree.upper_bound(&size_upper);
        // EXPLICIT: walks the `[size, size_upper]` candidate sequence looking for one
        // with enough room for both the payload and the alignment padding; `cur` is
        // the state, not expressible as an iterator over a tree-order walk.
        // A `cur == None` exit (checked by `while let` below) means we walked past
        // the maximum node without reaching `last_node` — only happens when
        // `last_node` is itself `None` (nothing in the tree is larger than
        // `size_upper`), matching HPHA's `bestNode == end()`.
        while let Some(node) = cur {
            if cur == last_node {
                // Reached the upper bound without finding a fit; `last_node` itself
                // is never fit-checked (mirrors the C++ `while` condition being
                // checked *before* the loop body).
                break;
            }
            let addr = node.addr().get();
            let alignment_offs = round_up(addr, alignment) - addr;
            // SAFETY: `node` is live (a tree-order walk between two live bounds).
            let block = unsafe { FreeNode::get_block(node.as_ptr()) };
            // SAFETY: `block` is live.
            if unsafe { BlockHeader::size(block) } >= size + alignment_offs {
                break;
            }
            cur = self.free_tree.succ(node);
        }
        let best_node = cur?;
        // Improves removal time, same reasoning as `extract` — but only applies when
        // we stopped *at* `last_node` (no fit found in range); a genuine fit found
        // strictly before it is used as-is.
        let best_node = if cur == last_node {
            rbtree::next(best_node)
        } else {
            best_node
        };
        // SAFETY: `best_node` is live.
        let best_block = unsafe { FreeNode::get_block(best_node.as_ptr()) };
        // SAFETY: `best_block` is live.
        let best_block = unsafe { NonNull::new_unchecked(best_block) };
        self.detach(best_block);
        Some(best_block.as_ptr())
    }

    /// Indexes `bl` as free: the previous MR-cached block (if any) is pushed into the
    /// tree or small list first, then `bl` becomes the new MR-cached block. Ports
    /// `allocator::tree_attach`.
    ///
    /// # Safety
    /// `bl` must be live, unused and in none of the three stores, or `None` (used by
    /// [`Tree::purge`] to flush the MR cache without installing a new block).
    unsafe fn attach(&self, bl: Option<NonNull<BlockHeader>>) {
        if let Some(last) = self.mr_free_block.get() {
            // SAFETY: `last` is live (the MR cache only ever holds a live free block).
            let size = unsafe { BlockHeader::size(last.as_ptr()) };
            // SAFETY: `last` is live; its `mem()` is exactly where it was indexed
            // from on a prior `attach` (this same invariant, inductively) or is
            // fresh free space at least `MIN_BLOCK_SIZE` bytes (every block this
            // module creates is normalized to at least that), so a `FreeNode`/
            // `SmallFreeNode` fits.
            let mem = unsafe { BlockHeader::mem(last.as_ptr()) };
            if size > MAX_SMALL_ALLOCATION {
                // ALIGN: `mem` is `size_of::<BlockHeader>()`-aligned (every block's
                // `mem()` is, per `split_block`'s contract doc), hence 8-aligned —
                // matches `FreeNode`'s alignment (its only field is `NodeBase`, align 8).
                #[allow(clippy::cast_ptr_alignment)]
                let node = mem.cast::<FreeNode>();
                // SAFETY: `node` derives from `last`'s own address (a live,
                // non-null `NonNull<BlockHeader>`) by a small positive offset
                // (`size_of::<BlockHeader>()`), which cannot wrap around to null.
                let node = unsafe { NonNull::new_unchecked(node) };
                #[cfg_attr(not(feature = "trace"), allow(unused_variables))]
                let (kind, rotations) = self.free_tree.insert_counted(node);
                // PROVENANCE: addresses read for their value only, to name memory in the record.
                chronicle!(
                    self.tap,
                    Event::TreeInsert {
                        block: last.addr().get(),
                        size,
                        kind,
                        rotations,
                    }
                );
            } else {
                // ALIGN: same reasoning as the `FreeNode` cast above; `SmallFreeNode`
                // is likewise align-8 (its only field is `ListLink`, align 8).
                #[allow(clippy::cast_ptr_alignment)]
                let node = mem.cast::<SmallFreeNode>();
                // SAFETY: same non-null reasoning as the `FreeNode` case above.
                let node = unsafe { NonNull::new_unchecked(node) };
                self.small_free_list.push_back(node);
                // PROVENANCE: addresses read for their value only, to name memory in the record.
                chronicle!(
                    self.tap,
                    Event::ListPush {
                        block: last.addr().get(),
                        size,
                    }
                );
            }
        }
        self.mr_free_block.set(bl);
        // PROVENANCE: addresses read for their value only, to name memory in the record.
        chronicle!(
            self.tap,
            Event::Mr {
                block: bl.map(|b| b.addr().get()),
            }
        );
    }

    /// Removes `bl` from wherever it is currently indexed (the MR cache, the tree, or
    /// the small list). Ports `allocator::tree_detach`.
    fn detach(&self, bl: NonNull<BlockHeader>) {
        if self.mr_free_block.get() == Some(bl) {
            self.mr_free_block.set(None);
            chronicle!(self.tap, Event::Mr { block: None });
            return;
        }
        // SAFETY: `bl` is live (caller-supplied, currently indexed by this function's
        // own contract); reads one field's worth of state via `size`/`mem`.
        let size = unsafe { BlockHeader::size(bl.as_ptr()) };
        // SAFETY: `bl` is live.
        let mem = unsafe { BlockHeader::mem(bl.as_ptr()) };
        if size > MAX_SMALL_ALLOCATION {
            // ALIGN: see `attach`'s identical cast for why this is 8-aligned.
            #[allow(clippy::cast_ptr_alignment)]
            let node = mem.cast::<FreeNode>();
            // SAFETY: `node` derives from `bl`'s own address (a live, non-null
            // `NonNull<BlockHeader>`) by a small positive offset, which cannot wrap
            // around to null.
            let node = unsafe { NonNull::new_unchecked(node) };
            #[cfg_attr(not(feature = "trace"), allow(unused_variables))]
            let (kind, rotations) = self.free_tree.erase_counted(node);
            // PROVENANCE: addresses read for their value only, to name memory in the record.
            chronicle!(
                self.tap,
                Event::TreeErase {
                    block: bl.addr().get(),
                    size,
                    kind,
                    rotations,
                }
            );
        } else {
            // ALIGN: see `attach`'s identical cast for why this is 8-aligned.
            #[allow(clippy::cast_ptr_alignment)]
            let node = mem.cast::<SmallFreeNode>();
            // SAFETY: same non-null reasoning as the `FreeNode` case above.
            let node = unsafe { NonNull::new_unchecked(node) };
            list::unlink_node(node);
            // PROVENANCE: addresses read for their value only, to name memory in the record.
            chronicle!(
                self.tap,
                Event::ListErase {
                    block: bl.addr().get(),
                    size,
                }
            );
        }
    }

    /// Allocates `size` bytes on the tree path. Ports `allocator::tree_alloc`.
    #[must_use]
    pub(crate) fn alloc(&self, size: usize) -> Option<NonNull<u8>> {
        let size = normalize_size(size)?;
        let new_bl = match self.extract(size) {
            Some(bl) => bl,
            None => self.grow(size)?,
        };
        // SAFETY: `new_bl` is live (from `extract`/`grow`, both return live blocks).
        let new_bl_size = unsafe { BlockHeader::size(new_bl) };
        debug_assert!(new_bl_size >= size);
        if new_bl_size >= size + SPLIT_REMAINDER_MIN {
            // SAFETY: `new_bl` is live; the size check above establishes this
            // function's own precondition.
            unsafe { self.split(new_bl, size) };
            // SAFETY: `new_bl` is live.
            let remainder = unsafe { BlockHeader::next(new_bl) };
            // SAFETY: `remainder` is live (just split off above), unused (`split_block`
            // marks it so).
            let remainder = unsafe { NonNull::new_unchecked(remainder) };
            // SAFETY: forwarded — `remainder` is live and unused.
            unsafe { self.attach(Some(remainder)) };
        }
        // SAFETY: `new_bl` is live.
        unsafe { BlockHeader::set_used(new_bl) };
        // SAFETY: `new_bl` is live.
        let mem = unsafe { BlockHeader::mem(new_bl) };
        // SAFETY: `mem` derives from `new_bl` (a live, non-null pointer) by a small
        // positive offset, which cannot wrap around to null.
        Some(unsafe { NonNull::new_unchecked(mem) })
    }

    /// Allocates `size` bytes on the tree path, aligned to `alignment`. Ports
    /// `allocator::tree_alloc_aligned`.
    #[must_use]
    pub(crate) fn alloc_aligned(&self, size: usize, alignment: usize) -> Option<NonNull<u8>> {
        let size = normalize_size(size)?;
        // The aligned path adds `alignment` on top of the normalized size — in
        // `extract_aligned`'s `size + alignment` upper bound and in `grow`'s own
        // `size + alignment` below — so it needs that much more headroom than
        // `normalize_size` alone guarantees. Checked here rather than at each `+`,
        // for the same reason and with the same rationale as `MAX_ALLOCATION` itself.
        if alignment > MAX_ALLOCATION || size > MAX_ALLOCATION - alignment {
            return None;
        }
        let mut new_bl = match self.extract_aligned(size, alignment) {
            Some(bl) => bl,
            None => self.grow(size + alignment)?,
        };
        // SAFETY: `new_bl` is live.
        let new_bl_size = unsafe { BlockHeader::size(new_bl) };
        debug_assert!(new_bl_size >= size);
        // SAFETY: `new_bl` is live.
        let mem = unsafe { BlockHeader::mem(new_bl) };
        let alignment_offs = crate::align::align_up(mem, alignment).addr() - mem.addr();
        debug_assert!(new_bl_size >= size + alignment_offs);
        if alignment_offs >= SPLIT_REMAINDER_MIN {
            // SAFETY: `new_bl` is live; `alignment_offs - size_of::<BlockHeader>()`
            // is the padding block's payload size, a multiple of
            // `size_of::<BlockHeader>()` (see `split_block`'s contract doc: every
            // block's `mem()`, hence every alignment offset between two such
            // positions, is a `size_of::<BlockHeader>()` multiple). `split_block`'s size
            // precondition follows from `new_bl_size >= size + alignment_offs` (asserted
            // above) and `size >= MIN_BLOCK_SIZE` (`normalize_size`). This branch's own
            // test ensures something else: that the padding block can hold a `FreeNode`.
            unsafe { self.split(new_bl, alignment_offs - size_of::<BlockHeader>()) };
            // SAFETY: `new_bl` is live and unused (still its pre-extraction state;
            // `extract_aligned` never marks it used).
            let new_bl_nn = unsafe { NonNull::new_unchecked(new_bl) };
            // SAFETY: forwarded — `new_bl` is live and unused.
            unsafe { self.attach(Some(new_bl_nn)) };
            // SAFETY: `new_bl` is live.
            new_bl = unsafe { BlockHeader::next(new_bl) };
        } else if alignment_offs > 0 {
            // SAFETY: `new_bl` is live and attached to a live physical chain
            // (`extract_aligned` takes it out of its free store, not out of its
            // arena's chain; `grow` links it between two fences); `alignment_offs` is a
            // `size_of::<BlockHeader>()` multiple (same reasoning as above) and within
            // `new_bl`'s own span (`new_bl_size >= size + alignment_offs`, asserted
            // above).
            new_bl = unsafe { self.shift(new_bl, alignment_offs) };
        }
        // SAFETY: `new_bl` is live.
        if unsafe { BlockHeader::size(new_bl) } >= size + SPLIT_REMAINDER_MIN {
            // SAFETY: `new_bl` is live; the size check above establishes
            // `split_block`'s precondition.
            unsafe { self.split(new_bl, size) };
            // SAFETY: `new_bl` is live.
            let remainder = unsafe { BlockHeader::next(new_bl) };
            // SAFETY: `remainder` is live and unused (just split off).
            let remainder = unsafe { NonNull::new_unchecked(remainder) };
            // SAFETY: forwarded.
            unsafe { self.attach(Some(remainder)) };
        }
        // SAFETY: `new_bl` is live.
        unsafe { BlockHeader::set_used(new_bl) };
        // SAFETY: `new_bl` is live.
        let mem = unsafe { BlockHeader::mem(new_bl) };
        debug_assert_eq!(mem.addr() % alignment, 0);
        // SAFETY: `mem` derives from `new_bl` (a live, non-null pointer) by a small
        // positive offset, which cannot wrap around to null.
        Some(unsafe { NonNull::new_unchecked(mem) })
    }

    /// Resizes `ptr` to hold `size` bytes. Shrinking, or growing into a free next
    /// block, leaves it where it is; growing into a free previous block (and the next
    /// one too, if free) moves the data down and returns a new pointer; otherwise
    /// allocates, copies and frees. `None` leaves `ptr` live and unchanged: `size` is
    /// too large, or the OS refused memory. Ports `allocator::tree_realloc`.
    ///
    /// # Safety
    /// `ptr` must be a still-live tree-path allocation this instance produced.
    #[must_use]
    pub(crate) unsafe fn realloc(&self, ptr: NonNull<u8>, size: usize) -> Option<NonNull<u8>> {
        let size = normalize_size(size)?;
        // SAFETY: forwarded from this function's own contract.
        let bl = unsafe { block::ptr_get_block_header(ptr.as_ptr()) };
        // SAFETY: `bl` is live.
        let bl_size = unsafe { BlockHeader::size(bl) };
        if bl_size >= size {
            if bl_size >= size + SPLIT_REMAINDER_MIN {
                // SAFETY: `bl` is live; the size check above establishes
                // `split_block`'s precondition.
                unsafe { self.split(bl, size) };
                // SAFETY: `bl` is live.
                let next = unsafe { BlockHeader::next(bl) };
                // SAFETY: `next` is live (just split off above) and unused
                // (`split_block` marks it so), attached to a live chain.
                let next = unsafe { self.coalesce_block(next) };
                // SAFETY: `next` is live and unused (either the just-split block, or
                // that merged with a free neighbour by `coalesce_block`, still unused
                // either way).
                let next = unsafe { NonNull::new_unchecked(next) };
                // SAFETY: forwarded.
                unsafe { self.attach(Some(next)) };
            }
            return Some(ptr);
        }
        // SAFETY: `bl` is live.
        let next = unsafe { BlockHeader::next(bl) };
        // SAFETY: `next` is live (`bl` attached to a live chain, this function's contract).
        let next_used = unsafe { BlockHeader::used(next) };
        let next_size = if next_used {
            0
        } else {
            // SAFETY: `next` is live.
            unsafe { BlockHeader::size(next) + size_of::<BlockHeader>() }
        };
        if bl_size + next_size >= size {
            debug_assert!(!next_used);
            // SAFETY: `next` is live and unused (currently indexed, per this
            // branch's `!next_used` invariant).
            let next_nn = unsafe { NonNull::new_unchecked(next) };
            self.detach(next_nn);
            // SAFETY: `next` is live.
            unsafe { self.merge(next) };
            // SAFETY: `bl` is live.
            let bl_size_now = unsafe { BlockHeader::size(bl) };
            debug_assert!(bl_size_now >= size);
            if bl_size_now >= size + SPLIT_REMAINDER_MIN {
                // SAFETY: `bl` is live; size check above establishes the precondition.
                unsafe { self.split(bl, size) };
                // SAFETY: `bl` is live.
                let remainder = unsafe { BlockHeader::next(bl) };
                // SAFETY: `remainder` is live and unused (just split off).
                let remainder = unsafe { NonNull::new_unchecked(remainder) };
                // SAFETY: forwarded.
                unsafe { self.attach(Some(remainder)) };
            }
            return Some(ptr);
        }
        // SAFETY: `bl` is live.
        let prev = unsafe { BlockHeader::prev(bl) };
        // SAFETY: `prev` is live (`bl` attached to a live chain).
        let prev_used = unsafe { BlockHeader::used(prev) };
        let prev_size = if prev_used {
            0
        } else {
            // SAFETY: `prev` is live.
            unsafe { BlockHeader::size(prev) + size_of::<BlockHeader>() }
        };
        if bl_size + prev_size + next_size >= size {
            debug_assert!(!prev_used);
            // SAFETY: `prev` is live and unused (this branch's `!prev_used` invariant).
            let prev_nn = unsafe { NonNull::new_unchecked(prev) };
            self.detach(prev_nn);
            // SAFETY: `bl` is live.
            unsafe { self.merge(bl) };
            if !next_used {
                // SAFETY: `next` is live and unused.
                let next_nn = unsafe { NonNull::new_unchecked(next) };
                self.detach(next_nn);
                // SAFETY: `next` is live.
                unsafe { self.merge(next) };
            }
            let bl = prev;
            // SAFETY: `bl` is live.
            unsafe { BlockHeader::set_used(bl) };
            // SAFETY: `bl` is live.
            let bl_size_now = unsafe { BlockHeader::size(bl) };
            debug_assert!(bl_size_now >= size);
            // SAFETY: `bl` is live.
            let new_ptr = unsafe { BlockHeader::mem(bl) };
            // SAFETY: `ptr` is valid for `bl_size` bytes (its own pre-move size,
            // this function's own contract that it was a live allocation); `new_ptr`
            // is `bl`'s own fresh payload start, with room for at least `bl_size`
            // bytes (`bl`'s new size is `>= size > bl_size`); the two ranges may
            // overlap (this is exactly a block growing backwards over its own
            // former self), hence `memmove`-style overlap-safe copying.
            unsafe { new_ptr.copy_from(ptr.as_ptr(), bl_size) };
            // SAFETY: `bl` is live.
            if unsafe { BlockHeader::size(bl) } >= size + SPLIT_REMAINDER_MIN {
                // SAFETY: `bl` is live; size check above establishes the precondition.
                unsafe { self.split(bl, size) };
                // SAFETY: `bl` is live.
                let remainder = unsafe { BlockHeader::next(bl) };
                // SAFETY: `remainder` is live and unused.
                let remainder = unsafe { NonNull::new_unchecked(remainder) };
                // SAFETY: forwarded.
                unsafe { self.attach(Some(remainder)) };
            }
            // SAFETY: `new_ptr` derives from `bl` (a live, non-null pointer) by a
            // small positive offset, which cannot wrap around to null.
            return Some(unsafe { NonNull::new_unchecked(new_ptr) });
        }
        // Fall back: no physical neighbour can absorb the growth; allocate fresh,
        // copy, free the old block.
        let new_ptr = self.alloc(size)?;
        // SAFETY: `new_ptr` was just allocated with room for at least `size > bl_size`
        // bytes; `ptr` is valid for `bl_size` bytes (this function's own contract);
        // the two allocations never overlap (freshly, independently allocated).
        unsafe {
            new_ptr
                .as_ptr()
                .copy_from_nonoverlapping(ptr.as_ptr(), bl_size);
        };
        // SAFETY: `ptr` is a live tree-path allocation this instance produced (this
        // function's contract), not used again after this call.
        unsafe { self.free(ptr) };
        Some(new_ptr)
    }

    /// As [`Self::realloc`], for a result aligned to `alignment`:
    /// growing into a free previous block skips to the first aligned payload in it,
    /// and the fallback is [`Self::alloc_aligned`]. Ports
    /// `allocator::tree_realloc_aligned`.
    ///
    /// # Safety
    /// `ptr` must be a still-live tree-path allocation this instance produced, itself
    /// already aligned to `alignment`.
    #[must_use]
    pub(crate) unsafe fn realloc_aligned(
        &self,
        ptr: NonNull<u8>,
        size: usize,
        alignment: usize,
    ) -> Option<NonNull<u8>> {
        debug_assert_eq!(ptr.addr().get() % alignment, 0);
        let size = normalize_size(size)?;
        // Same headroom requirement as `alloc_aligned`, which this falls back to.
        if alignment > MAX_ALLOCATION || size > MAX_ALLOCATION - alignment {
            return None;
        }
        // SAFETY: forwarded from this function's own contract.
        let bl = unsafe { block::ptr_get_block_header(ptr.as_ptr()) };
        // SAFETY: `bl` is live.
        let bl_size = unsafe { BlockHeader::size(bl) };
        if bl_size >= size {
            if bl_size >= size + SPLIT_REMAINDER_MIN {
                // SAFETY: `bl` is live; size check above establishes the precondition.
                unsafe { self.split(bl, size) };
                // SAFETY: `bl` is live.
                let next = unsafe { BlockHeader::next(bl) };
                // SAFETY: `next` is live and unused, attached to a live chain.
                let next = unsafe { self.coalesce_block(next) };
                // SAFETY: `next` is live and unused.
                let next = unsafe { NonNull::new_unchecked(next) };
                // SAFETY: forwarded.
                unsafe { self.attach(Some(next)) };
            }
            return Some(ptr);
        }
        // SAFETY: `bl` is live.
        let next = unsafe { BlockHeader::next(bl) };
        // SAFETY: `next` is live.
        let next_used = unsafe { BlockHeader::used(next) };
        let next_size = if next_used {
            0
        } else {
            // SAFETY: `next` is live.
            unsafe { BlockHeader::size(next) + size_of::<BlockHeader>() }
        };
        if bl_size + next_size >= size {
            debug_assert!(!next_used);
            // SAFETY: `next` is live and unused.
            let next_nn = unsafe { NonNull::new_unchecked(next) };
            self.detach(next_nn);
            // SAFETY: `next` is live.
            unsafe { self.merge(next) };
            // SAFETY: `bl` is live.
            let bl_size_now = unsafe { BlockHeader::size(bl) };
            debug_assert!(bl_size_now >= size);
            if bl_size_now >= size + SPLIT_REMAINDER_MIN {
                // SAFETY: `bl` is live; size check above establishes the precondition.
                unsafe { self.split(bl, size) };
                // SAFETY: `bl` is live.
                let remainder = unsafe { BlockHeader::next(bl) };
                // SAFETY: `remainder` is live and unused.
                let remainder = unsafe { NonNull::new_unchecked(remainder) };
                // SAFETY: forwarded.
                unsafe { self.attach(Some(remainder)) };
            }
            return Some(ptr);
        }
        // SAFETY: `bl` is live.
        let prev = unsafe { BlockHeader::prev(bl) };
        // SAFETY: `prev` is live.
        let prev_used = unsafe { BlockHeader::used(prev) };
        let prev_size = if prev_used {
            0
        } else {
            // SAFETY: `prev` is live.
            unsafe { BlockHeader::size(prev) + size_of::<BlockHeader>() }
        };
        let alignment_offs = if prev_used {
            0
        } else {
            // SAFETY: `prev` is live.
            let prev_mem = unsafe { BlockHeader::mem(prev) };
            crate::align::align_up(prev_mem, alignment).addr() - prev_mem.addr()
        };
        if bl_size + prev_size + next_size >= size + alignment_offs {
            debug_assert!(!prev_used);
            // SAFETY: `prev` is live and unused.
            let prev_nn = unsafe { NonNull::new_unchecked(prev) };
            self.detach(prev_nn);
            // SAFETY: `bl` is live.
            unsafe { self.merge(bl) };
            if !next_used {
                // SAFETY: `next` is live and unused.
                let next_nn = unsafe { NonNull::new_unchecked(next) };
                self.detach(next_nn);
                // SAFETY: `next` is live.
                unsafe { self.merge(next) };
            }
            let mut prev = prev;
            if alignment_offs >= SPLIT_REMAINDER_MIN {
                // SAFETY: `prev` is live; `alignment_offs - size_of::<BlockHeader>()`
                // is a `size_of::<BlockHeader>()` multiple, and `split_block`'s size
                // precondition follows from the enclosing `>= size + alignment_offs`
                // test and `size >= MIN_BLOCK_SIZE` (same reasoning as `alloc_aligned`
                // for both).
                unsafe { self.split(prev, alignment_offs - size_of::<BlockHeader>()) };
                // SAFETY: `prev` is live and unused (unlinked from its index above,
                // not yet re-attached).
                let prev_nn = unsafe { NonNull::new_unchecked(prev) };
                // SAFETY: forwarded.
                unsafe { self.attach(Some(prev_nn)) };
                // SAFETY: `prev` is live.
                prev = unsafe { BlockHeader::next(prev) };
            } else if alignment_offs > 0 {
                // SAFETY: `prev` is live and attached to a live physical chain
                // (`detach` took it out of its free store, not out of the chain, and
                // `merge` relinked it to the block after the ones it absorbed);
                // `alignment_offs` is a `size_of::<BlockHeader>()` multiple within
                // `prev`'s own span (same reasoning as above).
                prev = unsafe { self.shift(prev, alignment_offs) };
            }
            let bl = prev;
            // SAFETY: `bl` is live.
            unsafe { BlockHeader::set_used(bl) };
            // SAFETY: `bl` is live.
            let bl_size_now = unsafe { BlockHeader::size(bl) };
            debug_assert!(bl_size_now >= size);
            // SAFETY: `bl` is live.
            let new_ptr = unsafe { BlockHeader::mem(bl) };
            debug_assert_eq!(new_ptr.addr() % alignment, 0);
            // SAFETY: `ptr` is valid for `bl_size` bytes; `new_ptr` has room for at
            // least `bl_size` bytes; the ranges may overlap (growing in place).
            unsafe { new_ptr.copy_from(ptr.as_ptr(), bl_size) };
            if bl_size_now >= size + SPLIT_REMAINDER_MIN {
                // SAFETY: `bl` is live; size check above establishes the precondition.
                unsafe { self.split(bl, size) };
                // SAFETY: `bl` is live.
                let remainder = unsafe { BlockHeader::next(bl) };
                // SAFETY: `remainder` is live and unused.
                let remainder = unsafe { NonNull::new_unchecked(remainder) };
                // SAFETY: forwarded.
                unsafe { self.attach(Some(remainder)) };
            }
            // SAFETY: `new_ptr` derives from `bl` (a live, non-null pointer) by a
            // small positive offset, which cannot wrap around to null.
            return Some(unsafe { NonNull::new_unchecked(new_ptr) });
        }
        let new_ptr = self.alloc_aligned(size, alignment)?;
        // SAFETY: `new_ptr` was just allocated with room for at least `bl_size`
        // bytes; `ptr` is valid for `bl_size` bytes; freshly, independently
        // allocated, so never overlapping.
        unsafe {
            new_ptr
                .as_ptr()
                .copy_from_nonoverlapping(ptr.as_ptr(), bl_size);
        };
        // SAFETY: `ptr` is a live tree-path allocation this instance produced (this
        // function's contract), not used again after this call.
        unsafe { self.free(ptr) };
        Some(new_ptr)
    }

    /// Shrinks `ptr` in place, or grows it if a following free block can absorb the
    /// difference; never moves it. Returns the block's resulting size either way (less
    /// than `size` if it couldn't grow enough). Ports `allocator::tree_resize`.
    ///
    /// # Safety
    /// `ptr` must be a still-live tree-path allocation this instance produced.
    #[must_use]
    pub(crate) unsafe fn resize(&self, ptr: NonNull<u8>, size: usize) -> usize {
        // SAFETY: forwarded from this function's own contract.
        let bl = unsafe { block::ptr_get_block_header(ptr.as_ptr()) };
        let Some(size) = normalize_size(size) else {
            // Past `MAX_ALLOCATION` (see its doc): no growth is possible, which is
            // exactly what this function already reports for any request it cannot
            // satisfy in place — the block keeps its current size, unmoved.
            // SAFETY: `bl` is live.
            return unsafe { BlockHeader::size(bl) };
        };
        // SAFETY: `bl` is live.
        let bl_size = unsafe { BlockHeader::size(bl) };
        if bl_size >= size {
            if bl_size >= size + SPLIT_REMAINDER_MIN {
                // SAFETY: `bl` is live; size check above establishes the precondition.
                unsafe { self.split(bl, size) };
                // SAFETY: `bl` is live.
                let next = unsafe { BlockHeader::next(bl) };
                // SAFETY: `next` is live and unused, attached to a live chain.
                let next = unsafe { self.coalesce_block(next) };
                // SAFETY: `next` is live and unused.
                let next = unsafe { NonNull::new_unchecked(next) };
                // SAFETY: forwarded.
                unsafe { self.attach(Some(next)) };
            }
            // SAFETY: `bl` is live.
            return unsafe { BlockHeader::size(bl) };
        }
        // SAFETY: `bl` is live.
        let next = unsafe { BlockHeader::next(bl) };
        // SAFETY: `next` is live.
        let next_used = unsafe { BlockHeader::used(next) };
        // SAFETY: `next` is live.
        let next_size = unsafe { BlockHeader::size(next) };
        if !next_used && bl_size + next_size + size_of::<BlockHeader>() >= size {
            // SAFETY: `next` is live and unused (this branch's own `!next_used` check).
            let next_nn = unsafe { NonNull::new_unchecked(next) };
            self.detach(next_nn);
            // SAFETY: `next` is live.
            unsafe { self.merge(next) };
            // SAFETY: `bl` is live.
            if unsafe { BlockHeader::size(bl) } >= size + SPLIT_REMAINDER_MIN {
                // SAFETY: `bl` is live; the merged size, at least `size`, establishes
                // `split_block`'s precondition when it's also `>= size +
                // SPLIT_REMAINDER_MIN` (checked here).
                unsafe { self.split(bl, size) };
                // SAFETY: `bl` is live.
                let remainder = unsafe { BlockHeader::next(bl) };
                // SAFETY: `remainder` is live and unused.
                let remainder = unsafe { NonNull::new_unchecked(remainder) };
                // SAFETY: forwarded.
                unsafe { self.attach(Some(remainder)) };
            }
            // SAFETY: `bl` is live.
            let bl_size_now = unsafe { BlockHeader::size(bl) };
            debug_assert!(bl_size_now >= size);
        }
        // SAFETY: `bl` is live.
        unsafe { BlockHeader::size(bl) }
    }

    /// Frees `ptr`, coalescing with either physical neighbour that is also free.
    /// Ports `allocator::tree_free`.
    ///
    /// # Safety
    /// `ptr` must be a still-live tree-path allocation this instance produced.
    pub(crate) unsafe fn free(&self, ptr: NonNull<u8>) {
        // SAFETY: forwarded from this function's own contract.
        let bl = unsafe { block::ptr_get_block_header(ptr.as_ptr()) };
        // SAFETY: `bl` is live.
        unsafe { BlockHeader::set_unused(bl) };
        // SAFETY: `bl` is live and unused (just set above), attached to a live chain
        // (this function's contract: `ptr` was a live allocation).
        let bl = unsafe { self.coalesce_block(bl) };
        // SAFETY: `bl` is live and unused (either the original block, or that merged
        // with a free neighbour, still unused either way).
        let bl = unsafe { NonNull::new_unchecked(bl) };
        // SAFETY: forwarded.
        unsafe { self.attach(Some(bl)) };
    }

    /// Returns `bl`'s whole arena to the OS if `bl` is the arena's only content (its
    /// physical predecessor is the arena's opening fence, its successor the closing
    /// one). Ports `allocator::tree_purge_block`.
    ///
    /// # Safety
    /// `bl` must be live, unused, and attached to a live physical chain.
    unsafe fn purge_block(&self, bl: *mut BlockHeader) {
        // SAFETY: `bl` is live (this function's contract).
        debug_assert!(!unsafe { BlockHeader::used(bl) });
        // SAFETY: `bl` is live and on a live physical chain (this function's contract).
        let Some((mem_start, size)) = (unsafe { Self::whole_arena(bl) }) else {
            return;
        };
        // SAFETY: `bl` is live and currently indexed (unused, this function's contract).
        let bl_nn = unsafe { NonNull::new_unchecked(bl) };
        self.detach(bl_nn);
        // SAFETY: `mem_start`/`size` describe exactly the arena `add_block` originally
        // mapped (the opening fence through the closing one, established by
        // `whole_arena`), not referenced again after this call (everything in it — `bl`,
        // the fences — is either just detached or was never indexed at all, being a
        // fence).
        unsafe { self.system_free(mem_start, size) };
    }

    /// If `bl` is the only content of its arena — its physical predecessor is the arena's
    /// opening fence and its successor the closing one — returns the arena's base address
    /// and byte size, exactly the span `add_block` mapped. Read-only. Shared by
    /// [`Tree::purge_block`] and [`Tree::release_idle_on_drop`], so the two can never
    /// disagree about what counts as a whole idle arena.
    ///
    /// # Safety
    /// `bl` must be live, unused, and attached to a live physical chain.
    unsafe fn whole_arena(bl: *mut BlockHeader) -> Option<(NonNull<u8>, usize)> {
        // SAFETY: `bl` is live.
        let prev = unsafe { BlockHeader::prev(bl) };
        debug_assert!(!prev.is_null());
        // SAFETY: `prev` is live (this function's contract: `bl` attached to a live chain).
        debug_assert!(unsafe { BlockHeader::used(prev) });
        // SAFETY: `bl` is live.
        let next = unsafe { BlockHeader::next(bl) };
        debug_assert!(!next.is_null());
        // SAFETY: `next` is live.
        debug_assert!(unsafe { BlockHeader::used(next) });
        // SAFETY: `prev` is live.
        let prev_prev = unsafe { BlockHeader::prev(prev) };
        // SAFETY: `next` is live.
        let next_size = unsafe { BlockHeader::size(next) };
        if !(prev_prev.is_null() && next_size == 0) {
            return None;
        }
        let mem_start = prev.cast::<u8>();
        // SAFETY: `bl` is live; reads its own payload start.
        let bl_mem = unsafe { BlockHeader::mem(bl) };
        // SAFETY: `bl` is live; reads its own size.
        let bl_size = unsafe { BlockHeader::size(bl) };
        // SAFETY: `bl_mem` is live (`bl`'s own payload start, established above);
        // `bl_size` bytes past it stays within `bl`'s own span.
        let past_payload = unsafe { bl_mem.byte_add(bl_size) };
        // SAFETY: `past_payload` is exactly `next` (`bl.mem() + bl.size()` is
        // `BlockHeader::next(bl)` by definition), live (established above);
        // `size_of::<BlockHeader>()` bytes past it stays within `next`'s own span.
        let mem_end = unsafe { past_payload.byte_add(size_of::<BlockHeader>()) };
        let size = mem_end.addr() - mem_start.addr();
        debug_assert_eq!(mem_start.addr() % os::PAGE_SIZE, 0);
        debug_assert_eq!(size % os::PAGE_SIZE, 0);
        // SAFETY: `mem_start` is `prev` (the arena's opening fence, live and, per the
        // `prev_prev.is_null()` check above, the very first block of its arena — i.e. the
        // arena's own base address), non-null.
        let mem_start = unsafe { NonNull::new_unchecked(mem_start) };
        Some((mem_start, size))
    }

    /// Returns every fully-unused arena to the OS. Ports `allocator::tree_purge`.
    pub(crate) fn purge(&self) {
        // Flush the MR cache so its block is visible to the scan below (a block only
        // the MR cache references can't be identified as purgeable by walking the
        // tree alone).
        // SAFETY: `None` unconditionally satisfies `attach`'s contract (this is
        // exactly the "flush without installing a new block" case its doc describes).
        unsafe { self.attach(None) };
        // Only an arena whose sole content is one free block is purgeable. In a
        // one-page arena, `add_block` leaves that block PAGE_SIZE minus three headers
        // (its own and the two fences'), and `shift_block` can move it once, by 32
        // bytes: the smallest has PAGE_SIZE - 48 - 32 = 65,456 bytes.
        // `size_of::<FreeNode>()` (40) is the margin that covers the 32, so this
        // lower bound skips no idle arena (`Lean/Oris/Mem/Purge.lean`,
        // `large_of_alone`).
        let min_purgeable = os::PAGE_SIZE - 3 * size_of::<BlockHeader>() - size_of::<FreeNode>();
        // EXPLICIT: walks every free-tree node at or above `min_purgeable`, advancing
        // to each one's successor *before* possibly purging it out from under the
        // walk (mirrors HPHA's own `node = node->succ()` before `tree_purge_block`);
        // `node` is the state, not expressible as an iterator invalidated by removal.
        let mut node = self.free_tree.lower_bound(&min_purgeable);
        while let Some(cur) = node {
            // SAFETY: `cur` is live (returned by the tree above).
            let block = unsafe { FreeNode::get_block(cur.as_ptr()) };
            node = self.free_tree.succ(cur);
            // SAFETY: `block` is live, unused (a `FreeNode` only ever sits at a free
            // block's `mem()`), attached to a live physical chain.
            unsafe { self.purge_block(block) };
        }
        // SAFETY: same as the flush above.
        unsafe { self.attach(None) };
    }

    /// Drop-time counterpart of [`Tree::purge`]: returns every fully-idle arena to the OS
    /// **without touching the tree, the small list or any counter**. Called only from
    /// `Orisnik`'s `Drop`, which is why it must not use [`Tree::purge`]:
    ///
    /// `Drop::drop` takes `&mut self`, and that reference is *protected* for the whole call.
    /// Purging rewrites the free tree, whose nodes hold pointers to the tree's own sentinel
    /// (a field of `self`) derived long before this call; a write through one of them is a
    /// foreign write to a protected tag — undefined behaviour under Tree Borrows (see
    /// `list.rs`'s "`Drop` and `&mut self`" section, found by Miri on `RecordBook`). So this
    /// method only ever *reads* the structure, and writes nothing inside `self`: a write
    /// *after* a foreign read of a protected tag is undefined too, hence no counter updates.
    ///
    /// Without unlinking, the walk cannot unmap an arena while it is still traversing (a
    /// node's parent may live in an arena already gone). Instead it makes two passes: the
    /// first *threads* every purgeable block onto a list through the blocks' own payloads
    /// (arena memory, not `self`; no allocation, which an allocator could not do), the second
    /// walks that list and unmaps. An arena still holding a live block is never found by the
    /// walk (its free blocks are smaller than an arena) and stays mapped — the same "idle
    /// memory only" rule as [`Tree::purge`].
    pub(crate) fn release_idle_on_drop(&self) {
        let mut pending: *mut BlockHeader = core::ptr::null_mut();
        // The most-recently-freed block is cached outside the tree, so the tree walk
        // below cannot see it.
        if let Some(cached) = self.mr_free_block.get() {
            // SAFETY: the MR cache only ever holds a live free block on a live chain.
            pending = unsafe { Self::thread_if_purgeable(cached.as_ptr(), pending) };
        }
        // `visit_all_readonly` (not `lower_bound`/`succ`): the ordinary navigation reads the
        // tree's sentinel through pointers stored in the nodes, which — for an `Orisnik` that
        // has been moved into a `Box` — makes the later deallocation of the box undefined
        // under Tree Borrows. It also needs no size filter: `whole_arena` decides.
        self.free_tree.visit_all_readonly(|node| {
            // SAFETY: `node` is live (handed out by the tree).
            let block = unsafe { FreeNode::get_block(node.as_ptr()) };
            // SAFETY: `block` is live, unused (a `FreeNode` only ever sits at a free
            // block's `mem()`), attached to a live physical chain. The write goes into the
            // block's own payload, past its `FreeNode`, so it disturbs no node the walk
            // still has to read.
            pending = unsafe { Self::thread_if_purgeable(block, pending) };
        });
        // EXPLICIT: chases the chain threaded through the blocks' own payloads, unmapping as it
        // goes; `pending` is the state, and each successor is read before its block goes.
        while !pending.is_null() {
            let block = pending;
            // SAFETY: `block` was threaded by `thread_if_purgeable`, so it is live and unused
            // with a payload larger than the slot.
            let slot = unsafe { Self::thread_slot(block) };
            // SAFETY: `slot` is where `thread_if_purgeable` wrote the next pointer, and the
            // block has been left otherwise intact since.
            pending = unsafe { slot.read() };
            // SAFETY: `block` is live, unused, on a live chain, and still is: only earlier
            // list members' arenas have been unmapped, and arenas are disjoint.
            if let Some((base, size)) = unsafe { Self::whole_arena(block) } {
                // SAFETY: `base`/`size` describe exactly the arena `add_block` mapped
                // (`whole_arena`'s guarantee); nothing references it afterwards — the
                // tree that indexed `block` is being dropped and is never read again.
                unsafe { os::unmap(base, size) };
            }
        }
    }

    /// Where a purgeable block's "next to unmap" pointer lives: just past the `FreeNode` at
    /// the start of its payload — memory the block owns whether or not it is currently
    /// indexed by a node.
    ///
    /// # Safety
    /// `bl` must be live and unused, with a payload of at least
    /// `size_of::<FreeNode>() + size_of::<usize>()` bytes (every purgeable block is nearly a
    /// whole arena).
    unsafe fn thread_slot(bl: *mut BlockHeader) -> *mut *mut BlockHeader {
        // SAFETY: `bl` is live.
        let mem = unsafe { BlockHeader::mem(bl) };
        // SAFETY: the payload is larger than the `FreeNode` plus one pointer (this
        // function's contract), so the offset stays inside `bl`'s own span.
        let slot = unsafe { mem.byte_add(size_of::<FreeNode>()) };
        // ALIGN: `mem` is `size_of::<BlockHeader>()`-aligned (16, hence 8-aligned) and
        // `size_of::<FreeNode>()` is a multiple of 8, so `slot` is 8-aligned — matching
        // `*mut BlockHeader`'s alignment.
        #[allow(clippy::cast_ptr_alignment)]
        slot.cast::<*mut BlockHeader>()
    }

    /// If `bl` is a whole idle arena, threads it onto the front of the list headed by
    /// `head` and returns the new head; otherwise returns `head` unchanged. Writes only
    /// into `bl`'s own payload.
    ///
    /// # Safety
    /// `bl` must be live, unused, and attached to a live physical chain.
    unsafe fn thread_if_purgeable(
        bl: *mut BlockHeader,
        head: *mut BlockHeader,
    ) -> *mut BlockHeader {
        // SAFETY: forwarded from this function's own contract.
        if unsafe { Self::whole_arena(bl) }.is_none() {
            return head;
        }
        // SAFETY: `bl` is live and unused, and a whole idle arena is far larger than the
        // slot (see `thread_slot`'s contract).
        let slot = unsafe { Self::thread_slot(bl) };
        // SAFETY: `slot` is inside `bl`'s payload (above), exclusively owned by this
        // teardown (nothing else reads a free block's payload), 8-aligned.
        unsafe { slot.write(head) };
        bl
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::mem::MaybeUninit;

    /// A heap-backed, `size_of::<BlockHeader>()`-aligned (in practice far more —
    /// `Vec<u64>` guarantees 8-byte alignment, the same as `os::map`'s real 64 KiB
    /// pages provide) stand-in for a real OS-mapped tree arena. Lets [`Tree::add_block`]
    /// (the actual arena-layout logic) run under Miri directly, without needing
    /// `os::map`, which — like `bucket.rs`'s equivalent tests — Miri cannot interpret
    /// (see `os.rs`'s module doc). Every test using this must never call
    /// [`Tree::purge`]: purging tries to `os::unmap` whatever arena it reclaims,
    /// which is unsound for memory that didn't come from `os::map` in the first place.
    struct FakeArena {
        buf: Vec<u64>,
    }

    impl FakeArena {
        fn new(size: usize) -> Self {
            Self {
                buf: vec![0_u64; size.div_ceil(size_of::<u64>())],
            }
        }

        fn ptr(&mut self) -> NonNull<u8> {
            NonNull::new(self.buf.as_mut_ptr().cast::<u8>()).expect("Vec's pointer is never null")
        }
    }

    /// Lays `size` bytes of `arena` out as one big free block and attaches it,
    /// exactly like [`Tree::grow`] does for real OS memory — but skipping
    /// `system_alloc`, so no real OS call happens (see [`FakeArena`]'s doc).
    fn seed(tree: &Tree, arena: &mut FakeArena, size: usize) {
        // SAFETY: `arena`'s buffer is exclusively owned by this call, live for
        // exactly `size` bytes (caller supplies a `size` within `FakeArena::new`'s
        // own allocation), a multiple of `size_of::<BlockHeader>()` and at least
        // `3 * size_of::<BlockHeader>()` (every call site below upholds this).
        let front = unsafe { tree.add_block(arena.ptr(), size) };
        // SAFETY: `front` is live and unused (`add_block`'s own postcondition: it
        // always returns a block freshly marked unused by `coalesce_block`).
        let front = unsafe { NonNull::new_unchecked(front) };
        // SAFETY: forwarded — `front` is live and unused.
        unsafe { tree.attach(Some(front)) };
    }

    #[test]
    fn seeded_alloc_serves_without_touching_the_os() {
        let tree = Tree::new();
        let mut arena = FakeArena::new(4096);
        seed(&tree, &mut arena, 4096);
        let ptr = tree.alloc(64).expect("seeded arena has room");
        assert_eq!(tree.allocated(), 0, "must not have called os::map");
        // SAFETY: `ptr` is a live allocation of at least 64 bytes.
        unsafe { ptr.as_ptr().write_bytes(0xAB, 64) };
    }

    #[test]
    fn alloc_splits_remainder_which_stays_available() {
        let tree = Tree::new();
        let mut arena = FakeArena::new(4096);
        seed(&tree, &mut arena, 4096);
        let a = tree.alloc(64).expect("seeded arena has room");
        // The remainder (far bigger than SPLIT_REMAINDER_MIN) was split off and
        // attached; a second, disjoint allocation must still succeed from it without
        // any OS growth.
        let b = tree.alloc(64).expect("split remainder must be available");
        assert_ne!(a, b);
        assert_eq!(tree.allocated(), 0, "must not have called os::map");
    }

    #[test]
    fn free_then_alloc_same_size_reuses_mr_cached_block() {
        let tree = Tree::new();
        let mut arena = FakeArena::new(4096);
        seed(&tree, &mut arena, 4096);
        let a = tree.alloc(64).expect("seeded arena has room");
        // SAFETY: `a` is a live allocation this `tree` produced.
        unsafe { tree.free(a) };
        let b = tree.alloc(64).expect("freed block must be reusable");
        // The most-recently-freed block is checked first and fits exactly: the
        // fast path must return the very same address, not a different free region.
        assert_eq!(a, b);
    }

    #[test]
    fn free_coalesces_adjacent_blocks_enabling_a_larger_alloc() {
        let tree = Tree::new();
        let mut arena = FakeArena::new(4096);
        seed(&tree, &mut arena, 4096);
        // Three sequential allocations carve up the same seeded region in order (the
        // MR-cache-first extract path always prefers the just-split remainder).
        let a = tree.alloc(64).expect("seeded arena has room");
        let b = tree.alloc(64).expect("seeded arena has room");
        let c = tree.alloc(64).expect("seeded arena has room");
        // SAFETY: `b` is a live allocation this `tree` produced.
        unsafe { tree.free(b) };
        // SAFETY: `a` is a live allocation this `tree` produced.
        unsafe { tree.free(a) };
        // `a` and `b`'s space must now be one merged free block: an allocation
        // bigger than either alone (but within their combined span) must succeed
        // without touching the OS.
        let combined = tree
            .alloc(64 + 64 + 32)
            .expect("coalesced span must fit this");
        assert_eq!(tree.allocated(), 0, "must not have called os::map");
        // SAFETY: `c` is a live allocation this `tree` produced.
        unsafe { tree.free(c) };
        // SAFETY: `combined` is a live allocation this `tree` produced.
        unsafe { tree.free(combined) };
    }

    #[test]
    fn small_and_large_free_blocks_are_both_retrievable_past_the_mr_cache() {
        let tree = Tree::new();
        let mut arena = FakeArena::new(8192);
        seed(&tree, &mut arena, 8192);
        let small = tree.alloc(64).expect("seeded arena has room"); // <= MAX_SMALL_ALLOCATION once freed
        let large = tree
            .alloc(MAX_SMALL_ALLOCATION + 64)
            .expect("seeded arena has room");
        let spacer = tree.alloc(64).expect("seeded arena has room");
        // SAFETY: `small` is a live allocation this `tree` produced.
        unsafe { tree.free(small) };
        // SAFETY: `large` is a live allocation this `tree` produced.
        unsafe { tree.free(large) };
        // `large`'s free happened after `small`'s, so `small` was pushed out of the
        // MR cache into `small_free_list` (its size is `<= MAX_SMALL_ALLOCATION`) —
        // and is still retrievable via a fresh small allocation.
        let small_again = tree
            .alloc(64)
            .expect("small_free_list entry must be reusable");
        // `large` itself is the current MR block; freeing `spacer` (unrelated, since
        // it's not physically adjacent to `large` after the two frees above) pushes
        // `large` into `free_tree` (its size is `> MAX_SMALL_ALLOCATION`).
        // SAFETY: `spacer` is a live allocation this `tree` produced.
        unsafe { tree.free(spacer) };
        let large_again = tree
            .alloc(MAX_SMALL_ALLOCATION + 64)
            .expect("free_tree entry must be reusable");
        assert_eq!(tree.allocated(), 0, "must not have called os::map");
        // SAFETY: `small_again` is a live allocation this `tree` produced.
        unsafe { tree.free(small_again) };
        // SAFETY: `large_again` is a live allocation this `tree` produced.
        unsafe { tree.free(large_again) };
    }

    #[test]
    fn alloc_aligned_respects_every_requested_alignment() {
        let tree = Tree::new();
        let mut arena = FakeArena::new(8192);
        seed(&tree, &mut arena, 8192);
        for &alignment in &[16usize, 32, 64, 128, 256] {
            let ptr = tree
                .alloc_aligned(48, alignment)
                .expect("seeded arena has room");
            assert_eq!(
                ptr.addr().get() % alignment,
                0,
                "misaligned for requested alignment {alignment}"
            );
            // SAFETY: `ptr` is a live allocation this `tree` produced.
            unsafe { tree.free(ptr) };
        }
        assert_eq!(tree.allocated(), 0, "must not have called os::map");
    }

    #[test]
    fn realloc_shrink_splits_off_a_reusable_remainder() {
        let tree = Tree::new();
        let mut arena = FakeArena::new(4096);
        seed(&tree, &mut arena, 4096);
        let a = tree.alloc(512).expect("seeded arena has room");
        // SAFETY: `a` is a live allocation this `tree` produced.
        unsafe { a.as_ptr().write_bytes(0xCD, 512) };
        // SAFETY: `a` is a live allocation this `tree` produced.
        let shrunk = unsafe { tree.realloc(a, 64) }.expect("shrinking never fails");
        assert_eq!(shrunk, a, "shrinking must not move the block");
        // The remainder split off by the shrink must be available for reuse.
        let reused = tree.alloc(128).expect("split remainder must be available");
        assert_eq!(tree.allocated(), 0, "must not have called os::map");
        // SAFETY: `shrunk` is a live allocation this `tree` produced.
        unsafe { tree.free(shrunk) };
        // SAFETY: `reused` is a live allocation this `tree` produced.
        unsafe { tree.free(reused) };
    }

    #[test]
    fn realloc_grows_in_place_over_a_following_free_block() {
        let tree = Tree::new();
        let mut arena = FakeArena::new(4096);
        seed(&tree, &mut arena, 4096);
        let a = tree.alloc(64).expect("seeded arena has room");
        // SAFETY: `a` is valid for at least 64 bytes.
        unsafe { a.as_ptr().write_bytes(0xEF, 64) };
        // The remainder after `a` is free (split off and attached by `alloc` above);
        // growing into it must succeed in place.
        // SAFETY: `a` is a live allocation this `tree` produced.
        let grown = unsafe { tree.realloc(a, 512) }.expect("must grow into the free remainder");
        assert_eq!(
            grown, a,
            "growing into a following free block must not move it"
        );
        assert_eq!(tree.allocated(), 0, "must not have called os::map");
        // SAFETY: the first 64 bytes must have been preserved across the in-place grow.
        let preserved = unsafe { core::slice::from_raw_parts(grown.as_ptr(), 64) };
        assert!(preserved.iter().all(|&b| b == 0xEF));
        // SAFETY: `grown` is a live allocation this `tree` produced.
        unsafe { tree.free(grown) };
    }

    #[test]
    fn realloc_falls_back_to_alloc_copy_free_when_boxed_in() {
        let tree = Tree::new();
        let mut arena = FakeArena::new(4096);
        seed(&tree, &mut arena, 4096);
        let a = tree.alloc(64).expect("seeded arena has room");
        // SAFETY: `a` is valid for at least 64 bytes.
        unsafe { a.as_ptr().write_bytes(0x11, 64) };
        // `b` immediately follows `a`, leaving no free neighbour for `a` to grow into.
        let b = tree.alloc(64).expect("seeded arena has room");
        // SAFETY: `a` is a live allocation this `tree` produced.
        let moved = unsafe { tree.realloc(a, 512) }.expect("falls back to a fresh allocation");
        assert_ne!(moved, a, "boxed-in growth must relocate");
        assert_eq!(tree.allocated(), 0, "must not have called os::map");
        // SAFETY: the first 64 bytes must have been preserved across the copy.
        let preserved = unsafe { core::slice::from_raw_parts(moved.as_ptr(), 64) };
        assert!(preserved.iter().all(|&byte| byte == 0x11));
        // SAFETY: `moved` is a live allocation this `tree` produced.
        unsafe { tree.free(moved) };
        // SAFETY: `b` is a live allocation this `tree` produced.
        unsafe { tree.free(b) };
    }

    #[test]
    fn resize_reports_grown_size_without_moving() {
        let tree = Tree::new();
        let mut arena = FakeArena::new(4096);
        seed(&tree, &mut arena, 4096);
        let a = tree.alloc(64).expect("seeded arena has room");
        // SAFETY: `a` is a live allocation this `tree` produced.
        let new_size = unsafe { tree.resize(a, 512) };
        assert!(new_size >= 512);
        // `resize` never moves the block — verify it's still usable as a 512-byte
        // region at its original address.
        // SAFETY: `resize` grew `a` in place to at least 512 bytes.
        unsafe { a.as_ptr().write_bytes(0x22, 512) };
        assert_eq!(tree.allocated(), 0, "must not have called os::map");
        // SAFETY: `a` is a live allocation this `tree` produced.
        unsafe { tree.free(a) };
    }

    #[test]
    fn resize_reports_unchanged_size_when_it_cannot_grow() {
        let tree = Tree::new();
        let mut arena = FakeArena::new(4096);
        seed(&tree, &mut arena, 4096);
        let a = tree.alloc(64).expect("seeded arena has room");
        let original_size = {
            // SAFETY: `a` is a live allocation this `tree` produced; querying with
            // its own current size must be a no-op that reports that same size.
            unsafe { tree.resize(a, 64) }
        };
        let _b = tree.alloc(64).expect("seeded arena has room"); // boxes `a` in
        // SAFETY: `a` is a live allocation this `tree` produced.
        let after = unsafe { tree.resize(a, 4096) };
        assert_eq!(
            after, original_size,
            "boxed-in resize must report the unchanged size, never fail or move"
        );
        // SAFETY: `a` is a live allocation this `tree` produced.
        unsafe { tree.free(a) };
    }

    // `tree_alloc_free_purge_returns_memory_to_os` is the one test in this module
    // that calls real `Tree::alloc`/`grow`/`purge` against actual OS memory (it must:
    // `purge` returning memory to the OS is exactly the behaviour under test, and
    // `os::unmap` is unsound to call on anything but real `os::map` memory — see
    // `FakeArena`'s doc). Under Miri both sides of that pair are `os::test_vm`'s
    // heap-backed stand-in, so the test runs there too.
    #[test]
    fn tree_alloc_free_purge_returns_memory_to_os() {
        let tree = Tree::new();
        let a = tree.alloc(64).expect("OS map failed");
        assert!(tree.allocated() > 0);
        // SAFETY: `a` is a live allocation this `tree` produced.
        unsafe { tree.free(a) };
        tree.purge();
        assert_eq!(
            tree.allocated(),
            0,
            "a freshly-grown, now fully-free arena must be fully reclaimed"
        );
    }

    // `docs/errata/README.md` E12: a header or a tree node made in a block's payload
    // must not read the bytes it replaces, which the program may never have initialised.
    // Only Miri sees such a read, so natively these tests check the results alone. Each of
    // the four short ones is for one place where such a word is replaced.

    /// Makes `len` payload bytes of `ptr` uninitialised again, as a program does that
    /// stores a value with padding, or moves a `MaybeUninit`, into its allocation.
    ///
    /// # Safety
    /// `ptr` must be valid for writes of `len` bytes that nothing else uses.
    unsafe fn uninitialise(ptr: NonNull<u8>, len: usize) {
        const CHUNK: usize = 4096;
        let source = [const { MaybeUninit::<u8>::uninit() }; CHUNK];
        for offset in (0..len).step_by(CHUNK) {
            // SAFETY: `offset < len`, within the bytes `ptr` is valid for.
            let to = unsafe { ptr.as_ptr().byte_add(offset) };
            let count = CHUNK.min(len - offset);
            // SAFETY: `source` holds `CHUNK >= count` bytes; `to` is valid for the
            // `len - offset >= count` that are left; the two do not overlap.
            unsafe { to.copy_from_nonoverlapping(source.as_ptr().cast::<u8>(), count) };
        }
    }

    /// The whole payload a live allocation has, which may exceed its request.
    ///
    /// # Safety
    /// `ptr` must be a live allocation of a `Tree`.
    unsafe fn payload_size(ptr: NonNull<u8>) -> usize {
        // SAFETY: `ptr` is a payload a `Tree` returned (this function's contract).
        let bl = unsafe { block::ptr_get_block_header(ptr.as_ptr()) };
        // SAFETY: `bl` is that allocation's live header.
        unsafe { BlockHeader::size(bl) }
    }

    #[test]
    fn split_does_not_read_the_bytes_it_replaces() {
        let tree = Tree::new();
        let a = tree.alloc(4096).expect("OS map failed");
        // SAFETY: `a` is a live allocation of 4096 bytes.
        unsafe { uninitialise(a, 4096) };
        // SAFETY: `a` is a live allocation this `tree` produced.
        unsafe { tree.free(a) };
        // Takes the front of the block just freed; the rest gets a header inside `a`.
        let b = tree.alloc(992).expect("the freed block has room");
        assert_eq!(a, b);
        // SAFETY: `b` is a live allocation this `tree` produced.
        unsafe { tree.free(b) };
        tree.purge();
        assert_eq!(tree.allocated(), 0);
    }

    #[test]
    fn shift_does_not_read_the_bytes_it_replaces() {
        let tree = Tree::new();
        let a = tree.alloc(4096).expect("OS map failed");
        let gap = a.addr().get().next_multiple_of(64) - a.addr().get();
        assert!(
            (1..size_of::<BlockHeader>() + MIN_BLOCK_SIZE).contains(&gap),
            "the gap must be shifted over, not split off"
        );
        // Only the bytes the moved header can land on, so that the split of the rest of
        // the block reads initialised ones.
        // SAFETY: `a` is a live allocation of 4096 bytes.
        unsafe { uninitialise(a, 64) };
        // SAFETY: `a` is a live allocation this `tree` produced.
        unsafe { tree.free(a) };
        let b = tree
            .alloc_aligned(992, 64)
            .expect("the freed block has room");
        assert_eq!(b.addr().get(), a.addr().get() + gap);
        // SAFETY: `b` is a live allocation this `tree` produced.
        unsafe { tree.free(b) };
        tree.purge();
        assert_eq!(tree.allocated(), 0);
    }

    /// Frees three 512-byte blocks in turn, with used blocks between them. Freeing the
    /// second puts the first in the tree, as a new node; freeing the third puts the second
    /// there, chained to the first (the sizes are equal). The payload of block `dirty` is
    /// uninitialised when it is freed.
    fn insert_over_uninitialised(dirty: usize) {
        let tree = Tree::new();
        let blocks = [(); 3].map(|()| {
            let block = tree.alloc(512).expect("OS map failed");
            (block, tree.alloc(64).expect("OS map failed"))
        });
        for (i, (block, _)) in blocks.into_iter().enumerate() {
            if i == dirty {
                // SAFETY: `block` is a live allocation of 512 bytes.
                unsafe { uninitialise(block, 512) };
            }
            // SAFETY: `block` is a live allocation this `tree` produced.
            unsafe { tree.free(block) };
        }
        for (_, between) in blocks {
            // SAFETY: `between` is a live allocation this `tree` produced.
            unsafe { tree.free(between) };
        }
        tree.purge();
        assert_eq!(tree.allocated(), 0);
    }

    #[test]
    fn insert_does_not_read_the_bytes_the_node_replaces() {
        insert_over_uninitialised(0);
    }

    #[test]
    fn chained_insert_does_not_read_the_bytes_the_node_replaces() {
        insert_over_uninitialised(1);
    }

    /// Random operations, each payload uninitialised from its first byte to its last.
    #[test]
    fn random_operations_never_read_uninitialised_payloads() {
        const OPERATIONS: usize = 600;
        let mut state = 77_777_u32;
        let mut random = move |bound: usize| {
            // xorshift32, seeded for reproducibility.
            state ^= state << 13;
            state ^= state >> 17;
            state ^= state << 5;
            usize::try_from(state).expect("64-bit targets only") % bound
        };
        let tree = Tree::new();
        let mut live: Vec<NonNull<u8>> = Vec::new();
        for _ in 0..OPERATIONS {
            let bound = 300 << (2 * random(4)); // up to 19,200 bytes
            // Half of the sizes are equal, so that free blocks also chain in the tree.
            let size = if random(2) == 0 {
                512
            } else {
                1 + random(bound)
            };
            let alignment = 8_usize << random(8);
            let operation = random(12);
            let allocates = live.is_empty() || operation < 4;
            if allocates {
                let new = if operation % 2 == 0 {
                    tree.alloc(size)
                } else {
                    tree.alloc_aligned(size, alignment)
                };
                live.push(new.expect("OS map failed"));
            } else {
                let index = random(live.len());
                let ptr = live.swap_remove(index);
                match operation {
                    4 | 5 => {
                        // SAFETY: `ptr` is a live allocation this `tree` produced.
                        let new = unsafe { tree.realloc(ptr, size) };
                        live.push(new.expect("OS map failed"));
                    }
                    6 => {
                        // `realloc_aligned` asks for a pointer that is already aligned.
                        let alignment = alignment.min(1 << ptr.addr().trailing_zeros());
                        // SAFETY: `ptr` is a live allocation this `tree` produced, aligned
                        // to `alignment`.
                        let new = unsafe { tree.realloc_aligned(ptr, size, alignment) };
                        live.push(new.expect("OS map failed"));
                    }
                    7 => {
                        // SAFETY: `ptr` is a live allocation this `tree` produced.
                        let _ = unsafe { tree.resize(ptr, size) };
                        live.push(ptr);
                    }
                    // SAFETY: `ptr` is a live allocation this `tree` produced, and is no
                    // longer in `live`.
                    _ => unsafe { tree.free(ptr) },
                }
            }
            if allocates || operation < 8 {
                if let Some(&ptr) = live.last() {
                    // SAFETY: `ptr` is a live allocation this `tree` produced.
                    let len = unsafe { payload_size(ptr) };
                    // SAFETY: `ptr`'s payload is `len` bytes, used by this test alone.
                    unsafe { uninitialise(ptr, len) };
                }
            } else if operation == 11 {
                tree.purge();
            }
        }
        for ptr in live {
            // SAFETY: `ptr` is a live allocation this `tree` produced.
            unsafe { tree.free(ptr) };
        }
        tree.purge();
        assert_eq!(tree.allocated(), 0);
    }
}
