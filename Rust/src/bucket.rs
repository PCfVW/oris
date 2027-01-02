// SPDX-License-Identifier: MIT OR Apache-2.0
//! The small-allocation path: fixed-size-class buckets over OS pages.
//!
//! Ports `Cpp/hpha.h`/`hpha.cpp`'s `allocator::bucket`, `allocator::page`, the
//! `bucket_*` methods, and the `bucket_spacing_function*`/`is_small_allocation`/
//! `clamp_small_allocation` size-class math. Self-contained: no dependency on
//! `rbtree.rs`/`block.rs` (mirrors HPHA, where the bucket and tree allocators share
//! only the top-level `allocator` class, not each other's internals).
//!
//! # Layout
//! Each 64 KiB OS page holds a singly-linked free list of `elem_size`-sized slots,
//! with a [`Page`] bookkeeping struct at the very tail (`PAGE_SIZE - size_of::<Page>()`
//! into the mapping) — [`ptr_get_page`] recovers it from any payload pointer with one
//! alignment step. A [`Bucket`] owns the (possibly-empty, possibly-full) list of pages
//! serving one size class; [`Buckets`] owns all 32 size classes plus the running
//! allocated-byte counter (`allocator::mTotalAllocatedSizeBuckets`), and the set of all
//! bucket pages (`pages.rs`), by which a pointer is known to be a slot of one.
//!
//! # Testability vs. the OS boundary
//! `os.rs` documents why Miri cannot interpret `VirtualAlloc`/`mmap` at all. Rather
//! than let that block Miri coverage of *this* module's actual bug-prone logic
//! (free-list threading, page-full/page-empty transitions, marker checks), page
//! initialization is factored into [`init_page_at`] — given an already-acquired
//! `PAGE_SIZE`-aligned buffer, thread its free list and place a `Page` at the tail.
//! Production code reaches it only through [`Buckets::system_alloc`] (which calls
//! `os::map` first); tests call it directly against a heap-backed buffer, giving full
//! Miri coverage of the part that actually varies by allocation pattern.

use crate::home::Home;
#[cfg(feature = "trace")]
use crate::letopis::{Event, MapKind, Tap};
use crate::list::{IntrusiveList, ListLink, ListNode};
use crate::os;
use crate::pages::PageSet;
use core::cell::Cell;
use core::ptr::NonNull;

/// `log2` of the smallest bucket size class. Ports `MIN_ALLOCATION_LOG2`.
pub(crate) const MIN_ALLOCATION_LOG2: usize = 3;
/// The smallest bucket size class, in bytes. Ports `MIN_ALLOCATION`.
pub(crate) const MIN_ALLOCATION: usize = 1 << MIN_ALLOCATION_LOG2; // 8
/// `log2` of the largest small allocation. Ports `MAX_SMALL_ALLOCATION_LOG2`.
pub(crate) const MAX_SMALL_ALLOCATION_LOG2: usize = 8;
/// The largest allocation still served by the bucket path; anything larger goes to
/// the tree allocator. Ports `MAX_SMALL_ALLOCATION`.
pub(crate) const MAX_SMALL_ALLOCATION: usize = 1 << MAX_SMALL_ALLOCATION_LOG2; // 256
/// The number of bucket size classes, at [`MIN_ALLOCATION`]-byte spacing from
/// [`MIN_ALLOCATION`] to [`MAX_SMALL_ALLOCATION`]. Ports `NUM_BUCKETS`.
pub(crate) const NUM_BUCKETS: usize = MAX_SMALL_ALLOCATION / MIN_ALLOCATION; // 32

/// Whether `size` belongs on the bucket path (`false` routes to the tree allocator).
/// Ports `allocator::is_small_allocation` exactly, including its `size +
/// MEMORY_GUARD_SIZE <= MAX_SMALL_ALLOCATION` shape (`Cpp/hpha.h`'s own
/// `is_small_allocation`) — with the feature off, `MEMORY_GUARD_SIZE` is 0 and this
/// is exactly the v0.1.x threshold. `saturating_add` rather than a bare `+`: `size`
/// is caller-controlled and this threshold (256) is tiny next to `usize::MAX`, so a
/// wrap here would falsely report a pathologically huge request as "small" — the
/// same "no request that was ever satisfiable changes behaviour" reasoning
/// `tree::MAX_ALLOCATION`'s own doc gives, applied to the opposite direction (a
/// wrap making something falsely fit, not falsely overflow).
#[must_use]
pub(crate) const fn is_small_allocation(size: usize) -> bool {
    size.saturating_add(crate::guard::MEMORY_GUARD_SIZE) <= MAX_SMALL_ALLOCATION
}

/// Raises a request so that it, plus the memory guard, fills at least the smallest bucket
/// size class. Ports `allocator::clamp_small_allocation` exactly:
/// `(s + MEMORY_GUARD_SIZE < MIN_ALLOCATION) ? MIN_ALLOCATION - MEMORY_GUARD_SIZE : s`.
///
/// Without `debug-allocator` (a guard of 0) this is `max(size, MIN_ALLOCATION)`. With it (a
/// guard of 16, already more than `MIN_ALLOCATION`) it never raises anything: the guard alone
/// fills the smallest class, so the debug record keeps the caller's size and the guard bytes
/// start right after it, as in HPHA (`docs/errata/README.md` E10's correction note).
///
/// Two departures in form, none in value on any size HPHA's own `+` does not wrap:
/// `saturating_add`, as in [`is_small_allocation`], because `realloc` clamps *before* it
/// tests smallness, so `size` can be huge, where HPHA's wrapping `+` would turn the last
/// `MEMORY_GUARD_SIZE` values below `usize::MAX` into tiny ones; and `wrapping_sub`, HPHA's
/// `size_t` subtraction, which would wrap only for a guard of `MIN_ALLOCATION` or more, when
/// this branch cannot be taken.
#[must_use]
pub(crate) const fn clamp_small_allocation(size: usize) -> usize {
    if size.saturating_add(crate::guard::MEMORY_GUARD_SIZE) < MIN_ALLOCATION {
        MIN_ALLOCATION.wrapping_sub(crate::guard::MEMORY_GUARD_SIZE)
    } else {
        size
    }
}

/// The bucket index serving `size` (rounding up to the next size class). Ports
/// `allocator::bucket_spacing_function`.
///
/// # Panics (debug only)
/// If `size` is 0 or exceeds [`MAX_SMALL_ALLOCATION`] — callers are expected to have
/// already applied [`clamp_small_allocation`]/[`is_small_allocation`].
#[must_use]
pub(crate) const fn bucket_spacing_function(size: usize) -> usize {
    debug_assert!(size > 0 && size <= MAX_SMALL_ALLOCATION);
    ((size + (MIN_ALLOCATION - 1)) >> MIN_ALLOCATION_LOG2) - 1
}

/// The bucket index serving `size`, when `size` is already known to be an exact
/// multiple of [`MIN_ALLOCATION`] (cheaper than [`bucket_spacing_function`] — no
/// rounding needed). Ports `allocator::bucket_spacing_function_aligned`.
#[must_use]
pub(crate) const fn bucket_spacing_function_aligned(size: usize) -> usize {
    debug_assert!(size > 0 && size % MIN_ALLOCATION == 0 && size <= MAX_SMALL_ALLOCATION);
    (size >> MIN_ALLOCATION_LOG2) - 1
}

/// The element size served by bucket `index`. Ports
/// `allocator::bucket_spacing_function_inverse`.
#[must_use]
pub(crate) const fn bucket_spacing_function_inverse(index: usize) -> usize {
    debug_assert!(index < NUM_BUCKETS);
    (index + 1) << MIN_ALLOCATION_LOG2
}

/// One free slot in a page's intra-page free list — a plain singly-linked list
/// (distinct from `list.rs`'s doubly-linked `ListLink`, and from `Page`'s own
/// [`ListLink`] membership in its `Bucket`'s page list). Ports `free_link`.
#[repr(C)]
#[allow(clippy::exhaustive_structs)]
// EXHAUSTIVE: on-heap ABI mirrored by orisnitsa's extern struct equivalent; frozen.
pub(crate) struct FreeLink {
    /// The next free slot, or null at the end of the list. Byte offset 0.
    next: *mut FreeLink,
}

impl FreeLink {
    /// # Safety
    /// `this` must be live.
    #[must_use]
    unsafe fn next(this: *mut FreeLink) -> *mut FreeLink {
        // SAFETY: caller guarantees `this` is live; reads one field.
        unsafe { (*this).next }
    }

    /// # Safety
    /// `this` must be live.
    unsafe fn set_next(this: *mut FreeLink, next: *mut FreeLink) {
        // SAFETY: caller guarantees `this` is live; writes one field.
        unsafe { (*this).next = next };
    }
}

/// The bookkeeping struct at the tail of every bucket-owned OS page. Ports
/// `allocator::page`.
///
/// # Invariants
/// - Lives at exactly `PAGE_SIZE - size_of::<Page>()` bytes into a `PAGE_SIZE`-aligned
///   mapping — [`ptr_get_page`] depends on this.
/// - `free_list` is null exactly when every slot in the page is allocated
///   ([`Page::is_full`]).
/// - `marker` names the owning bucket (see [`Bucket::marker`]). HPHA tells a bucket pointer
///   from a tree pointer by it; here only the debug check behind
///   [`crate::bucket::Buckets::ptr_in_bucket`] reads it. It stays because this layout, HPHA's,
///   fixes how many slots a page has.
#[repr(C)]
#[allow(clippy::exhaustive_structs)]
// EXHAUSTIVE: on-heap ABI mirrored by orisnitsa's extern struct equivalent; frozen.
pub(crate) struct Page {
    /// This page's membership in its `Bucket`'s page list. Byte offset 0, 8-byte
    /// aligned there (required by [`ListNode`]; every `Page` position is itself
    /// 8-aligned, see [`ptr_get_page`]'s `// ALIGN:` reasoning).
    link: ListLink,
    /// Head of this page's intra-page free-slot list, or null if full. Byte offset
    /// 16 (64-bit), 8-byte aligned (immediately follows `link`, itself a multiple of
    /// 8 bytes).
    free_list: *mut FreeLink,
    /// This page's bucket index — `bucket_spacing_function_aligned(elem_size)`. Byte
    /// offset 24 (64-bit), 2-byte aligned (`u16`'s own alignment).
    bucket_index: u16,
    /// Number of currently-allocated slots in this page. Byte offset 26 (64-bit),
    /// 2-byte aligned.
    use_count: u16,
    /// `owning_bucket.marker() ^ (this page's own truncated address)`. See
    /// [`Bucket::marker`]. Byte offset 28 (64-bit), 4-byte aligned (`u32`'s own
    /// alignment; `bucket_index` + `use_count` together total 4 bytes, keeping this
    /// field's offset a multiple of 4 with no padding needed).
    marker: u32,
}

// link (2 words) + free_list (1 word) + {bucket_index, use_count, marker} packed
// into 1 word (2 + 2 + 4 = 8 bytes) = 4 words on 64-bit.
const _: () = assert!(size_of::<Page>() == 4 * size_of::<usize>());

impl Page {
    // SAFETY-bearing accessors (one raw dereference each, matching the rest of the
    // crate's intrusive-node modules).

    /// # Safety
    /// `this` must be live.
    #[must_use]
    unsafe fn raw_free_list(this: *mut Page) -> *mut FreeLink {
        // SAFETY: caller guarantees `this` is live; reads one field.
        unsafe { (*this).free_list }
    }

    /// # Safety
    /// `this` must be live.
    unsafe fn raw_set_free_list(this: *mut Page, val: *mut FreeLink) {
        // SAFETY: caller guarantees `this` is live; writes one field.
        unsafe { (*this).free_list = val };
    }

    /// # Safety
    /// `this` must be live.
    #[must_use]
    unsafe fn raw_use_count(this: *mut Page) -> u16 {
        // SAFETY: caller guarantees `this` is live; reads one field.
        unsafe { (*this).use_count }
    }

    /// # Safety
    /// `this` must be live.
    unsafe fn raw_set_use_count(this: *mut Page, val: u16) {
        // SAFETY: caller guarantees `this` is live; writes one field.
        unsafe { (*this).use_count = val };
    }

    /// The element size this page's slots serve.
    ///
    /// # Safety
    /// `this` must be live.
    #[must_use]
    pub(crate) unsafe fn elem_size(this: *mut Page) -> usize {
        // SAFETY: caller guarantees `this` is live; reads one field.
        let index = unsafe { (*this).bucket_index };
        bucket_spacing_function_inverse(usize::from(index))
    }

    /// # Safety
    /// `this` must be live.
    #[must_use]
    pub(crate) unsafe fn bucket_index(this: *mut Page) -> usize {
        // SAFETY: caller guarantees `this` is live; reads one field.
        usize::from(unsafe { (*this).bucket_index })
    }

    /// # Safety
    /// `this` must be live.
    #[must_use]
    pub(crate) unsafe fn is_empty(this: *mut Page) -> bool {
        // SAFETY: forwarded from this function's own contract.
        unsafe { Page::raw_use_count(this) == 0 }
    }

    /// # Safety
    /// `this` must be live.
    #[must_use]
    pub(crate) unsafe fn is_full(this: *mut Page) -> bool {
        // SAFETY: forwarded from this function's own contract.
        unsafe { Page::raw_free_list(this) }.is_null()
    }

    /// # Safety
    /// `this` must be live.
    unsafe fn inc_use_count(this: *mut Page) {
        // SAFETY: `this` is live (this function's contract).
        let count = unsafe { Page::raw_use_count(this) };
        // SAFETY: `this` is live.
        unsafe { Page::raw_set_use_count(this, count + 1) };
    }

    /// # Safety
    /// `this` must be live, with `use_count > 0`.
    unsafe fn dec_use_count(this: *mut Page) {
        // SAFETY: `this` is live (this function's contract).
        let count = unsafe { Page::raw_use_count(this) };
        debug_assert!(count > 0);
        // SAFETY: `this` is live.
        unsafe { Page::raw_set_use_count(this, count - 1) };
    }

    /// Whether `marker` (a candidate owning bucket's marker) is consistent with this
    /// page's own stored, address-mixed marker. Ports `page::check_marker`.
    ///
    /// # Safety
    /// `this` must be live.
    #[must_use]
    pub(crate) unsafe fn check_marker(this: *mut Page, marker: u32) -> bool {
        // SAFETY: caller guarantees `this` is live; reads one field.
        let stored = unsafe { (*this).marker };
        // CAST: usize -> u32, truncating `this`'s own address — mirrors how the
        // marker was seeded in `init_page_at` below; only the low bits need to match.
        #[allow(clippy::as_conversions, clippy::cast_possible_truncation)]
        let addr = this.addr() as u32;
        stored == (marker ^ addr)
    }
}

// SAFETY: `link` is Page's first field (repr(C) guarantees offset 0).
unsafe impl ListNode for Page {}

/// Recovers the [`Page`] bookkeeping struct owning a bucket-path payload pointer.
/// Ports `allocator::ptr_get_page`.
///
/// # Safety
/// `ptr` must point into a page that a call to [`init_page_at`] (directly, or via
/// [`Buckets::system_alloc`]) previously initialized.
#[must_use]
pub(crate) unsafe fn ptr_get_page(ptr: *mut u8) -> *mut Page {
    // ALIGN: round down to the PAGE_SIZE-aligned mapping base (`os::map`'s guarantee,
    // relied on transitively via this function's own contract), then step forward to
    // the Page struct's fixed tail position.
    let page_base = crate::align::align_down(ptr, os::PAGE_SIZE);
    // SAFETY: `page_base` is the live mapping base `ptr` belongs to (this function's
    // contract); `PAGE_SIZE - size_of::<Page>()` stays within that same mapping.
    let page = unsafe { page_base.byte_add(os::PAGE_SIZE - size_of::<Page>()) };
    // ALIGN: `page_base` is PAGE_SIZE-aligned (hence 8-aligned) and
    // `PAGE_SIZE - size_of::<Page>()` is a multiple of 8 (PAGE_SIZE is, size_of::<Page>()
    // is), so `page` is 8-aligned — matches `align_of::<Page>()`.
    #[allow(clippy::cast_ptr_alignment)]
    page.cast::<Page>()
}

/// Acquires one `PAGE_SIZE` buffer (already obtained — from `os::map` in production,
/// or a test's own heap-backed stand-in) and threads it into `elem_size`-sized free
/// slots with a [`Page`] at the tail. Ports the free-list-building loop and the
/// placement-new in `allocator::bucket_grow`, factored out from OS acquisition so it
/// can be exercised under Miri (see the module doc).
///
/// # Safety
/// `mem` must be valid for exactly `PAGE_SIZE` bytes, `PAGE_SIZE`-aligned, and not
/// concurrently accessed. `elem_size` must be a bucket size class
/// (`bucket_spacing_function_inverse` of some index `< NUM_BUCKETS`).
#[must_use]
unsafe fn init_page_at(mem: *mut u8, elem_size: usize, marker: u32) -> NonNull<Page> {
    debug_assert_eq!(mem.addr() % os::PAGE_SIZE, 0);
    debug_assert!(elem_size > 0);
    // The largest multiple of elem_size that leaves room for a trailing Page.
    let usable = os::PAGE_SIZE - size_of::<Page>();
    let slot_count = usable / elem_size;
    debug_assert!(
        u16::try_from(slot_count).is_ok(),
        "use_count would overflow u16"
    );
    let n = slot_count * elem_size;
    let mut i = 0;
    // EXPLICIT: threads the free-list `next` pointer through consecutive slots;
    // `i` is the state (byte offset of the slot being linked), not expressible as an
    // iterator over raw, uninitialized-until-written memory.
    while i < n - elem_size {
        // SAFETY: `mem` is valid for PAGE_SIZE bytes (this function's contract);
        // `i < n - elem_size <= usable` stays within that range.
        let slot = unsafe { mem.byte_add(i) };
        // ALIGN: `mem` is PAGE_SIZE-aligned (this function's contract, `>= 8`);
        // `i` is a multiple of `elem_size`, itself always a multiple of
        // `MIN_ALLOCATION` (8) — `bucket_spacing_function_inverse` only ever
        // returns `(index + 1) << MIN_ALLOCATION_LOG2`. So `slot` is 8-aligned.
        #[allow(clippy::cast_ptr_alignment)]
        let slot = slot.cast::<FreeLink>();
        // SAFETY: `mem` is valid for PAGE_SIZE bytes; `i + elem_size < n <= usable`
        // stays within that range.
        let next_slot = unsafe { mem.byte_add(i + elem_size) };
        // ALIGN: same reasoning as `slot` above (`i + elem_size` is likewise a
        // multiple of 8).
        #[allow(clippy::cast_ptr_alignment)]
        let next_slot = next_slot.cast::<FreeLink>();
        // SAFETY: `slot` is within `mem`'s PAGE_SIZE-byte region (established above);
        // writes one field (this is the slot's first write, establishing it as a
        // live FreeLink — no prior value is ever read).
        unsafe { FreeLink::set_next(slot, next_slot) };
        i += elem_size;
    }
    // SAFETY: `mem` is valid for PAGE_SIZE bytes; `i < n <= usable` stays within range.
    let last_slot = unsafe { mem.byte_add(i) };
    // ALIGN: same reasoning as `slot` above (`i` is a multiple of 8).
    #[allow(clippy::cast_ptr_alignment)]
    let last_slot = last_slot.cast::<FreeLink>();
    // SAFETY: `last_slot` is within `mem`'s PAGE_SIZE-byte region; writes one field
    // (this slot's first write).
    unsafe { FreeLink::set_next(last_slot, core::ptr::null_mut()) };
    debug_assert!(i + elem_size + size_of::<Page>() <= os::PAGE_SIZE);

    // SAFETY: `mem` is PAGE_SIZE-aligned and valid for PAGE_SIZE bytes (this
    // function's contract), so `ptr_get_page` finds the correct, in-bounds tail slot.
    let page = unsafe { ptr_get_page(mem) };
    // CAST: usize -> u32, truncating the page's own address to mix into its stored
    // marker (see `Page::check_marker`); only the low bits need to round-trip.
    #[allow(clippy::as_conversions, clippy::cast_possible_truncation)]
    let page_addr = page.addr() as u32;
    // CAST: usize -> u16, `bucket_spacing_function_aligned` always returns a value
    // `< NUM_BUCKETS` (32), which fits comfortably in u16.
    #[allow(clippy::as_conversions, clippy::cast_possible_truncation)]
    let bucket_index = bucket_spacing_function_aligned(elem_size) as u16;
    // ALIGN: `mem` is PAGE_SIZE-aligned (this function's contract), hence 8-aligned.
    #[allow(clippy::cast_ptr_alignment)]
    let free_list = mem.cast::<FreeLink>();
    let fresh = Page {
        link: ListLink::UNLINKED,
        free_list,
        bucket_index,
        use_count: 0,
        marker: marker ^ page_addr,
    };
    // SAFETY: `page` is a live, in-bounds, correctly-aligned `*mut Page` (established
    // above); this is its first write (placement), so no prior value is dropped.
    unsafe { page.write(fresh) };
    // SAFETY: `page` is non-null (a real position within `mem`'s live allocation).
    unsafe { NonNull::new_unchecked(page) }
}

/// One size class's page list. Ports `allocator::bucket`.
pub(crate) struct Bucket {
    /// This size class's pages, auto-sorted so pages with free slots stay near the
    /// front ([`Bucket::alloc`]/[`Bucket::free`] re-sort on the full/empty transition).
    pages: IntrusiveList<Page>,
}

/// XOR-mixed into every page's stored marker; ports `allocator::bucket::MARKER`.
const MARKER_CONST: u32 = 0x628b_f2b6;

impl Bucket {
    /// Builds an empty bucket. Ports `bucket::bucket` (HPHA's default constructor).
    #[must_use]
    const fn new() -> Self {
        Self {
            pages: IntrusiveList::new(),
        }
    }

    /// A per-instance, deterministic page-ownership marker. HPHA seeds this from
    /// `rand()` at construction; this crate derives it from the bucket's own address
    /// instead (deterministic, no RNG dependency — see `Rust/CONVENTIONS.md`'s
    /// determinism rule). The value only feeds [`Page::check_marker`]'s sanity check
    /// (never state-transition logic), so this substitution doesn't touch the
    /// cross-port invariant. Ports `bucket::marker`.
    #[must_use]
    pub(crate) fn marker(&self) -> u32 {
        // PROVENANCE: address read for its bit pattern only, never turned back into
        // a pointer — no provenance is created or consumed here.
        // CAST: usize -> u32, truncating this bucket's own address (matches HPHA's
        // `(unsigned)((size_t)this)`).
        #[allow(clippy::as_conversions, clippy::cast_possible_truncation)]
        let addr = core::ptr::from_ref(self).addr() as u32;
        addr ^ MARKER_CONST
    }

    /// The first page with a free slot, if any page in this bucket has one. Ports
    /// `bucket::get_free_page`.
    #[must_use]
    fn get_free_page(&self) -> Option<NonNull<Page>> {
        let front = self.pages.front()?;
        // SAFETY: `front` is live (just returned by the list above).
        if unsafe { Page::is_full(front.as_ptr()) } {
            None
        } else {
            Some(front)
        }
    }

    /// Adds a freshly-grown page (with a full free list) to this bucket. Ports the
    /// `mBuckets[bi].add_free_page(p)` call in `allocator::bucket_alloc(_direct)`.
    fn add_free_page(&self, page: NonNull<Page>) {
        self.pages.push_front(page);
    }

    /// Allocates one slot from `page`, which must have a free slot. Ports
    /// `bucket::alloc`.
    ///
    /// # Safety
    /// `page` must be live, currently a member of this bucket's page list, and not full.
    #[must_use]
    unsafe fn alloc(&self, page: NonNull<Page>) -> NonNull<u8> {
        // SAFETY: caller guarantees `page` is live and not full.
        unsafe { Page::inc_use_count(page.as_ptr()) };
        // SAFETY: `page` is live; reads one field.
        let free = unsafe { Page::raw_free_list(page.as_ptr()) };
        debug_assert!(!free.is_null(), "caller guaranteed page was not full");
        // SAFETY: `free` is live (a page's free-list head is always a live slot when
        // the list is non-empty, which the caller's "not full" contract guarantees).
        let next = unsafe { FreeLink::next(free) };
        // SAFETY: `page` is live; writes one field.
        unsafe { Page::raw_set_free_list(page.as_ptr(), next) };
        if next.is_null() {
            // The page just became full: move it to the back so mostly-empty pages
            // stay near the front of the list, matching HPHA's own auto-sort.
            crate::list::unlink_node(page);
            self.pages.push_back(page);
        }
        // SAFETY: `free` is non-null (checked above) and was this page's live
        // free-list head, i.e. a valid, exclusively-owned slot of `page`'s elem_size.
        unsafe { NonNull::new_unchecked(free.cast::<u8>()) }
    }

    /// Returns `ptr` (a slot of `page`) to `page`'s free list. Ports `bucket::free`.
    ///
    /// # Safety
    /// `page` must be live and currently a member of this bucket's page list. `ptr`
    /// must be a slot this bucket previously handed out from `page` via
    /// [`Bucket::alloc`], not currently free.
    unsafe fn free(&self, page: NonNull<Page>, ptr: NonNull<u8>) {
        // SAFETY: `page` is live (this function's contract); reads one field.
        let free = unsafe { Page::raw_free_list(page.as_ptr()) };
        let link = ptr.cast::<FreeLink>();
        // SAFETY: `link` is `ptr`, a live, exclusively-owned slot per this function's
        // contract; writes one field (reclaiming it as a free-list node).
        unsafe { FreeLink::set_next(link.as_ptr(), free) };
        // SAFETY: `page` is live; writes one field.
        unsafe { Page::raw_set_free_list(page.as_ptr(), link.as_ptr()) };
        // SAFETY: `page` is live, with `use_count > 0` (it owned `ptr` as an
        // allocated slot per this function's contract).
        unsafe { Page::dec_use_count(page.as_ptr()) };
        if free.is_null() {
            // The page was previously full: move it to the front, matching HPHA's
            // own auto-sort (freshly-freed pages are the best candidates to reuse).
            crate::list::unlink_node(page);
            self.pages.push_front(page);
        }
    }
}

/// All 32 bucket size classes, plus the bucket path's running allocated-byte total.
/// Ports the bucket-related slice of `allocator` (`mBuckets`,
/// `mTotalAllocatedSizeBuckets`, and the free `bucket_*` methods).
// `buckets` starting with the struct's own name is the clearest name for "the array of
// buckets"; the lint only fires now that a third field (`home`) exists.
#[allow(clippy::struct_field_names)]
pub(crate) struct Buckets {
    /// One [`Bucket`] per size class, indexed by [`bucket_spacing_function`] and its
    /// variants.
    buckets: [Bucket; NUM_BUCKETS],
    /// Total bytes currently mapped for the bucket path (whole `PAGE_SIZE` pages).
    /// Interior-mutable: every `Buckets` method takes `&self` (see `list.rs`'s
    /// `IntrusiveList` doc for why the allocator's subsystems are `&self`-shaped
    /// throughout, anticipating the `GlobalAlloc` boundary). A plain `Cell<usize>`
    /// suffices here — unlike the list/tree sentinels, this field never stores a
    /// pointer, so it has none of their Tree-Borrows persistence hazard.
    allocated_bytes: Cell<usize>,
    /// The address of every page in `buckets`' lists, and nothing else: what
    /// [`Buckets::ptr_in_bucket`] answers from. Its own table is not in `allocated_bytes`,
    /// and has no transition event: HPHA has no such table (see `pages.rs`).
    pages: PageSet,
    /// Where this value stood when it first mapped a page; lets `Drop` refuse to walk
    /// sentinels that a later move left pointing at the old address (see [`Home`]).
    home: Home,
    /// Where this path's transition events go (`letopis`; empty unless a replay installed
    /// a log). Present only with the `trace` feature.
    #[cfg(feature = "trace")]
    tap: Tap,
}

impl Buckets {
    #[must_use]
    pub(crate) const fn new() -> Self {
        // `core::array::from_fn` isn't callable in a const context; the
        // `[const { .. }; N]` repeat-expression form is — it evaluates `Bucket::new()`
        // once per array slot at compile time, which is what lets `Orisnik::new`
        // (and therefore `Buckets::new`) stay `const fn`, needed for the standard
        // `#[global_allocator] static ALLOCATOR: Orisnik = Orisnik::new();` pattern
        // (a `static`'s initializer must be const-evaluable).
        Self {
            buckets: [const { Bucket::new() }; NUM_BUCKETS],
            allocated_bytes: Cell::new(0),
            pages: PageSet::new(),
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

    /// Emits `page-refill` if `page` is full — called just before a slot goes back to it,
    /// which is exactly when `Bucket::free` will move it to the front of its list.
    #[cfg(feature = "trace")]
    fn note_refill(&self, bi: usize, page: NonNull<Page>) {
        // SAFETY: `page` is live (a member of bucket `bi`'s list, the caller's contract).
        if unsafe { Page::is_full(page.as_ptr()) } {
            // PROVENANCE: addresses read for their value only, to name memory in the record.
            self.tap.emit(Event::PageRefill {
                bucket: bi,
                page: page.addr().get(),
            });
        }
    }

    /// Total bytes currently claimed from the OS by the bucket path (whole pages,
    /// not payload bytes). Ports the bucket half of `allocator::allocated`.
    #[must_use]
    pub(crate) fn allocated(&self) -> usize {
        self.allocated_bytes.get()
    }

    /// `false` iff this value mapped a page and has been moved since, so that its page
    /// lists' sentinels are stale and must not be walked (see [`Home`]).
    #[must_use]
    pub(crate) fn is_at_home(&self) -> bool {
        self.home.holds(self)
    }

    /// Maps one fresh `PAGE_SIZE` OS page and adds it to the set of bucket pages. Ports
    /// `allocator::bucket_system_alloc`.
    ///
    /// `None` if the OS refuses the page, or a larger table for the set; then no page was
    /// mapped and the set holds what it held.
    #[must_use]
    fn system_alloc(&self) -> Option<NonNull<u8>> {
        if !self.pages.reserve() {
            return None;
        }
        let ptr = os::map(os::PAGE_SIZE)?;
        // PROVENANCE: address read for its value only, to name the page.
        self.pages.insert(ptr.addr().get());
        self.home.latch(self);
        self.allocated_bytes
            .set(self.allocated_bytes.get() + os::PAGE_SIZE);
        // PROVENANCE: addresses read for their value only, to name memory in the record.
        chronicle!(
            self.tap,
            Event::Map {
                kind: MapKind::Bucket,
                base: ptr.addr().get(),
                bytes: os::PAGE_SIZE,
            }
        );
        Some(ptr)
    }

    /// Removes one `PAGE_SIZE` OS page from the set of bucket pages and returns it. Ports
    /// `allocator::bucket_system_free`.
    ///
    /// # Safety
    /// `ptr` must be a still-live result of [`Buckets::system_alloc`] on `self`.
    unsafe fn system_free(&self, ptr: NonNull<u8>) {
        // PROVENANCE: addresses read for their value only, to name memory in the record.
        chronicle!(
            self.tap,
            Event::Unmap {
                base: ptr.addr().get(),
                bytes: os::PAGE_SIZE,
            }
        );
        // PROVENANCE: address read for its value only, to name the page.
        self.pages.remove(ptr.addr().get());
        // SAFETY: forwarded from this function's own contract.
        unsafe { os::unmap(ptr, os::PAGE_SIZE) };
        self.allocated_bytes
            .set(self.allocated_bytes.get() - os::PAGE_SIZE);
    }

    /// Maps a fresh page and threads it for `elem_size`-sized slots, owned by bucket
    /// `bi`. Ports `allocator::bucket_grow`.
    #[must_use]
    fn grow(&self, bi: usize) -> Option<NonNull<Page>> {
        debug_assert!(bi < NUM_BUCKETS);
        let elem_size = bucket_spacing_function_inverse(bi);
        let mem = self.system_alloc()?;
        // INDEX: `bi < NUM_BUCKETS`, checked above.
        #[allow(clippy::indexing_slicing)]
        let marker = self.buckets[bi].marker();
        // SAFETY: `mem` is exactly PAGE_SIZE bytes, PAGE_SIZE-aligned (`os::map`'s
        // guarantee), and freshly mapped (exclusively ours, nothing else accesses it
        // concurrently — this crate is single-threaded in v0.1.0); `elem_size` is a
        // real bucket size class (`bi < NUM_BUCKETS`, checked above).
        let page = unsafe { init_page_at(mem.as_ptr(), elem_size, marker) };
        Some(page)
    }

    /// Allocates `size` bytes on the bucket path, computing the bucket index from
    /// `size` directly. Ports `allocator::bucket_alloc`.
    ///
    /// Test-only: HPHA calls `bucket_alloc` from `bucket_realloc` alone, and
    /// [`Buckets::realloc`] reaches the same bucket through [`Buckets::realloc_direct`],
    /// which [`Buckets::alloc_direct`] serves.
    #[cfg(test)]
    #[must_use]
    pub(crate) fn alloc(&self, size: usize) -> Option<NonNull<u8>> {
        debug_assert!(size <= MAX_SMALL_ALLOCATION);
        let bi = bucket_spacing_function(size);
        self.alloc_direct(bi)
    }

    /// Allocates from a pre-computed bucket index. Ports `allocator::bucket_alloc_direct`.
    #[must_use]
    pub(crate) fn alloc_direct(&self, bi: usize) -> Option<NonNull<u8>> {
        debug_assert!(bi < NUM_BUCKETS);
        // INDEX: `bi < NUM_BUCKETS`, checked above.
        #[allow(clippy::indexing_slicing)]
        let bucket = &self.buckets[bi];
        let page = if let Some(p) = bucket.get_free_page() {
            p
        } else {
            let p = self.grow(bi)?;
            bucket.add_free_page(p);
            // PROVENANCE: addresses read for their value only, to name memory in the record.
            chronicle!(
                self.tap,
                Event::PageSpawn {
                    bucket: bi,
                    page: p.addr().get(),
                }
            );
            p
        };
        // SAFETY: `page` is live and was just confirmed to have a free slot
        // (`get_free_page`'s own check) or was freshly grown (always has free
        // slots); it is a member of `bucket`'s page list either way.
        let slot = unsafe { bucket.alloc(page) };
        // `Bucket::alloc` moved the page to the back of its list iff this slot filled it.
        #[cfg(feature = "trace")]
        // SAFETY: `page` is live (above).
        if unsafe { Page::is_full(page.as_ptr()) } {
            // PROVENANCE: addresses read for their value only, to name memory in the record.
            self.tap.emit(Event::PageFull {
                bucket: bi,
                page: page.addr().get(),
            });
        }
        Some(slot)
    }

    /// Grows or shrinks a bucket-path allocation in place if the current slot's
    /// element size can already accommodate `size`; otherwise allocates a new,
    /// larger slot, copies, and frees the old one. Ports `allocator::bucket_realloc`.
    ///
    /// # Safety
    /// `ptr` must be a still-live bucket-path allocation this instance produced.
    #[must_use]
    pub(crate) unsafe fn realloc(&self, ptr: NonNull<u8>, size: usize) -> Option<NonNull<u8>> {
        debug_assert!(size <= MAX_SMALL_ALLOCATION);
        // SAFETY: forwarded from this function's own contract; bucket
        // `bucket_spacing_function(size)`'s element size is the smallest class that
        // holds `size`.
        unsafe { self.realloc_direct(ptr, size, bucket_spacing_function(size)) }
    }

    /// [`Buckets::realloc`] with the bucket to move to chosen by the caller: in place if
    /// the current slot's element size can already accommodate `size`, otherwise a new slot
    /// from bucket `bi`, a copy, and the old slot freed. `Orisnik::bucket_realloc_aligned`
    /// passes the bucket of `round_up(size, alignment)`, so that a move keeps the alignment
    /// (`docs/errata/README.md` E11: HPHA's `bucket_realloc` takes the bucket of `size`
    /// alone, which `realloc` keeps doing).
    ///
    /// # Safety
    /// `ptr` must be a still-live bucket-path allocation this instance produced, and `bi`,
    /// if below `NUM_BUCKETS`, must name a bucket whose element size is at least `size`
    /// (an index past the last bucket panics in [`Buckets::alloc_direct`]).
    #[must_use]
    pub(crate) unsafe fn realloc_direct(
        &self,
        ptr: NonNull<u8>,
        size: usize,
        bi: usize,
    ) -> Option<NonNull<u8>> {
        debug_assert!(bi < NUM_BUCKETS && size <= bucket_spacing_function_inverse(bi));
        // SAFETY: forwarded from this function's own contract.
        let page = unsafe { ptr_get_page(ptr.as_ptr()) };
        // SAFETY: `page` is live (recovered from a live pointer, this function's
        // contract).
        let elem_size = unsafe { Page::elem_size(page) };
        if size <= elem_size {
            return Some(ptr);
        }
        // Bucket `bi`'s slots hold at least `size` bytes (this function's contract).
        let new_ptr = self.alloc_direct(bi)?;
        // SAFETY: `ptr` is valid for `elem_size` bytes (its slot's own size, an
        // upper bound on the live payload within it); `new_ptr` was just allocated
        // with room for at least `size > elem_size` bytes — copying `elem_size`
        // bytes fits in both.
        unsafe {
            new_ptr
                .as_ptr()
                .copy_from_nonoverlapping(ptr.as_ptr(), elem_size);
        };
        // SAFETY: `ptr` is a live bucket-path allocation this instance produced
        // (this function's contract), not used again after this call.
        unsafe { self.free(ptr) };
        Some(new_ptr)
    }

    /// Frees a bucket-path allocation, recovering its bucket index from its page.
    /// Ports `allocator::bucket_free`.
    ///
    /// # Safety
    /// `ptr` must be a still-live bucket-path allocation this instance produced.
    pub(crate) unsafe fn free(&self, ptr: NonNull<u8>) {
        // SAFETY: forwarded from this function's own contract.
        let page = unsafe { ptr_get_page(ptr.as_ptr()) };
        // SAFETY: `page` is live.
        let bi = unsafe { Page::bucket_index(page) };
        debug_assert!(bi < NUM_BUCKETS);
        // SAFETY: `page` is live; a member of `self.buckets[bi]`'s page list (its own
        // recovered bucket index, this function's contract).
        let page = unsafe { NonNull::new_unchecked(page) };
        // INDEX: `bi < NUM_BUCKETS`, checked above.
        #[allow(clippy::indexing_slicing)]
        let bucket = &self.buckets[bi];
        #[cfg(feature = "trace")]
        self.note_refill(bi, page);
        // SAFETY: `page` is a member of this bucket's list; `ptr` is a live slot of
        // it this instance previously handed out (this function's contract).
        unsafe { bucket.free(page, ptr) };
    }

    /// Frees a bucket-path allocation given its original bucket index directly
    /// (skipping `free`'s read of the page's own) — used when the caller
    /// already knows the exact original size/alignment. Ports
    /// `allocator::bucket_free_direct`.
    ///
    /// # Safety
    /// `ptr` must be a still-live allocation this instance produced from bucket `bi`.
    pub(crate) unsafe fn free_direct(&self, ptr: NonNull<u8>, bi: usize) {
        debug_assert!(bi < NUM_BUCKETS);
        // SAFETY: forwarded from this function's own contract.
        let page = unsafe { ptr_get_page(ptr.as_ptr()) };
        // SAFETY: `page` is live; caller guarantees `bi` matches `ptr`'s actual
        // bucket (mirrors HPHA's own `assert(bi == p->bucket_index())`).
        debug_assert_eq!(unsafe { Page::bucket_index(page) }, bi);
        // SAFETY: `page` is live and non-null (a real position within a live mapping).
        let page = unsafe { NonNull::new_unchecked(page) };
        // INDEX: `bi < NUM_BUCKETS`, checked above.
        #[allow(clippy::indexing_slicing)]
        let bucket = &self.buckets[bi];
        #[cfg(feature = "trace")]
        self.note_refill(bi, page);
        // SAFETY: `page` is a member of this bucket's list (caller-guaranteed `bi`);
        // `ptr` is a live slot of it this instance previously handed out.
        unsafe { bucket.free(page, ptr) };
    }

    /// Whether `ptr`, a live allocation of this instance, is a bucket-path one — what the
    /// pointer-only `free`/`realloc`/`size` overloads dispatch on. Ports
    /// `allocator::ptr_in_bucket`.
    ///
    /// Deliberate deviation from HPHA (`docs/errata/README.md` E6): HPHA reads a bucket index
    /// and a marker at the end of the pointer's page, and trusts them if they match. For a
    /// large block, the program's own data can be there: it can match, and reading it is
    /// undefined behaviour if it was never initialised (E12). This port looks the page up in
    /// the set of its bucket pages ([`PageSet`]): the answer is exact, and no byte of the page
    /// is read. Debug builds compare it with every bucket's page list; HPHA's `#ifndef NDEBUG`
    /// scan looks at the list of the one bucket those bytes name.
    #[must_use]
    pub(crate) fn ptr_in_bucket(&self, ptr: NonNull<u8>) -> bool {
        // PROVENANCE: address read for its value only, to name the page.
        let result = self.pages.contains(ptr.addr().get());
        debug_assert_eq!(
            result,
            self.lists_hold_page_of(ptr),
            "the set of bucket pages disagrees with the page lists and their markers"
        );
        result
    }

    /// Writes at `at` what makes HPHA's `ptr_in_bucket` take a page for a bucket's: the index
    /// and the marker of bucket `bi`, as they would be in a [`Page`] at address `standing_at`.
    /// A program can hold these bytes in a large block (`docs/errata/README.md` E6).
    ///
    /// # Safety
    /// `at` must be 8-aligned and valid for writes of `size_of::<Page>()` bytes.
    #[cfg(test)]
    pub(crate) unsafe fn forge_page(&self, at: NonNull<u8>, standing_at: usize, bi: usize) {
        let marker = self.buckets.get(bi).expect("a bucket index").marker();
        // CAST: usize -> u32, truncating the address as `init_page_at` does.
        #[allow(clippy::as_conversions, clippy::cast_possible_truncation)]
        let address = standing_at as u32;
        let forged = Page {
            link: ListLink::UNLINKED,
            free_list: core::ptr::null_mut(),
            bucket_index: u16::try_from(bi).expect("below NUM_BUCKETS"),
            use_count: 0,
            marker: marker ^ address,
        };
        // SAFETY: forwarded from this function's own contract.
        unsafe { at.cast::<Page>().write(forged) };
    }

    /// HPHA's own test of a page: index in range, and that bucket's marker. What
    /// [`Buckets::ptr_in_bucket`] answered from up to v0.3.2.
    ///
    /// # Safety
    /// `ptr` must lie in a live mapping whose last `Page`-sized bytes of `ptr`'s page are
    /// initialised.
    #[cfg(test)]
    pub(crate) unsafe fn hpha_ptr_in_bucket(&self, ptr: NonNull<u8>) -> bool {
        // SAFETY: the page of `ptr` is mapped up to its end (this function's contract).
        let page = unsafe { ptr_get_page(ptr.as_ptr()) };
        // SAFETY: `page` is readable (this function's contract).
        let bi = unsafe { Page::bucket_index(page) };
        self.buckets
            .get(bi)
            // SAFETY: as above.
            .is_some_and(|bucket| unsafe { Page::check_marker(page, bucket.marker()) })
    }

    /// The set of bucket pages, for tests.
    #[cfg(test)]
    pub(crate) fn page_set(&self) -> &PageSet {
        &self.pages
    }

    /// Whether one of the page lists holds the page of `ptr`, with that bucket's marker: the
    /// exhaustive check behind [`Buckets::ptr_in_bucket`]'s `debug_assert_eq!`, never on a
    /// release path. Reads only pages that a list holds.
    fn lists_hold_page_of(&self, ptr: NonNull<u8>) -> bool {
        // ALIGN: rounding down gives the start of the 64 KiB page, and a `Page` sits at a fixed
        // place at its end. The result may be no `Page` at all: it is compared, not read,
        // until a list is found to hold it. Hence `wrapping_byte_add`.
        #[allow(clippy::cast_ptr_alignment)]
        let page = crate::align::align_down(ptr.as_ptr(), os::PAGE_SIZE)
            .wrapping_byte_add(os::PAGE_SIZE - size_of::<Page>())
            .cast::<Page>();
        self.buckets.iter().any(|bucket| {
            bucket.pages.contains(page.cast::<ListLink>())
                // SAFETY: the list holds `page`, so it is a live `Page`.
                && unsafe { Page::check_marker(page, bucket.marker()) }
        })
    }

    /// Returns every page with zero live allocations back to the OS. Ports
    /// `allocator::bucket_purge`.
    ///
    /// The walk visits the *whole* page list, stopping only at the first **full**
    /// page — it does not stop at a merely partially-used one. That distinction is
    /// HPHA's, and it is load-bearing: `Bucket`'s auto-sort only re-orders a page on
    /// its full↔not-full transition (`Bucket::alloc` pushes to the back on becoming
    /// full, `Bucket::free` to the front on ceasing to be full), so the ordering
    /// *among* not-full pages is arbitrary and an empty page can sit behind a
    /// partially-used one. v0.1.0 broke out of the loop on the first non-empty page
    /// and so left those unreclaimed; see `docs/audits/2026-08-29-pre-v0.2.0-audit.md`.
    ///
    /// When no page is left, the table of the set of bucket pages goes back too, so that an
    /// allocator with nothing allocated keeps nothing mapped after a purge.
    pub(crate) fn purge(&self) {
        for bucket in &self.buckets {
            let sentinel = bucket.pages.sentinel();
            // EXPLICIT: raw link-chase rather than a `front()` loop — the walk must
            // advance *past* pages it does not free (unlike v0.1.0's head-only
            // version), and it must latch each node's successor before unlinking it.
            // `cur` is the state; an iterator cannot express a traversal whose
            // current node is spliced out mid-walk.
            // SAFETY: `sentinel` is live and self-linked (`IntrusiveList::sentinel`'s
            // own guarantee); its `next` is therefore live.
            let mut cur = unsafe { crate::list::ListLink::next(sentinel) };
            while cur != sentinel {
                // SAFETY: `cur != sentinel`, so it is a real node's link, and every
                // node in this list is a `Page` whose `link` sits at offset 0.
                let page = unsafe { NonNull::new_unchecked(cur.cast::<Page>()) };
                // SAFETY: `page` is live (a linked member of this bucket's list).
                if unsafe { Page::is_full(page.as_ptr()) } {
                    // HPHA's own early-out: a full page means every page after it is
                    // at least as full, since `Bucket::alloc` moves pages to the back
                    // exactly when they fill up.
                    break;
                }
                // Latched before the unlink below, which rewrites `cur`'s own links.
                // SAFETY: `cur` is live and linked (established above).
                let next = unsafe { crate::list::ListLink::next(cur) };
                // SAFETY: `page` is live.
                if unsafe { Page::is_empty(page.as_ptr()) } {
                    crate::list::unlink_node(page);
                    // PROVENANCE: addresses read for their value only, to name memory in the record.
                    chronicle!(
                        self.tap,
                        Event::PageRelease {
                            // SAFETY: `page` is live (just unlinked, not yet unmapped).
                            bucket: unsafe { Page::bucket_index(page.as_ptr()) },
                            page: page.addr().get(),
                        }
                    );
                    // ALIGN: `page` is a live `Page`, always
                    // `PAGE_SIZE - size_of::<Page>()` bytes into its owning
                    // PAGE_SIZE-aligned mapping (the type's own invariant); rounding
                    // its address down recovers that mapping's base.
                    let mem = crate::align::align_down(page.as_ptr().cast::<u8>(), os::PAGE_SIZE);
                    // SAFETY: `mem` is the live mapping `page` belongs to (established
                    // above), non-null (a real page address).
                    let mem = unsafe { NonNull::new_unchecked(mem) };
                    // SAFETY: `mem` is live, not referenced again after this call (the
                    // page was just unlinked from every structure this module tracks
                    // it through, and `next` was latched before the unlink).
                    unsafe { self.system_free(mem) };
                }
                cur = next;
            }
        }
        if self.pages.is_empty() {
            self.pages.release();
        }
    }

    /// Drop-time counterpart of [`Buckets::purge`]: returns every page with zero live
    /// allocations to the OS **without unlinking anything or updating any counter** — the
    /// same reasoning as [`crate::tree::Tree::release_idle_on_drop`] (`Drop::drop`'s
    /// `&mut self` is protected, so nothing inside `self` may be written through a pointer
    /// derived earlier). Pages still holding a live block are left mapped. Unlike `purge`
    /// it visits every page rather than stopping at the first full one: with no unlinking
    /// there is no ordering assumption worth relying on.
    ///
    /// The table of the set of bucket pages always goes back: nothing asks it anything after
    /// the drop. It goes first, because that writes the set's fields, which lie inside `self`:
    /// a teardown writes there before it follows any stored pointer, or not at all (`list.rs`'s
    /// "`Drop` and `&mut self`" section).
    pub(crate) fn release_idle_on_drop(&self) {
        self.pages.release();
        for bucket in &self.buckets {
            let sentinel = bucket.pages.sentinel();
            // EXPLICIT: raw link-chase; the successor is latched before the current page
            // is unmapped, and `cur` is the state.
            // SAFETY: `sentinel` is live and self-linked (`IntrusiveList::sentinel`'s own
            // guarantee); its `next` is therefore live.
            let mut cur = unsafe { crate::list::ListLink::next(sentinel) };
            while cur != sentinel {
                // SAFETY: `cur != sentinel`, so it is a real node's link, and every node
                // in this list is a `Page` whose `link` sits at offset 0.
                let page = unsafe { NonNull::new_unchecked(cur.cast::<Page>()) };
                // SAFETY: `cur` is live and linked (established above).
                let next = unsafe { crate::list::ListLink::next(cur) };
                // SAFETY: `page` is live (a linked member of this bucket's list).
                if unsafe { Page::is_empty(page.as_ptr()) } {
                    // ALIGN: `page` is always `PAGE_SIZE - size_of::<Page>()` bytes into its
                    // owning PAGE_SIZE-aligned mapping (the type's own invariant); rounding
                    // down recovers that mapping's base.
                    let mem = crate::align::align_down(page.as_ptr().cast::<u8>(), os::PAGE_SIZE);
                    // SAFETY: `mem` is the live mapping `page` belongs to, non-null.
                    let mem = unsafe { NonNull::new_unchecked(mem) };
                    // SAFETY: `mem` is exactly the `PAGE_SIZE` mapping `system_alloc`
                    // obtained; nothing references it afterwards (`next` was latched above
                    // and this whole structure is being dropped).
                    unsafe { os::unmap(mem, os::PAGE_SIZE) };
                }
                cur = next;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A `PAGE_SIZE`-sized, `PAGE_SIZE`-aligned heap buffer standing in for a real OS
    /// page — lets `init_page_at` (the actual bucket logic) run under Miri, which
    /// cannot interpret the real `os::map`/`VirtualAlloc`/`mmap` (see the module doc).
    /// Uses `std::alloc` directly with an explicit `PAGE_SIZE`-aligned `Layout` —
    /// unlike a `Vec<T>`, this lets the test request the exact alignment it needs
    /// rather than relying on a scalar type's (much smaller) natural alignment.
    struct FakePage {
        // The buffer itself; freed in `Drop` below.
        ptr: NonNull<u8>,
    }

    impl FakePage {
        fn new() -> Self {
            let layout = std::alloc::Layout::from_size_align(os::PAGE_SIZE, os::PAGE_SIZE)
                .expect("PAGE_SIZE is a power of two and fits in isize");
            // SAFETY: `layout` has a non-zero size (PAGE_SIZE).
            let raw = unsafe { std::alloc::alloc_zeroed(layout) };
            let ptr = NonNull::new(raw).expect("std::alloc::alloc_zeroed failed");
            Self { ptr }
        }

        fn ptr(&mut self) -> *mut u8 {
            self.ptr.as_ptr()
        }
    }

    impl Drop for FakePage {
        fn drop(&mut self) {
            let layout = std::alloc::Layout::from_size_align(os::PAGE_SIZE, os::PAGE_SIZE)
                .expect("PAGE_SIZE is a power of two and fits in isize");
            // SAFETY: `self.ptr` was allocated by `std::alloc::alloc_zeroed` with
            // this exact `layout` in `FakePage::new`, and is freed at most once
            // (`Drop` runs exactly once per value).
            unsafe { std::alloc::dealloc(self.ptr.as_ptr(), layout) };
        }
    }

    #[test]
    fn bucket_spacing_round_trips_every_class() {
        for bi in 0..NUM_BUCKETS {
            let size = bucket_spacing_function_inverse(bi);
            assert_eq!(bucket_spacing_function_aligned(size), bi);
            assert_eq!(bucket_spacing_function(size), bi);
            // One byte over a class boundary rounds up into the next class (except
            // at the top, where it would exceed MAX_SMALL_ALLOCATION).
            if bi + 1 < NUM_BUCKETS {
                assert_eq!(bucket_spacing_function(size + 1), bi + 1);
            }
        }
        assert_eq!(bucket_spacing_function_inverse(0), MIN_ALLOCATION);
        assert_eq!(
            bucket_spacing_function_inverse(NUM_BUCKETS - 1),
            MAX_SMALL_ALLOCATION
        );
    }

    #[test]
    fn clamp_and_is_small_allocation() {
        // Raised to `MIN_ALLOCATION` without the guard; with it (16 bytes, already a whole
        // class), left as the caller asked, as HPHA's guard-aware clamp does.
        let guard = crate::guard::MEMORY_GUARD_SIZE;
        for size in [1, MIN_ALLOCATION - 1] {
            let want = if guard == 0 { MIN_ALLOCATION } else { size };
            assert_eq!(clamp_small_allocation(size), want, "size {size}");
            assert!(clamp_small_allocation(size) + guard >= MIN_ALLOCATION);
        }
        assert_eq!(clamp_small_allocation(MIN_ALLOCATION), MIN_ALLOCATION);
        assert_eq!(
            clamp_small_allocation(MIN_ALLOCATION + 1),
            MIN_ALLOCATION + 1
        );
        // `realloc` clamps before testing smallness: a huge size stays as it is.
        assert_eq!(clamp_small_allocation(usize::MAX), usize::MAX);
        assert_eq!(clamp_small_allocation(usize::MAX - 9), usize::MAX - 9);
        // The threshold itself shifts down by `MEMORY_GUARD_SIZE` under the
        // `debug-allocator` feature (0 otherwise, restoring the v0.1.x boundary
        // exactly) — see `is_small_allocation`'s own doc.
        let boundary = MAX_SMALL_ALLOCATION - crate::guard::MEMORY_GUARD_SIZE;
        assert!(is_small_allocation(boundary));
        assert!(!is_small_allocation(boundary + 1));
    }

    #[test]
    fn init_page_at_threads_free_list_and_computes_slot_count() {
        let mut fp = FakePage::new();
        let elem_size = 32;
        // SAFETY: `fp`'s buffer is PAGE_SIZE bytes, PAGE_SIZE-aligned, and
        // exclusively owned by this test; `elem_size` is a real bucket size class.
        let page = unsafe { init_page_at(fp.ptr(), elem_size, 0xDEAD_BEEF) };
        // SAFETY: `page` is live (just initialized above).
        assert_eq!(unsafe { Page::elem_size(page.as_ptr()) }, elem_size);
        // SAFETY: `page` is live.
        assert!(unsafe { Page::is_empty(page.as_ptr()) });
        // SAFETY: `page` is live.
        assert!(!unsafe { Page::is_full(page.as_ptr()) });

        // Walk the free list to the end, counting slots, and confirm the marker
        // round-trips against the seed used above.
        // SAFETY: `page` is live.
        let mut cur = unsafe { Page::raw_free_list(page.as_ptr()) };
        let mut count = 0;
        while !cur.is_null() {
            count += 1;
            // SAFETY: `cur` is live (the free list is fully threaded by
            // `init_page_at`, every non-null link points at a live slot).
            cur = unsafe { FreeLink::next(cur) };
        }
        let expected = (os::PAGE_SIZE - size_of::<Page>()) / elem_size;
        assert_eq!(count, expected);
        // SAFETY: `page` is live.
        assert!(unsafe { Page::check_marker(page.as_ptr(), 0xDEAD_BEEF) });
        // SAFETY: `page` is live.
        assert!(!unsafe { Page::check_marker(page.as_ptr(), 0xCAFE_BABE) });
    }

    #[test]
    fn bucket_alloc_free_cycle_updates_free_list_and_use_count() {
        let mut fp = FakePage::new();
        let elem_size = 16;
        // SAFETY: `fp`'s buffer is PAGE_SIZE bytes, PAGE_SIZE-aligned, exclusively
        // owned by this test.
        let page = unsafe { init_page_at(fp.ptr(), elem_size, 0) };
        let bucket = Bucket::new();
        bucket.add_free_page(page);

        // SAFETY: `page` is live, a member of `bucket`'s list, and not full.
        let a = unsafe { bucket.alloc(page) };
        // SAFETY: `page` is live.
        assert_eq!(unsafe { Page::raw_use_count(page.as_ptr()) }, 1);
        // SAFETY: `page` is live, a member of `bucket`'s list, not full (only 1 of
        // many slots taken).
        let b = unsafe { bucket.alloc(page) };
        assert_ne!(a, b);
        // SAFETY: `page` is live.
        assert_eq!(unsafe { Page::raw_use_count(page.as_ptr()) }, 2);

        // SAFETY: `page` is live, a member of `bucket`'s list; `a` is a live slot
        // this bucket handed out from `page` above, not currently free.
        unsafe { bucket.free(page, a) };
        // SAFETY: `page` is live.
        assert_eq!(unsafe { Page::raw_use_count(page.as_ptr()) }, 1);

        // SAFETY: same contract as `a`'s free above.
        unsafe { bucket.free(page, b) };
        // SAFETY: `page` is live.
        assert!(unsafe { Page::is_empty(page.as_ptr()) });
    }

    #[test]
    fn bucket_alloc_sorts_full_page_behind_partial_page() {
        let mut fp_small = FakePage::new(); // small elem_size -> many slots
        let mut fp = FakePage::new();
        let elem_size = MAX_SMALL_ALLOCATION; // largest class -> fewest slots
        let big_elem_size = MIN_ALLOCATION;
        // SAFETY: each buffer is PAGE_SIZE bytes, PAGE_SIZE-aligned, exclusively
        // owned by this test.
        let full_page = unsafe { init_page_at(fp.ptr(), elem_size, 0) };
        // SAFETY: same as above.
        let roomy_page = unsafe { init_page_at(fp_small.ptr(), big_elem_size, 0) };
        let bucket = Bucket::new();
        bucket.add_free_page(full_page);
        bucket.add_free_page(roomy_page);
        assert_eq!(bucket.get_free_page(), Some(roomy_page));

        // Exhaust every slot in `full_page` (few slots, since elem_size is large).
        let slots = (os::PAGE_SIZE - size_of::<Page>()) / elem_size;
        for _ in 0..slots {
            // SAFETY: `full_page` is live, a member of `bucket`'s list; not full
            // until this loop's last iteration.
            let _ = unsafe { bucket.alloc(full_page) };
        }
        // `full_page` auto-sorted to the back; `roomy_page` is still servable.
        assert_eq!(bucket.get_free_page(), Some(roomy_page));
    }

    // The `Buckets`-level tests below (as opposed to the `Bucket`/`init_page_at`
    // tests above, which use `FakePage`) call `Buckets::new()` and allocate through
    // `os::map` — served under Miri by `os::test_vm`'s heap-backed stand-in, and by
    // the real `VirtualAlloc`/`mmap` in a native `cargo test`. See `os::test_vm`'s
    // own doc for why that split exists: Miri does not shim `VirtualAlloc`, and its
    // `mmap` shim does not support the trim-to-alignment technique `os::map`'s Unix
    // path uses, so before v0.1.1 these tests could not run under Miri at all.
    #[test]
    fn buckets_alloc_direct_grows_and_serves_from_same_page() {
        let buckets = Buckets::new();
        let bi = bucket_spacing_function(24); // -> the 24-byte class
        let a = buckets.alloc_direct(bi).expect("OS map failed");
        let b = buckets.alloc_direct(bi).expect("OS map failed");
        assert_ne!(a, b);
        // SAFETY: `a` is a live allocation `buckets` just produced from bucket `bi`.
        unsafe { buckets.free_direct(a, bi) };
        // SAFETY: `b` is a live allocation `buckets` just produced from bucket `bi`.
        unsafe { buckets.free_direct(b, bi) };
        buckets.purge();
        assert_eq!(buckets.allocated(), 0);
    }

    #[test]
    fn a_refused_page_or_table_fails_the_allocation_and_claims_nothing() {
        let before = os::test_vm::live_mappings();
        let buckets = Buckets::new();
        for (budget, left) in [(0, 0), (1, 1)] {
            // With a budget of 1, the first table maps and the page is refused.
            let _oom = os::test_vm::fail_map_after(budget);
            assert!(buckets.alloc_direct(0).is_none());
            assert_eq!(buckets.allocated(), 0);
            assert_eq!(os::test_vm::live_mappings(), before + left);
        }
        // Fill the table to its limit with made-up pages: the next one needs a larger table.
        // They are the last of the address space, which no program is given.
        for back in 1..=os::PAGE_SIZE / size_of::<usize>() / 2 {
            assert!(buckets.pages.reserve());
            buckets
                .pages
                .insert(0_usize.wrapping_sub(back * os::PAGE_SIZE));
        }
        for budget in [0, 1] {
            let _oom = os::test_vm::fail_map_after(budget);
            assert!(buckets.alloc_direct(0).is_none());
            assert_eq!(buckets.allocated(), 0);
            assert_eq!(os::test_vm::live_mappings(), before + 1);
        }
        let ptr = buckets.alloc_direct(0).expect("the OS answers again");
        assert!(buckets.ptr_in_bucket(ptr));
        // SAFETY: `ptr` is a live allocation `buckets` just produced from bucket 0.
        unsafe { buckets.free_direct(ptr, 0) };
        buckets.purge();
        assert_eq!(buckets.allocated(), 0);
        // The made-up pages are still in the set, so the purge kept its table.
        buckets.pages.release();
        assert_eq!(os::test_vm::live_mappings(), before);
    }

    #[test]
    fn a_purge_that_leaves_no_page_returns_the_table_too() {
        let before = os::test_vm::live_mappings();
        let buckets = Buckets::new();
        for _ in 0..2 {
            let kept = buckets.alloc_direct(3).expect("OS map failed");
            let freed = buckets.alloc_direct(4).expect("OS map failed");
            assert_eq!(os::test_vm::live_mappings(), before + 3);
            // SAFETY: `freed` is a live allocation `buckets` just produced from bucket 4.
            unsafe { buckets.free_direct(freed, 4) };
            buckets.purge();
            // One page left, so the table stays, and still knows it.
            assert_eq!(os::test_vm::live_mappings(), before + 2);
            assert!(buckets.ptr_in_bucket(kept));
            // SAFETY: `kept` is a live allocation `buckets` just produced from bucket 3.
            unsafe { buckets.free_direct(kept, 3) };
            buckets.purge();
            assert_eq!(os::test_vm::live_mappings(), before);
        }
    }

    #[test]
    fn buckets_free_recovers_bucket_index_from_page() {
        let buckets = Buckets::new();
        let ptr = buckets.alloc(40).expect("OS map failed");
        assert!(buckets.ptr_in_bucket(ptr));
        // SAFETY: `ptr` is a live bucket-path allocation `buckets` produced.
        unsafe { buckets.free(ptr) };
        buckets.purge();
        assert_eq!(buckets.allocated(), 0);
    }

    #[test]
    fn buckets_realloc_grows_in_place_within_same_class() {
        let buckets = Buckets::new();
        let ptr = buckets.alloc(8).expect("OS map failed");
        // SAFETY: `ptr` is a live bucket-path allocation `buckets` produced.
        let grown = unsafe { buckets.realloc(ptr, 8) }.expect("same-size realloc never fails");
        assert_eq!(
            ptr, grown,
            "growing within the same elem_size stays in place"
        );
        // SAFETY: `grown` is a live bucket-path allocation.
        unsafe { buckets.free(grown) };
        buckets.purge();
    }

    #[test]
    fn buckets_realloc_moves_to_larger_class_and_copies() {
        let buckets = Buckets::new();
        let ptr = buckets.alloc(8).expect("OS map failed");
        // SAFETY: `ptr` is live and valid for at least 8 bytes (its own elem_size).
        unsafe { ptr.as_ptr().write_bytes(0xAB, 8) };
        // SAFETY: `ptr` is a live bucket-path allocation `buckets` produced.
        let grown = unsafe { buckets.realloc(ptr, 200) }.expect("OS map failed");
        assert_ne!(ptr, grown, "200 bytes needs a different size class");
        // SAFETY: `grown` is valid for at least 8 bytes (copied from `ptr` above).
        let copied = unsafe { core::slice::from_raw_parts(grown.as_ptr(), 8) };
        assert!(
            copied.iter().all(|&b| b == 0xAB),
            "realloc must preserve payload bytes"
        );
        // SAFETY: `grown` is a live bucket-path allocation.
        unsafe { buckets.free(grown) };
        buckets.purge();
    }

    #[test]
    fn buckets_purge_returns_fully_empty_pages_only() {
        let buckets = Buckets::new();
        let bi = bucket_spacing_function(16);
        let a = buckets.alloc_direct(bi).expect("OS map failed");
        let b = buckets.alloc_direct(bi).expect("OS map failed");
        let before = buckets.allocated();
        assert!(before > 0);
        // SAFETY: `a` is a live allocation from bucket `bi`.
        unsafe { buckets.free_direct(a, bi) };
        buckets.purge();
        // `b` is still live in the same page, so purge must not have reclaimed it.
        assert_eq!(
            buckets.allocated(),
            before,
            "page with a live slot must survive purge"
        );
        // SAFETY: `b` is a live allocation from bucket `bi`.
        unsafe { buckets.free_direct(b, bi) };
        buckets.purge();
        assert_eq!(buckets.allocated(), 0, "fully-empty page must be reclaimed");
    }

    /// F1 regression (docs/audits/2026-08-29-pre-v0.2.0-audit.md): `purge` must walk
    /// the *whole* page list, stopping only at a full page — an empty page sitting
    /// behind a partially-used one is still reclaimable, and HPHA reclaims it.
    ///
    /// Builds exactly that list state: fill page A (which auto-sorts it to the back
    /// and spawns page B at the front), take one slot from B, then free one slot of
    /// A — A was full, so it returns to the front, giving `[A partial, B partial]`.
    /// Freeing B's only slot leaves `[A partial, B empty]` with no re-sort, since B
    /// was never full. v0.1.0 broke out of the loop on A and leaked B's whole page.
    #[test]
    fn buckets_purge_reclaims_an_empty_page_behind_a_partial_one() {
        let buckets = Buckets::new();
        let elem_size = MAX_SMALL_ALLOCATION; // largest class => fewest slots to fill
        let bi = bucket_spacing_function(elem_size);
        let slots = (os::PAGE_SIZE - size_of::<Page>()) / elem_size;

        // Page A, filled completely: on its last slot it auto-sorts to the back.
        let mut page_a: Vec<_> = Vec::with_capacity(slots);
        for _ in 0..slots {
            page_a.push(buckets.alloc_direct(bi).expect("OS map failed"));
        }
        // One more request finds A full, so it grows page B at the front.
        let b_slot = buckets.alloc_direct(bi).expect("OS map failed");
        assert_eq!(
            buckets.allocated(),
            2 * os::PAGE_SIZE,
            "expected exactly two pages"
        );

        // A was full, so freeing one slot re-sorts it to the front, ahead of B.
        let a_slot = page_a.pop().expect("page A has slots");
        // SAFETY: `a_slot` is a live allocation from bucket `bi`.
        unsafe { buckets.free_direct(a_slot, bi) };
        // B was never full, so this triggers no re-sort: B stays behind A.
        // SAFETY: `b_slot` is a live allocation from bucket `bi`.
        unsafe { buckets.free_direct(b_slot, bi) };

        buckets.purge();
        assert_eq!(
            buckets.allocated(),
            os::PAGE_SIZE,
            "the empty page behind a partially-used one must still be reclaimed"
        );

        for slot in page_a {
            // SAFETY: each is a still-live allocation from bucket `bi`.
            unsafe { buckets.free_direct(slot, bi) };
        }
        buckets.purge();
        assert_eq!(buckets.allocated(), 0);
    }
}
