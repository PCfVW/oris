// SPDX-License-Identifier: MIT OR Apache-2.0
//! The small-allocation path: fixed-size-class buckets over OS pages.
//!
//! Ports `Cpp/hpha.h`/`hpha.cpp`'s `allocator::bucket`, `allocator::page`, the
//! `bucket_*` methods, and the `bucket_spacing_function*`/`is_small_allocation`/
//! `clamp_small_allocation` size-class math, mirroring `orisnik`'s `bucket.rs`.
//! Self-contained: no dependency on `rbtree.zig`/`block.zig` (mirrors HPHA, where
//! the bucket and tree allocators share only the top-level `allocator` class, not
//! each other's internals).
//!
//! # Layout
//! Each 64 KiB OS page holds a singly-linked free list of `elem_size`-sized slots,
//! with a `Page` bookkeeping struct at the very tail (`PAGE_SIZE - @sizeOf(Page)`
//! into the mapping) — `ptrGetPage` recovers it from any payload pointer with one
//! alignment step. A `Bucket` owns the (possibly-empty, possibly-full) list of pages
//! serving one size class; `Buckets` owns all 32 size classes plus the running
//! allocated-byte counter (`allocator::mTotalAllocatedSizeBuckets`), and the set of all
//! bucket pages (`pages.zig`), by which a pointer is known to be a slot of one.
//!
//! # `&self` vs `*Self`
//! `orisnik`'s `Buckets`/`Bucket` methods all take `&self` and wrap the running
//! byte counter in a `Cell<usize>`, purely to satisfy Rust's aliasing rules at the
//! `GlobalAlloc`/`Allocator` trait boundary (shared access to a `static`). Zig has
//! no such rule — every method here just takes `*Self`/`*Bucket` directly and
//! `allocated_bytes` is a plain `usize` field, the same simplification `list.zig`/
//! `rbtree.zig` already made for their own sentinels.
//!
//! # Field/accessor naming
//! `Page.bucket_index` (the raw stored `u16`) and `Page.bucketIndex()` (the widened
//! `usize` accessor) don't collide — Rust's same-named field-plus-method pair
//! (`bucket_index`/`bucket_index()`, disambiguated there by field-access vs.
//! associated-function syntax) instead falls out of this project's own casing
//! convention (`snake_case` fields, `camelCase` functions), which happens to
//! already produce two distinct Zig identifiers here. See `block.zig`'s module doc
//! for the general shape of this issue, where the field and its accessor genuinely
//! needed the same name and one had to change.

const builtin = @import("builtin");
const std = @import("std");
const align_helpers = @import("align.zig");
const guard = @import("guard.zig");
const list = @import("list.zig");
const PageSet = @import("pages.zig").PageSet;
const os = @import("os.zig");
const spomen = @import("spomen.zig");
const letopis_event = @import("letopis_event.zig");

const Config = spomen.Config;

/// `log2` of the smallest bucket size class. Ports `MIN_ALLOCATION_LOG2`.
pub const MIN_ALLOCATION_LOG2: usize = 3;
/// The smallest bucket size class, in bytes. Ports `MIN_ALLOCATION`.
pub const MIN_ALLOCATION: usize = 1 << MIN_ALLOCATION_LOG2; // 8
/// `log2` of the largest small allocation. Ports `MAX_SMALL_ALLOCATION_LOG2`.
pub const MAX_SMALL_ALLOCATION_LOG2: usize = 8;
/// The largest allocation still served by the bucket path; anything larger goes to
/// the tree allocator. Ports `MAX_SMALL_ALLOCATION`.
pub const MAX_SMALL_ALLOCATION: usize = 1 << MAX_SMALL_ALLOCATION_LOG2; // 256
/// The number of bucket size classes, at `MIN_ALLOCATION`-byte spacing from
/// `MIN_ALLOCATION` to `MAX_SMALL_ALLOCATION`. Ports `NUM_BUCKETS`.
pub const NUM_BUCKETS: usize = MAX_SMALL_ALLOCATION / MIN_ALLOCATION; // 32

/// Whether `size` belongs on the bucket path (`false` routes to the tree
/// allocator). Ports `allocator::is_small_allocation` exactly, including its
/// `size + MEMORY_GUARD_SIZE <= MAX_SMALL_ALLOCATION` shape (`Cpp/hpha.h`'s own
/// `is_small_allocation`) — with `config.debug` false, `guard.memoryGuardSize`
/// is 0 and this is exactly the pre-v0.2.0 threshold. `+|` (saturating add)
/// rather than a bare `+`: `size` is caller-controlled and this threshold (256)
/// is tiny next to `maxInt(usize)`, so a wrap here would falsely report a
/// pathologically huge request as "small" — the same "no request that was ever
/// satisfiable changes behaviour" reasoning `tree.MAX_ALLOCATION`'s own doc
/// gives, applied to the opposite direction (a wrap making something falsely
/// fit, not falsely overflow). Mirrors `orisnik`'s `bucket::is_small_allocation`
/// exactly, including its `saturating_add`.
pub fn isSmallAllocation(comptime config: Config, size: usize) bool {
    return size +| guard.memoryGuardSize(config) <= MAX_SMALL_ALLOCATION;
}

/// Raises a request so that it, plus the memory guard, fills at least the smallest
/// bucket size class. Ports `allocator::clamp_small_allocation` exactly:
/// `(s + MEMORY_GUARD_SIZE < MIN_ALLOCATION) ? MIN_ALLOCATION - MEMORY_GUARD_SIZE : s`.
///
/// With `config.debug` false (a guard of 0) this is `max(size, MIN_ALLOCATION)`. With
/// it (a guard of 16, already more than `MIN_ALLOCATION`) it never raises anything: the
/// guard alone fills the smallest class, so the debug record keeps the caller's size
/// and the guard bytes start right after it, as in HPHA (`docs/errata/README.md` E10's
/// correction note).
///
/// Two departures in form, none in value on any size HPHA's own `+` does not wrap:
/// `+|` (saturating), as in `isSmallAllocation`, because `realloc` clamps *before* it
/// tests smallness, so `size` can be huge, where HPHA's wrapping `+` would turn the last
/// `MEMORY_GUARD_SIZE` values below `maxInt(usize)` into tiny ones; and `-%` (wrapping),
/// HPHA's `size_t` subtraction, which would wrap only for a guard of `MIN_ALLOCATION` or
/// more, when this branch cannot be taken. Mirrors `orisnik`'s
/// `bucket::clamp_small_allocation`.
pub fn clampSmallAllocation(comptime config: Config, size: usize) usize {
    const memory_guard_size = comptime guard.memoryGuardSize(config);
    return if (size +| memory_guard_size < MIN_ALLOCATION)
        MIN_ALLOCATION -% memory_guard_size
    else
        size;
}

/// The bucket index serving `size` (rounding up to the next size class). Ports
/// `allocator::bucket_spacing_function`.
///
/// Asserts (debug only) that `size` is nonzero and within `MAX_SMALL_ALLOCATION` —
/// callers are expected to have already applied `clampSmallAllocation`/
/// `isSmallAllocation`.
pub fn bucketSpacingFunction(size: usize) usize {
    std.debug.assert(size > 0 and size <= MAX_SMALL_ALLOCATION);
    return ((size + (MIN_ALLOCATION - 1)) >> MIN_ALLOCATION_LOG2) - 1;
}

/// The bucket index serving `size`, when `size` is already known to be an exact
/// multiple of `MIN_ALLOCATION` (cheaper than `bucketSpacingFunction` — no
/// rounding needed). Ports `allocator::bucket_spacing_function_aligned`.
pub fn bucketSpacingFunctionAligned(size: usize) usize {
    std.debug.assert(size > 0 and size % MIN_ALLOCATION == 0 and size <= MAX_SMALL_ALLOCATION);
    return (size >> MIN_ALLOCATION_LOG2) - 1;
}

/// The element size served by bucket `index`. Ports
/// `allocator::bucket_spacing_function_inverse`.
pub fn bucketSpacingFunctionInverse(index: usize) usize {
    std.debug.assert(index < NUM_BUCKETS);
    return (index + 1) << MIN_ALLOCATION_LOG2;
}

/// One free slot in a page's intra-page free list — a plain singly-linked list
/// (distinct from `list.zig`'s doubly-linked `ListLink`, and from `Page`'s own
/// `ListLink` membership in its `Bucket`'s page list). Ports `free_link`.
pub const FreeLink = extern struct {
    /// The next free slot, or `null` at the end of the list. Byte offset 0.
    next: ?*FreeLink,
};

/// The bookkeeping struct at the tail of every bucket-owned OS page. Ports
/// `allocator::page`.
///
/// # Invariants
/// - Lives at exactly `PAGE_SIZE - @sizeOf(Page)` bytes into a `PAGE_SIZE`-aligned
///   mapping — `ptrGetPage` depends on this.
/// - `free_list` is `null` exactly when every slot in the page is allocated
///   (`isFull`).
/// - `marker` names the owning bucket (see `Bucket.marker`). HPHA tells a bucket pointer from
///   a tree pointer by it; here only the debug check behind `Buckets.ptrInBucket` reads it.
///   It stays because this layout, HPHA's, fixes how many slots a page has.
pub const Page = extern struct {
    /// This page's membership in its `Bucket`'s page list. Byte offset 0, 8-byte
    /// aligned there (required by `IntrusiveList`; every `Page` position is itself
    /// 8-aligned, see `ptrGetPage`'s `// ALIGN:` reasoning).
    link: list.ListLink = list.ListLink.UNLINKED,
    /// Head of this page's intra-page free-slot list, or `null` if full. Byte
    /// offset 16 (64-bit), 8-byte aligned (immediately follows `link`, itself a
    /// multiple of 8 bytes).
    free_list: ?*FreeLink,
    /// This page's bucket index — `bucketSpacingFunctionAligned(elemSize)`. Byte
    /// offset 24 (64-bit), 2-byte aligned (`u16`'s own alignment).
    bucket_index: u16,
    /// Number of currently-allocated slots in this page. Byte offset 26 (64-bit),
    /// 2-byte aligned.
    use_count: u16,
    /// `owningBucket.marker() ^ (this page's own truncated address)`. See
    /// `Bucket.marker`. Byte offset 28 (64-bit), 4-byte aligned (`u32`'s own
    /// alignment; `bucket_index` + `use_count` together total 4 bytes, keeping
    /// this field's offset a multiple of 4 with no padding needed).
    marker: u32,

    /// The element size this page's slots serve.
    pub fn elemSize(this: *Page) usize {
        return bucketSpacingFunctionInverse(this.bucket_index);
    }

    /// This page's bucket index, widened from the raw stored `u16`.
    pub fn bucketIndex(this: *Page) usize {
        return this.bucket_index;
    }

    /// Whether this page currently has zero allocated slots — a candidate for
    /// `Buckets.purge`.
    pub fn isEmpty(this: *Page) bool {
        return this.use_count == 0;
    }

    /// Whether every slot in this page is currently allocated (`free_list` is
    /// exhausted).
    pub fn isFull(this: *Page) bool {
        return this.free_list == null;
    }

    /// `this` must be live, with `use_count` not already at its `u16` maximum
    /// (guaranteed by `initPageAt`'s own `slot_count <= maxInt(u16)` assertion:
    /// `use_count` never exceeds the page's total slot count).
    fn incUseCount(this: *Page) void {
        this.use_count += 1;
    }

    /// `this` must be live, with `use_count > 0`.
    fn decUseCount(this: *Page) void {
        std.debug.assert(this.use_count > 0);
        this.use_count -= 1;
    }

    /// Whether `marker` (a candidate owning bucket's marker) is consistent with
    /// this page's own stored, address-mixed marker. Ports `page::check_marker`.
    pub fn checkMarker(this: *Page, marker: u32) bool {
        const stored = this.marker;
        // SAFETY: `this` is a valid `*Page` (a live reference), so `@intFromPtr` is
        // total; the address is only truncated into a marker, never dereferenced.
        // PROVENANCE: address read for its bit pattern only, never turned back
        // into a pointer — no provenance is created or consumed here.
        // CAST: usize -> u32, truncating `this`'s own address — mirrors how the
        // marker was seeded in `initPageAt` below; only the low bits need to match.
        const addr: u32 = @truncate(@intFromPtr(this));
        return stored == (marker ^ addr);
    }
};

comptime {
    // link (2 words) + free_list (1 word) + {bucket_index, use_count, marker}
    // packed into 1 word (2 + 2 + 4 = 8 bytes) = 4 words on 64-bit.
    std.debug.assert(@sizeOf(Page) == 4 * @sizeOf(usize));
}

/// Recovers the `Page` bookkeeping struct owning a bucket-path payload pointer.
/// Ports `allocator::ptr_get_page`.
///
/// `ptr` must point into a page that a call to `initPageAt` (directly, or via
/// `Buckets.grow`, which maps the page via `systemAlloc` and then calls
/// `initPageAt` on it) previously initialized.
pub fn ptrGetPage(ptr: [*]u8) *Page {
    // SAFETY: `ptr` points into a page initialized by `initPageAt` (function contract),
    // i.e. inside a live PAGE_SIZE-aligned, PAGE_SIZE-byte mapping, so rounding down
    // yields that mapping's base and the tail offset below stays in the mapping.
    // ALIGN: round down to the PAGE_SIZE-aligned mapping base (`os.map`'s
    // guarantee, relied on transitively via this function's own contract), then
    // step forward to the Page struct's fixed tail position.
    const page_base = align_helpers.alignDown(ptr, os.PAGE_SIZE);
    const page = page_base + (os.PAGE_SIZE - @sizeOf(Page));
    // SAFETY: `page` is the tail slot `initPageAt` wrote a fully initialized `Page` into
    // (function contract), in bounds of the mapping and not aliased by any slot
    // (slots occupy only `usable` bytes); single-threaded, so no concurrent access.
    // ALIGN: `page_base` is PAGE_SIZE-aligned (hence 8-aligned) and
    // `PAGE_SIZE - @sizeOf(Page)` is a multiple of 8 (PAGE_SIZE is, @sizeOf(Page)
    // is), so `page` is 8-aligned — matches `@alignOf(Page)`.
    return @ptrCast(@alignCast(page));
}

/// Acquires one `PAGE_SIZE` buffer (already obtained — from `os.map` in
/// production, or a test's own heap-backed stand-in) and threads it into
/// `elem_size`-sized free slots with a `Page` at the tail. Ports the
/// free-list-building loop and the placement-new in `allocator::bucket_grow`.
///
/// `mem` must be valid for exactly `PAGE_SIZE` bytes, `PAGE_SIZE`-aligned, and not
/// concurrently accessed. `elem_size` must be a bucket size class
/// (`bucketSpacingFunctionInverse` of some index `< NUM_BUCKETS`).
fn initPageAt(mem: [*]u8, elem_size: usize, marker: u32) *Page {
    // SAFETY: `@intFromPtr` is total; this only checks the caller-contract alignment.
    std.debug.assert(@intFromPtr(mem) % os.PAGE_SIZE == 0);
    std.debug.assert(elem_size > 0);
    // The largest multiple of elem_size that leaves room for a trailing Page.
    const usable = os.PAGE_SIZE - @sizeOf(Page);
    const slot_count = usable / elem_size;
    std.debug.assert(slot_count <= std.math.maxInt(u16)); // "use_count would overflow u16"
    const n = slot_count * elem_size;
    var i: usize = 0;
    // EXPLICIT: threads the free-list `next` pointer through consecutive slots;
    // `i` is the state (byte offset of the slot being linked), not expressible as
    // an iterator over raw, uninitialized-until-written memory.
    while (i < n - elem_size) {
        // SAFETY: `i < n - elem_size` and `n <= usable = PAGE_SIZE - @sizeOf(Page)`, so
        // both `slot` and `next_slot` lie wholly inside the `PAGE_SIZE` bytes `mem` is
        // valid for (function contract); the memory is uninitialized, so the
        // `FreeLink` is only written, never read, before `slot_link.next` is set.
        const slot = mem + i;
        // ALIGN: `mem` is PAGE_SIZE-aligned (this function's contract, >= 8); `i`
        // is a multiple of `elem_size`, itself always a multiple of
        // `MIN_ALLOCATION` (8) — `bucketSpacingFunctionInverse` only ever returns
        // `(index + 1) << MIN_ALLOCATION_LOG2`. So `slot` is 8-aligned.
        const slot_link: *FreeLink = @ptrCast(@alignCast(slot));
        const next_slot = mem + (i + elem_size);
        // ALIGN: same reasoning as `slot` above (`i + elem_size` is likewise a
        // multiple of 8).
        const next_link: *FreeLink = @ptrCast(@alignCast(next_slot));
        slot_link.next = next_link;
        i += elem_size;
    }
    // SAFETY: the loop exits with `i == n - elem_size`, so the last slot is entirely
    // within `usable` bytes of the page (`mem` valid for PAGE_SIZE, function contract)
    // and does not overlap the tail `Page`.
    const last_slot = mem + i;
    // ALIGN: same reasoning as `slot` above (`i` is a multiple of 8).
    const last_link: *FreeLink = @ptrCast(@alignCast(last_slot));
    last_link.next = null;
    std.debug.assert(i + elem_size + @sizeOf(Page) <= os.PAGE_SIZE);

    // ALIGN: `mem` is PAGE_SIZE-aligned and valid for PAGE_SIZE bytes (this
    // function's contract), so `ptrGetPage` finds the correct, in-bounds tail slot.
    const page = ptrGetPage(mem);
    // SAFETY: `page` is a valid pointer to the (still uninitialized) tail slot; only its
    // address is read, so nothing uninitialized is touched.
    // PROVENANCE: address read for its bit pattern only, never turned back into a
    // pointer — no provenance is created or consumed here.
    // CAST: usize -> u32, truncating the page's own address to mix into its
    // stored marker (see `Page.checkMarker`); only the low bits need to
    // round-trip.
    const page_addr: u32 = @truncate(@intFromPtr(page));
    // CAST: usize -> u16, checked — `bucketSpacingFunctionAligned` always returns
    // a value < NUM_BUCKETS (32), which fits comfortably in u16.
    const bucket_index: u16 = @intCast(bucketSpacingFunctionAligned(elem_size));
    // SAFETY: slot 0 starts at `mem`, which is valid for PAGE_SIZE bytes and was just
    // threaded above as a `FreeLink`, so it is the initialized head of the free list.
    // ALIGN: `mem` is PAGE_SIZE-aligned (this function's contract), hence 8-aligned.
    const free_list: *FreeLink = @ptrCast(@alignCast(mem));
    page.* = .{
        .link = list.ListLink.UNLINKED,
        .free_list = free_list,
        .bucket_index = bucket_index,
        .use_count = 0,
        .marker = marker ^ page_addr,
    };
    return page;
}

/// XOR-mixed into every page's stored marker; ports `allocator::bucket::MARKER`.
const MARKER_CONST: u32 = 0x628b_f2b6;

/// One size class's page list. Ports `allocator::bucket`.
pub const Bucket = struct {
    /// This size class's pages, auto-sorted so pages with free slots stay near the
    /// front (`alloc`/`free` re-sort on the full/empty transition).
    pages: list.IntrusiveList(Page) = .init(),

    /// Builds an empty bucket. Ports `bucket::bucket` (HPHA's default constructor).
    pub fn init() Bucket {
        return .{};
    }

    /// A per-instance, deterministic page-ownership marker. HPHA seeds this from
    /// `rand()` at construction; this port derives it from the bucket's own
    /// address instead (deterministic, no RNG dependency — matches `orisnik`'s own
    /// substitution and its determinism reasoning). The value only feeds
    /// `Page.checkMarker`'s sanity check (never state-transition logic), so this
    /// substitution doesn't touch the cross-port invariant. Ports `bucket::marker`.
    pub fn marker(self: *Bucket) u32 {
        // SAFETY: `self` is a valid `*Bucket`, so `@intFromPtr` is total; the address is
        // truncated into a marker and never dereferenced.
        // PROVENANCE: address read for its bit pattern only, never turned back
        // into a pointer — no provenance is created or consumed here.
        // CAST: usize -> u32, truncating this bucket's own address (matches
        // HPHA's `(unsigned)((size_t)this)`).
        const addr: u32 = @truncate(@intFromPtr(self));
        return addr ^ MARKER_CONST;
    }

    /// The first page with a free slot, if any page in this bucket has one. Ports
    /// `bucket::get_free_page`.
    fn getFreePage(self: *Bucket) ?*Page {
        const front = self.pages.front() orelse return null;
        if (front.isFull()) return null;
        return front;
    }

    /// Adds a freshly-grown page (with a full free list) to this bucket. Ports the
    /// `mBuckets[bi].add_free_page(p)` call in `allocator::bucket_alloc(_direct)`.
    fn addFreePage(self: *Bucket, page: *Page) void {
        self.pages.pushFront(page);
    }

    /// Allocates one slot from `page`, which must have a free slot. Ports
    /// `bucket::alloc`.
    ///
    /// `page` must be live, currently a member of this bucket's page list, and
    /// not full.
    fn alloc(self: *Bucket, page: *Page) [*]u8 {
        page.incUseCount();
        // Named `free_head`, not `free` (which `orisnik`'s `bucket.rs` counterpart
        // uses) — this struct has its own `free` method in scope, and Zig errors
        // on identifier shadowing.
        const free_head = page.free_list;
        std.debug.assert(free_head != null); // "caller guaranteed page was not full"
        const next = free_head.?.next;
        page.free_list = next;
        if (next == null) {
            // The page just became full: move it to the back so mostly-empty
            // pages stay near the front of the list, matching HPHA's own
            // auto-sort.
            list.unlinkNode(page);
            self.pages.pushBack(page);
        }
        // SAFETY: `free_head` is non-null (asserted above, page not full per function
        // contract) and points at a slot of `page` at least 8 bytes large; the
        // slot leaves the free list here, so the caller becomes its sole owner.
        return @ptrCast(free_head.?);
    }

    /// Returns `ptr` (a slot of `page`) to `page`'s free list. Ports `bucket::free`.
    ///
    /// `page` must be live and currently a member of this bucket's page list.
    /// `ptr` must be a slot this bucket previously handed out from `page` via
    /// `alloc`, not currently free.
    fn free(self: *Bucket, page: *Page, ptr: [*]u8) void {
        const free_head = page.free_list;
        // SAFETY: `ptr` is a slot this bucket handed out from `page` and is not currently
        // free (function contract), so it is valid for a `FreeLink` (slots are >= 8
        // bytes) and no live user reference aliases it once it is being freed.
        // ALIGN: slots are 8-aligned (established in `initPageAt`).
        const link: *FreeLink = @ptrCast(@alignCast(ptr));
        link.next = free_head;
        page.free_list = link;
        page.decUseCount();
        if (free_head == null) {
            // The page was previously full: move it to the front, matching
            // HPHA's own auto-sort (freshly-freed pages are the best candidates
            // to reuse).
            list.unlinkNode(page);
            self.pages.pushFront(page);
        }
    }
};

/// All 32 bucket size classes, plus the bucket path's running allocated-byte total.
/// Ports the bucket-related slice of `allocator` (`mBuckets`,
/// `mTotalAllocatedSizeBuckets`, and the free `bucket_*` methods).
///
/// Generic over `Config` (see `Zig/CONVENTIONS.md`'s "`comptime` Toggles" section) with
/// a compiler-enforced zero-cost-when-disabled guarantee. This type reads only
/// `config.trace`, which adds the `tap` field and the transition-event emissions
/// (`letopis`; `examples/traces/EVENTS.md`). `config.debug` is not read here: guard
/// bytes, poisoning and the allocation records all live at `Orisnitsa`'s dispatch layer
/// (mirroring HPHA, where `bucket_alloc` and friends are guard-oblivious) plus
/// `isSmallAllocation`'s free function, so `Bucket`/`Page` need no parameterization of
/// their own.
pub fn Buckets(comptime config: Config) type {
    return struct {
        const Self = @This();

        /// One `Bucket` per size class, indexed by `bucketSpacingFunction` and its
        /// variants. `Bucket.init()` is a pure value (no address-dependent state at
        /// construction — see `list.zig`'s lazy-sentinel-init doc), so this repeat
        /// expression is comptime-evaluable, keeping `Buckets(config).init()` itself
        /// `comptime`-constructible per `Zig/CONVENTIONS.md`'s `comptime`-over-runtime
        /// guidance.
        buckets: [NUM_BUCKETS]Bucket = [1]Bucket{.init()} ** NUM_BUCKETS,
        /// Total bytes currently mapped for the bucket path (whole `PAGE_SIZE` pages).
        /// A plain field, not `orisnik`'s `Cell<usize>` — see the module doc's "`&self`
        /// vs `*Self`" section.
        allocated_bytes: usize = 0,
        /// The address of every page in `buckets`' lists, and nothing else: what
        /// `ptrInBucket` answers from. Its own table is not in `allocated_bytes`, and has no
        /// transition event: HPHA has no such table (see `pages.zig`).
        pages: PageSet = .{},
        /// Where this path's transition events go (`letopis`; empty unless a replay
        /// installed a log). `void` unless `config.trace`.
        tap: if (config.trace) letopis_event.Tap else void = if (config.trace) .{} else {},

        /// Builds a fresh set of empty buckets, none of them yet holding any pages.
        pub fn init() Self {
            return .{};
        }

        /// Total bytes currently claimed from the OS by the bucket path (whole pages,
        /// not payload bytes). Ports the bucket half of `allocator::allocated`.
        pub fn allocated(self: *Self) usize {
            return self.allocated_bytes;
        }

        /// Maps one fresh `PAGE_SIZE` OS page and adds it to the set of bucket pages. Ports
        /// `allocator::bucket_system_alloc`.
        ///
        /// Null if the OS refuses the page, or a larger table for the set; then no page was
        /// mapped and the set holds what it held.
        fn systemAlloc(self: *Self) ?[*]u8 {
            if (!self.pages.reserve()) return null;
            const ptr = os.map(os.PAGE_SIZE) orelse return null;
            // PROVENANCE: address read for its value only, to name the page.
            self.pages.insert(@intFromPtr(ptr));
            self.allocated_bytes += os.PAGE_SIZE;
            // PROVENANCE: address read for its value only, to name the mapping.
            if (config.trace) self.tap.emit(.{ .map = .{ .kind = .bucket, .base = @intFromPtr(ptr), .bytes = os.PAGE_SIZE } });
            return ptr;
        }

        /// Removes one `PAGE_SIZE` OS page from the set of bucket pages and returns it. Ports
        /// `allocator::bucket_system_free`.
        ///
        /// `ptr` must be a still-live result of `systemAlloc` on `self`.
        fn systemFree(self: *Self, ptr: [*]u8) void {
            // PROVENANCE: as in `systemAlloc`.
            if (config.trace) self.tap.emit(.{ .unmap = .{ .base = @intFromPtr(ptr), .bytes = os.PAGE_SIZE } });
            // PROVENANCE: address read for its value only, to name the page.
            self.pages.remove(@intFromPtr(ptr));
            os.unmap(ptr, os.PAGE_SIZE);
            self.allocated_bytes -= os.PAGE_SIZE;
        }

        /// Maps a fresh page and threads it for `elem_size`-sized slots, owned by
        /// bucket `bi`. Ports `allocator::bucket_grow`.
        fn grow(self: *Self, bi: usize) ?*Page {
            std.debug.assert(bi < NUM_BUCKETS);
            const elem_size = bucketSpacingFunctionInverse(bi);
            const mem = self.systemAlloc() orelse return null;
            const mrk = self.buckets[bi].marker();
            // `mem` is exactly PAGE_SIZE bytes, PAGE_SIZE-aligned (`os.map`'s
            // guarantee), and freshly mapped (exclusively ours, nothing else accesses
            // it concurrently — this port is single-threaded in v0.1.0); `elem_size`
            // is a real bucket size class (`bi < NUM_BUCKETS`, checked above).
            return initPageAt(mem, elem_size, mrk);
        }

        /// Allocates `size` bytes on the bucket path, computing the bucket index from
        /// `size` directly. Ports `allocator::bucket_alloc`.
        ///
        /// Used by tests only: HPHA calls `bucket_alloc` from `bucket_realloc` alone, and
        /// `realloc` reaches the same bucket through `reallocDirect`, which `allocDirect`
        /// serves. (`orisnik` gates its counterpart to its test build.)
        pub fn alloc(self: *Self, size: usize) ?[*]u8 {
            std.debug.assert(size <= MAX_SMALL_ALLOCATION);
            const bi = bucketSpacingFunction(size);
            return self.allocDirect(bi);
        }

        /// Allocates from a pre-computed bucket index. Ports
        /// `allocator::bucket_alloc_direct`.
        pub fn allocDirect(self: *Self, bi: usize) ?[*]u8 {
            std.debug.assert(bi < NUM_BUCKETS);
            const bucket = &self.buckets[bi];
            const page = bucket.getFreePage() orelse blk: {
                const p = self.grow(bi) orelse return null;
                bucket.addFreePage(p);
                // PROVENANCE: address read for its value only, to name the page.
                if (config.trace) self.tap.emit(.{ .page_spawn = .{ .bucket = bi, .page = @intFromPtr(p) } });
                break :blk p;
            };
            // `page` is live and was just confirmed to have a free slot
            // (`getFreePage`'s own check) or was freshly grown (always has free
            // slots); it is a member of `bucket`'s page list either way.
            const slot = bucket.alloc(page);
            // `Bucket.alloc` moved the page to the back of its list iff this slot filled it.
            if (config.trace and page.isFull()) {
                // PROVENANCE: as above.
                self.tap.emit(.{ .page_full = .{ .bucket = bi, .page = @intFromPtr(page) } });
            }
            return slot;
        }

        /// Grows or shrinks a bucket-path allocation in place if the current slot's
        /// element size can already accommodate `size`; otherwise allocates a new,
        /// larger slot, copies, and frees the old one. Ports
        /// `allocator::bucket_realloc`.
        ///
        /// `ptr` must be a still-live bucket-path allocation this instance produced.
        pub fn realloc(self: *Self, ptr: [*]u8, size: usize) ?[*]u8 {
            std.debug.assert(size <= MAX_SMALL_ALLOCATION);
            // Bucket `bucketSpacingFunction(size)`'s element size is the smallest class
            // that holds `size`.
            return self.reallocDirect(ptr, size, bucketSpacingFunction(size));
        }

        /// `realloc` with the bucket to move to chosen by the caller: in place if the
        /// current slot's element size can already accommodate `size`, otherwise a new
        /// slot from bucket `bi`, a copy, and the old slot freed.
        /// `Orisnitsa.bucketReallocAligned` passes the bucket of `roundUp(size,
        /// alignment)`, so that a move keeps the alignment (`docs/errata/README.md` E11: HPHA's
        /// `bucket_realloc` takes the bucket of `size` alone, which `realloc` keeps
        /// doing).
        ///
        /// `ptr` must be a still-live bucket-path allocation this instance produced, and `bi`,
        /// if below `NUM_BUCKETS`, must name a bucket whose element size is at least `size`
        /// (an index past the last bucket fails `allocDirect`'s bounds check before any copy).
        pub fn reallocDirect(self: *Self, ptr: [*]u8, size: usize, bi: usize) ?[*]u8 {
            std.debug.assert(bi < NUM_BUCKETS and size <= bucketSpacingFunctionInverse(bi));
            const page = ptrGetPage(ptr);
            const elem_size = page.elemSize();
            if (size <= elem_size) return ptr;
            // Bucket `bi`'s slots hold at least `size` bytes (this function's contract).
            const new_ptr = self.allocDirect(bi) orelse return null;
            // SAFETY: `ptr` is valid for `elem_size` bytes (its slot's own size, an upper
            // bound on the live payload within it); `new_ptr` was just allocated with
            // room for at least `size > elem_size` bytes — copying `elem_size` bytes
            // fits in both.
            // (Slices are formed over raw slot memory; the two slots are distinct, so
            // the ranges cannot overlap as `@memcpy` requires.)
            @memcpy(new_ptr[0..elem_size], ptr[0..elem_size]);
            // `ptr` is a live bucket-path allocation this instance produced (this
            // function's contract), not used again after this call.
            self.free(ptr);
            return new_ptr;
        }

        /// Frees a bucket-path allocation, recovering its bucket index from its page.
        /// Ports `allocator::bucket_free`.
        ///
        /// `ptr` must be a still-live bucket-path allocation this instance produced.
        pub fn free(self: *Self, ptr: [*]u8) void {
            const page = ptrGetPage(ptr);
            const bi = page.bucketIndex();
            std.debug.assert(bi < NUM_BUCKETS);
            const bucket = &self.buckets[bi];
            if (config.trace) self.noteRefill(bi, page);
            bucket.free(page, ptr);
        }

        /// Frees a bucket-path allocation given its original bucket index directly
        /// (skipping `free`'s read of the page's own) — used when the caller
        /// already knows the exact original size/alignment. Ports
        /// `allocator::bucket_free_direct`.
        ///
        /// `ptr` must be a still-live allocation this instance produced from bucket `bi`.
        pub fn freeDirect(self: *Self, ptr: [*]u8, bi: usize) void {
            std.debug.assert(bi < NUM_BUCKETS);
            const page = ptrGetPage(ptr);
            // `page` is live; caller guarantees `bi` matches `ptr`'s actual bucket
            // (mirrors HPHA's own `assert(bi == p->bucket_index())`).
            std.debug.assert(page.bucketIndex() == bi);
            const bucket = &self.buckets[bi];
            if (config.trace) self.noteRefill(bi, page);
            bucket.free(page, ptr);
        }

        /// Emits `page-refill` if `page` is full — called just before a slot goes back to
        /// it, which is exactly when `Bucket.free` will move it to the front of its list.
        fn noteRefill(self: *Self, bi: usize, page: *Page) void {
            if (page.isFull()) {
                // PROVENANCE: address read for its value only, to name the page.
                self.tap.emit(.{ .page_refill = .{ .bucket = bi, .page = @intFromPtr(page) } });
            }
        }

        /// Whether `ptr`, a live allocation of this instance, is a bucket-path one — what the
        /// pointer-only `free`/`realloc`/`size` overloads dispatch on. Ports
        /// `allocator::ptr_in_bucket`.
        ///
        /// Deliberate deviation from HPHA (`docs/errata/README.md` E6): HPHA reads a bucket
        /// index and a marker at the end of the pointer's page, and trusts them if they
        /// match. For a large block, the program's own data can be there: it can match, and
        /// it may never have been initialised (E12). This port looks the page up in the set of
        /// its bucket pages (`PageSet`): the answer is exact, and no byte of the page is read.
        /// Safe builds compare it with every bucket's page list; HPHA's `#ifndef NDEBUG` scan
        /// looks at the list of the one bucket those bytes name.
        pub fn ptrInBucket(self: *Self, ptr: [*]u8) bool {
            // PROVENANCE: address read for its value only, to name the page.
            const result = self.pages.contains(@intFromPtr(ptr));
            // `assert` evaluates its argument in every build, `ReleaseFast` included, and this
            // one walks the page lists: hence the test around it (`docs/errata/README.md` E13).
            if (std.debug.runtime_safety) {
                // "the set of bucket pages disagrees with the page lists and their markers"
                std.debug.assert(result == self.listsHoldPageOf(ptr));
            }
            return result;
        }

        /// Writes at `at` what makes HPHA's `ptr_in_bucket` take a page for a bucket's: the
        /// index and the marker of bucket `bi`, as they would be in a `Page` at address
        /// `standing_at`. A program can hold these bytes in a large block
        /// (`docs/errata/README.md` E6). For tests.
        ///
        /// `at` must be valid for `@sizeOf(Page)` bytes, and 8-aligned; `bi` below `NUM_BUCKETS`.
        pub fn forgePage(self: *Self, at: [*]u8, standing_at: usize, bi: usize) void {
            comptime std.debug.assert(builtin.is_test);
            // ALIGN: 8-aligned by this function's contract.
            // SAFETY: valid for a `Page` by this function's contract.
            const page: *Page = @ptrCast(@alignCast(at));
            page.* = .{
                .free_list = null,
                // CAST: usize -> u16, a bucket index (below 32), @intCast checked.
                .bucket_index = @intCast(bi),
                .use_count = 0,
                // CAST: usize -> u32, truncating the address as `initPageAt` does.
                // INDEX: `bi < NUM_BUCKETS`, by this function's contract.
                .marker = self.buckets[bi].marker() ^ @as(u32, @truncate(standing_at)),
            };
        }

        /// HPHA's own test of a page: index in range, and that bucket's marker. What
        /// `ptrInBucket` answered from up to v0.3.2. For tests: the last `@sizeOf(Page)` bytes
        /// of `ptr`'s page must be mapped and initialised.
        pub fn hphaPtrInBucket(self: *Self, ptr: [*]u8) bool {
            comptime std.debug.assert(builtin.is_test);
            const page = ptrGetPage(ptr);
            const bi = page.bucketIndex();
            return bi < NUM_BUCKETS and page.checkMarker(self.buckets[bi].marker());
        }

        /// Whether one of the page lists holds the page of `ptr`, with that bucket's marker:
        /// the exhaustive check behind `ptrInBucket`'s `assert`, never on a release path.
        /// Reads only pages that a list holds.
        fn listsHoldPageOf(self: *Self, ptr: [*]u8) bool {
            // The result may be no `Page` at all: it is compared, not read, until a list is
            // found to hold it.
            const page = ptrGetPage(ptr);
            for (&self.buckets) |*bucket| {
                if (bucket.pages.contains(&page.link) and page.checkMarker(bucket.marker())) return true;
            }
            return false;
        }

        /// Returns every page with zero live allocations back to the OS. Ports
        /// `allocator::bucket_purge`.
        ///
        /// The walk visits the *whole* page list, stopping only at the first **full**
        /// page — it does not stop at a merely partially-used one. That distinction is
        /// HPHA's, and it is load-bearing: `Bucket`'s auto-sort only re-orders a page on
        /// its full↔not-full transition (`Bucket.alloc` pushes to the back on becoming
        /// full, `Bucket.free` to the front on ceasing to be full), so the ordering
        /// *among* not-full pages is arbitrary and an empty page can sit behind a
        /// partially-used one. v0.1.0 broke out of the loop on the first non-empty page
        /// and so left those unreclaimed; see
        /// `docs/audits/2026-08-29-pre-v0.2.0-audit.md`.
        ///
        /// When no page is left, the table of the set of bucket pages goes back too, so that
        /// an allocator with nothing allocated keeps nothing mapped after a purge.
        pub fn purge(self: *Self) void {
            for (&self.buckets) |*bucket| {
                const sentinel = bucket.pages.sentinel();
                // EXPLICIT: raw link-chase rather than a `front()` loop — the walk must
                // advance *past* pages it does not free (unlike v0.1.0's head-only
                // version), and it must latch each node's successor before unlinking it.
                // `cur` is the state; no higher-level construct can express a traversal
                // whose current node is spliced out mid-walk.
                // SAFETY: `sentinel` is live and self-linked (`sentinel()`'s own
                // guarantee), so its `next` is live.
                var cur = sentinel.next.?;
                while (cur != sentinel) {
                    // SAFETY: `cur != sentinel`, so it is a real node's link, and every
                    // node in this list is a `Page` whose `link` field it belongs to.
                    const page: *Page = @fieldParentPtr("link", cur);
                    if (page.isFull()) {
                        // HPHA's own early-out: a full page means every page after it is
                        // at least as full, since `Bucket.alloc` moves pages to the back
                        // exactly when they fill up.
                        break;
                    }
                    // Latched before the unlink below, which rewrites `cur`'s own links.
                    const next = cur.next.?;
                    if (page.isEmpty()) {
                        list.unlinkNode(page);
                        // PROVENANCE: address read for its value only, to name the page.
                        if (config.trace) self.tap.emit(.{ .page_release = .{ .bucket = page.bucketIndex(), .page = @intFromPtr(page) } });
                        // ALIGN: `page` is a live `Page`, always
                        // `PAGE_SIZE - @sizeOf(Page)` bytes into its owning
                        // PAGE_SIZE-aligned mapping (the type's own invariant); rounding
                        // its address down recovers that mapping's base.
                        // SAFETY: `page` is a live `*Page` (just unlinked, not yet freed),
                        // so viewing it as a byte pointer is in bounds; the mapping is
                        // only released below, after this address is consumed.
                        const page_bytes: [*]u8 = @ptrCast(page);
                        const mem = align_helpers.alignDown(page_bytes, os.PAGE_SIZE);
                        // `mem` is the live mapping `page` belongs to (established
                        // above), not referenced again after this call (the page was just
                        // unlinked from every structure this module tracks it through,
                        // and `next` was latched before the unlink).
                        self.systemFree(mem);
                    }
                    cur = next;
                }
            }
            if (self.pages.isEmpty()) self.pages.release();
        }

        /// The end of the teardown, after the last `purge`: returns the table of the set of
        /// bucket pages even if pages with a live block stay mapped. `ptrInBucket` must not be
        /// asked anything afterwards.
        pub fn deinit(self: *Self) void {
            self.pages.release();
        }
    };
}

const testing = std.testing;

// A `PAGE_SIZE`-sized, `PAGE_SIZE`-aligned heap buffer standing in for a real OS
// page — lets `initPageAt` (the actual bucket logic) run under `std.testing.allocator`
// leak detection without touching real `os.map`/`VirtualAlloc`/`mmap`.
const FakePage = struct {
    buf: []align(os.PAGE_SIZE) u8,

    fn init(allocator: std.mem.Allocator) !FakePage {
        const buf = try allocator.alignedAlloc(u8, comptime std.mem.Alignment.fromByteUnits(os.PAGE_SIZE), os.PAGE_SIZE);
        @memset(buf, 0);
        return .{ .buf = buf };
    }

    fn deinit(self: *FakePage, allocator: std.mem.Allocator) void {
        allocator.free(self.buf);
    }

    fn ptr(self: *FakePage) [*]u8 {
        // SAFETY: test-only; `buf` is a live, PAGE_SIZE-aligned, PAGE_SIZE-byte heap
        // allocation until `deinit`, satisfying `initPageAt`'s `mem` contract.
        return self.buf.ptr;
    }
};

test "bucket spacing round-trips every class" {
    for (0..NUM_BUCKETS) |bi| {
        const size = bucketSpacingFunctionInverse(bi);
        try testing.expectEqual(bi, bucketSpacingFunctionAligned(size));
        try testing.expectEqual(bi, bucketSpacingFunction(size));
        // One byte over a class boundary rounds up into the next class (except
        // at the top, where it would exceed MAX_SMALL_ALLOCATION).
        if (bi + 1 < NUM_BUCKETS) {
            try testing.expectEqual(bi + 1, bucketSpacingFunction(size + 1));
        }
    }
    try testing.expectEqual(MIN_ALLOCATION, bucketSpacingFunctionInverse(0));
    try testing.expectEqual(MAX_SMALL_ALLOCATION, bucketSpacingFunctionInverse(NUM_BUCKETS - 1));
}

test "clamp and is-small-allocation" {
    // Raised to `MIN_ALLOCATION` without the guard; with it (16 bytes, already a whole
    // class), left as the caller asked, as HPHA's guard-aware clamp does.
    inline for ([_]Config{ .{}, .{ .debug = true } }) |config| {
        const memory_guard_size = guard.memoryGuardSize(config);
        for ([_]usize{ 1, MIN_ALLOCATION - 1 }) |size| {
            const want = if (memory_guard_size == 0) MIN_ALLOCATION else size;
            try testing.expectEqual(want, clampSmallAllocation(config, size));
            try testing.expect(clampSmallAllocation(config, size) + memory_guard_size >= MIN_ALLOCATION);
        }
        try testing.expectEqual(MIN_ALLOCATION, clampSmallAllocation(config, MIN_ALLOCATION));
        try testing.expectEqual(MIN_ALLOCATION + 1, clampSmallAllocation(config, MIN_ALLOCATION + 1));
        // `realloc` clamps before testing smallness: a huge size stays as it is.
        const max = std.math.maxInt(usize);
        try testing.expectEqual(max, clampSmallAllocation(config, max));
        try testing.expectEqual(max - 9, clampSmallAllocation(config, max - 9));
    }
    // The threshold itself shifts down by `guard.memoryGuardSize(config)` under
    // `config.debug` (0 otherwise, restoring the pre-v0.2.0 boundary exactly) —
    // see `isSmallAllocation`'s own doc.
    inline for ([_]Config{ .{}, .{ .debug = true } }) |config| {
        const boundary = MAX_SMALL_ALLOCATION - guard.memoryGuardSize(config);
        try testing.expect(isSmallAllocation(config, boundary));
        try testing.expect(!isSmallAllocation(config, boundary + 1));
    }
}

test "initPageAt threads the free list and computes slot count" {
    const allocator = testing.allocator;
    var fp = try FakePage.init(allocator);
    defer fp.deinit(allocator);
    const elem_size = 32;
    const page = initPageAt(fp.ptr(), elem_size, 0xDEAD_BEEF);
    try testing.expectEqual(elem_size, page.elemSize());
    try testing.expect(page.isEmpty());
    try testing.expect(!page.isFull());

    // Walk the free list to the end, counting slots, and confirm the marker
    // round-trips against the seed used above.
    var cur = page.free_list;
    var count: usize = 0;
    while (cur) |c| : (cur = c.next) {
        count += 1;
    }
    const expected = (os.PAGE_SIZE - @sizeOf(Page)) / elem_size;
    try testing.expectEqual(expected, count);
    try testing.expect(page.checkMarker(0xDEAD_BEEF));
    try testing.expect(!page.checkMarker(0xCAFE_BABE));
}

test "bucket alloc/free cycle updates free list and use count" {
    const allocator = testing.allocator;
    var fp = try FakePage.init(allocator);
    defer fp.deinit(allocator);
    const elem_size = 16;
    const page = initPageAt(fp.ptr(), elem_size, 0);
    var bucket: Bucket = .init();
    bucket.addFreePage(page);

    const a = bucket.alloc(page);
    try testing.expectEqual(@as(u16, 1), page.use_count);
    const b = bucket.alloc(page);
    try testing.expect(a != b);
    try testing.expectEqual(@as(u16, 2), page.use_count);

    bucket.free(page, a);
    try testing.expectEqual(@as(u16, 1), page.use_count);

    bucket.free(page, b);
    try testing.expect(page.isEmpty());
}

test "bucket alloc sorts full page behind partial page" {
    const allocator = testing.allocator;
    var fp_small = try FakePage.init(allocator); // small elem_size -> many slots
    defer fp_small.deinit(allocator);
    var fp = try FakePage.init(allocator);
    defer fp.deinit(allocator);
    const elem_size = MAX_SMALL_ALLOCATION; // largest class -> fewest slots
    const big_elem_size = MIN_ALLOCATION;
    const full_page = initPageAt(fp.ptr(), elem_size, 0);
    const roomy_page = initPageAt(fp_small.ptr(), big_elem_size, 0);
    var bucket: Bucket = .init();
    bucket.addFreePage(full_page);
    bucket.addFreePage(roomy_page);
    try testing.expectEqual(roomy_page, bucket.getFreePage().?);

    // Exhaust every slot in `full_page` (few slots, since elem_size is large).
    const slots = (os.PAGE_SIZE - @sizeOf(Page)) / elem_size;
    for (0..slots) |_| {
        _ = bucket.alloc(full_page);
    }
    // `full_page` auto-sorted to the back; `roomy_page` is still servable.
    try testing.expectEqual(roomy_page, bucket.getFreePage().?);
}

// The five `Buckets`-level tests below (as opposed to the `Bucket`/`initPageAt`
// tests above, which use `FakePage`) call `Buckets.init()` and allocate through
// it, which reaches real `os.map` — exercised by native `zig build test` on all
// three CI OSes (zig-ci.yml), just like `os.zig`'s own tests.

test "Buckets.allocDirect grows and serves from the same page" {
    var buckets: Buckets(.{}) = .init();
    const bi = bucketSpacingFunction(24); // -> the 24-byte class
    const a = buckets.allocDirect(bi) orelse return error.TestUnexpectedResult; // "OS map failed"
    const b = buckets.allocDirect(bi) orelse return error.TestUnexpectedResult; // "OS map failed"
    try testing.expect(a != b);
    buckets.freeDirect(a, bi);
    buckets.freeDirect(b, bi);
    buckets.purge();
    try testing.expectEqual(@as(usize, 0), buckets.allocated());
}

test "a refused page or table fails the allocation and claims nothing" {
    defer os.test_vm.clearFailure();
    const before = os.test_vm.liveMappings();
    var buckets: Buckets(.{}) = .init();
    for ([_]usize{ 0, 1 }) |budget| {
        // With a budget of 1, the first table maps and the page is refused.
        os.test_vm.failMapAfter(budget);
        try testing.expect(buckets.allocDirect(0) == null);
        try testing.expectEqual(@as(usize, 0), buckets.allocated());
        try testing.expectEqual(before + @as(isize, @intCast(budget)), os.test_vm.liveMappings());
    }
    os.test_vm.clearFailure();
    // Fill the table to its limit with made-up pages: the next one needs a larger table. They
    // are the last of the address space, which no program is given.
    for (1..os.PAGE_SIZE / @sizeOf(usize) / 2 + 1) |back| {
        try testing.expect(buckets.pages.reserve());
        buckets.pages.insert(0 -% back * os.PAGE_SIZE);
    }
    for ([_]usize{ 0, 1 }) |budget| {
        os.test_vm.failMapAfter(budget);
        try testing.expect(buckets.allocDirect(0) == null);
        try testing.expectEqual(@as(usize, 0), buckets.allocated());
        try testing.expectEqual(before + 1, os.test_vm.liveMappings());
    }
    os.test_vm.clearFailure();
    const ptr = buckets.allocDirect(0) orelse return error.TestUnexpectedResult; // "the OS answers again"
    try testing.expect(buckets.ptrInBucket(ptr));
    buckets.freeDirect(ptr, 0);
    buckets.purge();
    try testing.expectEqual(@as(usize, 0), buckets.allocated());
    // The made-up pages are still in the set, so the purge kept its table.
    buckets.deinit();
    try testing.expectEqual(before, os.test_vm.liveMappings());
}

test "a purge that leaves no page returns the table too" {
    const before = os.test_vm.liveMappings();
    var buckets: Buckets(.{}) = .init();
    for (0..2) |_| {
        const kept = buckets.allocDirect(3) orelse return error.TestUnexpectedResult; // "OS map failed"
        const freed = buckets.allocDirect(4) orelse return error.TestUnexpectedResult; // "OS map failed"
        try testing.expectEqual(before + 3, os.test_vm.liveMappings());
        buckets.freeDirect(freed, 4);
        buckets.purge();
        // One page left, so the table stays, and still knows it.
        try testing.expectEqual(before + 2, os.test_vm.liveMappings());
        try testing.expect(buckets.ptrInBucket(kept));
        buckets.freeDirect(kept, 3);
        buckets.purge();
        try testing.expectEqual(before, os.test_vm.liveMappings());
    }
}

test "Buckets.free recovers the bucket index from the page" {
    var buckets: Buckets(.{}) = .init();
    const ptr = buckets.alloc(40) orelse return error.TestUnexpectedResult; // "OS map failed"
    try testing.expect(buckets.ptrInBucket(ptr));
    buckets.free(ptr);
    buckets.purge();
    try testing.expectEqual(@as(usize, 0), buckets.allocated());
}

test "Buckets.realloc grows in place within the same class" {
    var buckets: Buckets(.{}) = .init();
    const ptr = buckets.alloc(8) orelse return error.TestUnexpectedResult; // "OS map failed"
    const grown = buckets.realloc(ptr, 8) orelse return error.TestUnexpectedResult; // "same-size realloc never fails"
    try testing.expectEqual(ptr, grown); // growing within the same elem_size stays in place
    buckets.free(grown);
    buckets.purge();
}

test "Buckets.realloc moves to a larger class and copies" {
    var buckets: Buckets(.{}) = .init();
    const ptr = buckets.alloc(8) orelse return error.TestUnexpectedResult; // "OS map failed"
    // SAFETY: test-only; `ptr` is a live 8-byte-class slot (`alloc(8)`), valid for 8 bytes.
    @memset(ptr[0..8], 0xAB);
    const grown = buckets.realloc(ptr, 200) orelse return error.TestUnexpectedResult; // "OS map failed"
    try testing.expect(ptr != grown); // 200 bytes needs a different size class
    // SAFETY: test-only; `grown` is a live slot from a >= 200-byte class, valid for 8 bytes.
    try testing.expect(std.mem.allEqual(u8, grown[0..8], 0xAB)); // realloc must preserve payload bytes
    buckets.free(grown);
    buckets.purge();
}

test "Buckets.purge returns fully empty pages only" {
    var buckets: Buckets(.{}) = .init();
    const bi = bucketSpacingFunction(16);
    const a = buckets.allocDirect(bi) orelse return error.TestUnexpectedResult; // "OS map failed"
    const b = buckets.allocDirect(bi) orelse return error.TestUnexpectedResult; // "OS map failed"
    const before = buckets.allocated();
    try testing.expect(before > 0);
    buckets.freeDirect(a, bi);
    buckets.purge();
    // `b` is still live in the same page, so purge must not have reclaimed it.
    try testing.expectEqual(before, buckets.allocated()); // "page with a live slot must survive purge"
    buckets.freeDirect(b, bi);
    buckets.purge();
    try testing.expectEqual(@as(usize, 0), buckets.allocated()); // "fully-empty page must be reclaimed"
}

test "Buckets.purge reclaims an empty page behind a partial one" {
    // F3 regression (docs/audits/2026-08-29-pre-v0.2.0-audit.md): `purge` must walk
    // the *whole* page list, stopping only at a full page — an empty page sitting
    // behind a partially-used one is still reclaimable, and HPHA reclaims it.
    //
    // Builds exactly that list state: fill page A (which auto-sorts it to the back
    // and spawns page B at the front), take one slot from B, then free one slot of
    // A — A was full, so it returns to the front, giving `[A partial, B partial]`.
    // Freeing B's only slot leaves `[A partial, B empty]` with no re-sort, since B
    // was never full. v0.1.0 broke out of the loop on A and leaked B's whole page.
    var buckets: Buckets(.{}) = .init();
    const elem_size = MAX_SMALL_ALLOCATION; // largest class => fewest slots to fill
    const bi = bucketSpacingFunction(elem_size);
    const slots = (os.PAGE_SIZE - @sizeOf(Page)) / elem_size;

    const page_a = try testing.allocator.alloc([*]u8, slots);
    defer testing.allocator.free(page_a);
    for (0..slots) |i| {
        page_a[i] = buckets.allocDirect(bi) orelse return error.TestUnexpectedResult; // "OS map failed"
    }
    // One more request finds A full, so it grows page B at the front.
    const b_slot = buckets.allocDirect(bi) orelse return error.TestUnexpectedResult; // "OS map failed"
    try testing.expectEqual(@as(usize, 2 * os.PAGE_SIZE), buckets.allocated()); // "expected exactly two pages"

    // A was full, so freeing one slot re-sorts it to the front, ahead of B.
    buckets.freeDirect(page_a[slots - 1], bi);
    // B was never full, so this triggers no re-sort: B stays behind A.
    buckets.freeDirect(b_slot, bi);

    buckets.purge();
    // "the empty page behind a partially-used one must still be reclaimed"
    try testing.expectEqual(@as(usize, os.PAGE_SIZE), buckets.allocated());

    for (page_a[0 .. slots - 1]) |slot| buckets.freeDirect(slot, bi);
    buckets.purge();
    try testing.expectEqual(@as(usize, 0), buckets.allocated());
}
