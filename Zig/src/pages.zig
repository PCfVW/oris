// SPDX-License-Identifier: MIT OR Apache-2.0
//! The set of bucket pages: how the allocator tells a small block from a large one.
//!
//! Given a pointer alone, HPHA's `ptr_in_bucket` reads an index and a marker at the end of the
//! pointer's page. In a large block those bytes belong to the program, so the answer can be
//! wrong, and the read can be one of undefined memory (`docs/errata/README.md` E6 and E12).
//! `PageSet` holds the address of every bucket page instead: the answer is exact, and no byte
//! of the page is read. HPHA has nothing like it; `docs/errata/E6-exact-routing.md` has the
//! design, the alternatives and their cost.
//!
//! # Structure
//! An open-addressed hash table of page numbers (address divided by `PAGE_SIZE`) in an OS
//! mapping of its own, with linear probing. It is never more than half full, so every probe
//! ends at an empty slot. A removal shifts later entries back rather than leaving a mark, so
//! the cost of a lookup depends on the pages present, not on those that came and went.
//!
//! The same structure as `orisnik`'s `pages.rs`, hash included. The position of an entry
//! depends on addresses, but no answer does, so no state transition does either.

const std = @import("std");
const os = @import("os.zig");

/// A slot that holds no page. Page number 0 would be the first 64 KiB of the address space,
/// which no system here maps.
const EMPTY: usize = 0;

/// Slots of the first table: one `PAGE_SIZE` mapping, room for 4096 pages (256 MiB of small
/// allocations) on a 64-bit target.
const FIRST_CAPACITY: usize = os.PAGE_SIZE / @sizeOf(usize);

/// The number of the page that holds `address`.
fn pageNumber(address: usize) usize {
    return address / os.PAGE_SIZE;
}

/// Where the search for `number` starts, in a table of `capacity` slots (a power of two).
fn homeSlot(number: usize, capacity: usize) usize {
    const product = @as(u64, number) *% 0x9E37_79B9_7F4A_7C15;
    // CAST: u64 -> usize, a value below 2^32 after the shift, @intCast checked.
    const hash: usize = @intCast(product >> 32);
    return hash & (capacity - 1);
}

/// The slot that holds `number`, or the empty slot where the search for it ends.
///
/// `slots` must point at `capacity` live, initialised slots, `capacity` a power of two, at
/// least one of them `EMPTY`.
fn find(slots: [*]const usize, capacity: usize, number: usize) usize {
    var i = homeSlot(number, capacity);
    // EXPLICIT: a probe loop; `i` is the state, and the search ends at the first match or
    // empty slot, one of which exists (this function's contract).
    while (true) {
        // INDEX: `i < capacity`, by the mask in `homeSlot` and below.
        const found = slots[i];
        if (found == number or found == EMPTY) return i;
        i = (i + 1) & (capacity - 1);
    }
}

/// An exact set of `PAGE_SIZE`-aligned addresses.
///
/// # Invariants
/// - `slots` is null exactly when `capacity` is 0. Otherwise it points at `capacity` live,
///   initialised slots, in one mapping this set owns.
/// - `capacity` is 0 or a power of two, and `2 * len <= capacity`.
/// - Each page number present is in exactly one slot, and no slot between its home
///   (`homeSlot`) and that one, going up and around, is `EMPTY`.
pub const PageSet = struct {
    /// The table; null until the first page is added, and after `release`.
    slots: ?[*]usize = null,
    /// Number of slots: 0, or a power of two.
    capacity: usize = 0,
    /// Number of pages present.
    len: usize = 0,

    /// Whether the page that holds `address` is in the set. Reads only the table.
    ///
    /// The search of `find`, written out: this is the hot path, and it needs what the slot
    /// holds, not where it is. Reading it again through `find`'s index was measurably slower.
    pub fn contains(self: *const PageSet, address: usize) bool {
        const slots = self.slots orelse return false;
        const number = pageNumber(address);
        var i = homeSlot(number, self.capacity);
        // EXPLICIT: a probe loop, as in `find`; `i` is the state, and the type's invariants
        // give the empty slot that ends it.
        while (true) {
            // INDEX: `i < capacity`, by the mask in `homeSlot` and below.
            const found = slots[i];
            // Page number 0 is never in the set: it is the mark of an empty slot.
            if (found == number) return number != EMPTY;
            if (found == EMPTY) return false;
            i = (i + 1) & (self.capacity - 1);
        }
    }

    /// Makes room for one more page. Returns `false`, with the set unchanged, if that takes a
    /// larger table and the OS refuses it.
    pub fn reserve(self: *PageSet) bool {
        const capacity = self.capacity;
        if (2 * (self.len + 1) <= capacity) return true;
        const larger = if (capacity == 0) FIRST_CAPACITY else 2 * capacity;
        const mapping = os.map(larger * @sizeOf(usize)) orelse return false;
        // SAFETY: `mapping` is exactly `larger` slots long, exclusively ours, and handed over
        // by the OS filled with zeros, so every slot is initialised, and `EMPTY`.
        // ALIGN: a mapping is `PAGE_SIZE`-aligned, more than `usize` needs.
        const new: [*]usize = @ptrCast(@alignCast(mapping));
        if (self.slots) |old| {
            // INDEX: `old` has `capacity` slots (the type's invariants).
            for (old[0..capacity]) |number| {
                // INDEX: `new` has `larger` slots, a power of two, and receives at most
                // `capacity / 2` entries; `find` returns one of its slots.
                if (number != EMPTY) new[find(new, larger, number)] = number;
            }
            // SAFETY: `old` is the mapping of `capacity` slots this set made, and nothing
            // refers to it once `slots` is replaced below.
            os.unmap(@ptrCast(old), capacity * @sizeOf(usize));
        }
        self.slots = new;
        self.capacity = larger;
        return true;
    }

    /// Adds the page that starts at `address`, which must not be present. Needs a successful
    /// `reserve` since the last insertion.
    pub fn insert(self: *PageSet, address: usize) void {
        const number = pageNumber(address);
        std.debug.assert(address % os.PAGE_SIZE == 0 and number != EMPTY);
        std.debug.assert(2 * (self.len + 1) <= self.capacity);
        // `assert` evaluates its argument in every build (`docs/errata/README.md` E13).
        if (std.debug.runtime_safety) std.debug.assert(!self.contains(address));
        const slots = self.slots orelse return;
        // INDEX: `find` returns a slot of the table.
        slots[find(slots, self.capacity, number)] = number;
        self.len += 1;
    }

    /// Removes the page that starts at `address`, which must be present.
    pub fn remove(self: *PageSet, address: usize) void {
        // `assert` evaluates its argument in every build (`docs/errata/README.md` E13).
        if (std.debug.runtime_safety) std.debug.assert(self.contains(address));
        const slots = self.slots orelse return;
        const capacity = self.capacity;
        var hole = find(slots, capacity, pageNumber(address));
        var i = hole;
        // EXPLICIT: shifts back each later entry that the hole would cut off from its home;
        // the state is `hole`, the slot to fill, and `i`, the entry looked at.
        while (true) {
            i = (i + 1) & (capacity - 1);
            // INDEX: `i < capacity`, by the mask.
            const number = slots[i];
            if (number == EMPTY) break;
            // The entry may move to the hole only if its home is not between the two, that is
            // if it stands at least as far from its home as from the hole.
            const displacement = (i -% homeSlot(number, capacity)) & (capacity - 1);
            const gap = (i -% hole) & (capacity - 1);
            if (displacement >= gap) {
                // INDEX: `hole` is a slot of the table: `find`'s result, or an earlier `i`.
                slots[hole] = number;
                hole = i;
            }
        }
        // INDEX: as above.
        slots[hole] = EMPTY;
        self.len -= 1;
    }

    /// Whether the set holds no page.
    pub fn isEmpty(self: *const PageSet) bool {
        return self.len == 0;
    }

    /// Empties the set and returns its table to the OS.
    pub fn release(self: *PageSet) void {
        if (self.slots) |slots| {
            // SAFETY: `slots` is the mapping of `capacity` slots this set made, and the set
            // forgets it just below.
            os.unmap(@ptrCast(slots), self.capacity * @sizeOf(usize));
        }
        self.* = .{};
    }
};

const testing = std.testing;
const VintageRand = @import("rand.zig").VintageRand;

/// The address of page number `number`. Nothing is mapped there: the set never reads it.
fn addressOf(number: usize) usize {
    return number * os.PAGE_SIZE;
}

fn add(set: *PageSet, number: usize) !void {
    try testing.expect(set.reserve());
    set.insert(addressOf(number));
}

/// The first page numbers whose home, in the first table, is one of its last four or first
/// four slots: their runs collide, and go around the end.
fn colliding(comptime count: usize) [count]usize {
    var found: [count]usize = undefined;
    var len: usize = 0;
    var number: usize = 1;
    while (len < count) : (number += 1) {
        if ((homeSlot(number, FIRST_CAPACITY) + 4) % FIRST_CAPACITY < 8) {
            found[len] = number;
            len += 1;
        }
    }
    return found;
}

/// Every slot of the table, folded into one number that depends on each one's place.
/// `pages.rs` expects the same numbers for the same operations.
fn fingerprint(set: *const PageSet) u64 {
    var sum: u64 = 0;
    for (set.slots.?[0..set.capacity]) |number| sum = sum *% 31 +% number;
    return sum;
}

test "an empty page set contains nothing and has mapped nothing" {
    const before = os.test_vm.liveMappings();
    var set: PageSet = .{};
    try testing.expect(!set.contains(0) and !set.contains(addressOf(1)) and set.isEmpty());
    set.release();
    try testing.expectEqual(before, os.test_vm.liveMappings());
}

test "a page is found from every address in it and from no other" {
    var set: PageSet = .{};
    defer set.release();
    try add(&set, 7);
    try testing.expect(set.contains(addressOf(7)) and set.contains(addressOf(8) - 1));
    try testing.expect(!set.contains(addressOf(7) - 1) and !set.contains(addressOf(8)));
    // Below `PAGE_SIZE` the page number is the mark of an empty slot.
    try testing.expect(!set.contains(0) and !set.contains(os.PAGE_SIZE - 1));
    set.remove(addressOf(7));
    try testing.expect(!set.contains(addressOf(7)) and set.isEmpty());
}

test "the page set agrees with a plain set on colliding pages" {
    var set: PageSet = .{};
    defer set.release();
    const pool = colliding(48);
    var plain = [1]bool{false} ** pool.len;
    var plain_len: usize = 0;
    var rand = VintageRand.init(6);
    for (0..20_000) |_| {
        const pick = rand.indexIn(pool.len);
        if (plain[pick]) {
            set.remove(addressOf(pool[pick]));
            plain_len -= 1;
        } else {
            try add(&set, pool[pick]);
            plain_len += 1;
        }
        plain[pick] = !plain[pick];
        for (pool, plain) |other, present| {
            try testing.expectEqual(present, set.contains(addressOf(other)));
        }
        try testing.expectEqual(plain_len, set.len);
    }
}

test "the page set keeps every page through two doublings" {
    const before = os.test_vm.liveMappings();
    var set: PageSet = .{};
    const count = FIRST_CAPACITY + 1;
    for (1..count + 1) |number| try add(&set, number);
    try testing.expectEqual(4 * FIRST_CAPACITY, set.capacity);
    try testing.expectEqual(before + 1, os.test_vm.liveMappings()); // one table at a time
    var odd: usize = 1;
    while (odd <= count) : (odd += 2) set.remove(addressOf(odd));
    for (1..count + 1) |number| {
        try testing.expectEqual(number % 2 == 0, set.contains(addressOf(number)));
    }
    set.release();
    try testing.expect(set.isEmpty() and !set.contains(addressOf(2)));
    try testing.expectEqual(before, os.test_vm.liveMappings());
}

test "a refused page table changes nothing" {
    defer os.test_vm.clearFailure();
    var set: PageSet = .{};
    defer set.release();
    os.test_vm.failMapAfter(0);
    try testing.expect(!set.reserve()); // the first table is refused
    os.test_vm.clearFailure();
    for (1..FIRST_CAPACITY / 2 + 1) |number| try add(&set, number);
    os.test_vm.failMapAfter(0);
    try testing.expect(!set.reserve()); // the doubling is refused
    for (1..FIRST_CAPACITY / 2 + 1) |number| try testing.expect(set.contains(addressOf(number)));
    // A page leaves, and there is room again without the OS.
    set.remove(addressOf(1));
    try add(&set, FIRST_CAPACITY);
}

test "the page set places entries exactly as orisnik does" {
    if (@sizeOf(usize) != 8) return error.SkipZigTest;
    var set: PageSet = .{};
    defer set.release();
    const pool = colliding(40);
    for (pool) |number| try add(&set, number);
    try testing.expectEqual(@as(u64, 17_002_937_411_820_365_682), fingerprint(&set));
    var i: usize = 0;
    while (i < pool.len) : (i += 3) set.remove(addressOf(pool[i]));
    try testing.expectEqual(@as(u64, 16_991_290_749_035_367_953), fingerprint(&set));
    for (1..FIRST_CAPACITY / 2 + 1) |number| {
        if (!set.contains(addressOf(number))) try add(&set, number);
    }
    try testing.expectEqual(2 * FIRST_CAPACITY, set.capacity);
    try testing.expectEqual(@as(u64, 16_777_837_842_429_443_544), fingerprint(&set));
}
