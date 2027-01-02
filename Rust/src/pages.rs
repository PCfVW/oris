// SPDX-License-Identifier: MIT OR Apache-2.0
//! The set of bucket pages: how the allocator tells a small block from a large one.
//!
//! Given a pointer alone, HPHA's `ptr_in_bucket` reads an index and a marker at the end of the
//! pointer's page. In a large block those bytes belong to the program, so the answer can be
//! wrong, and the read can be one of uninitialised memory (`docs/errata/README.md` E6 and E12).
//! [`PageSet`] holds the address of every bucket page instead: the answer is exact, and no byte
//! of the page is read. HPHA has nothing like it; `docs/errata/E6-exact-routing.md` has the
//! design, the alternatives and their cost.
//!
//! # Structure
//! An open-addressed hash table of page numbers (address divided by `PAGE_SIZE`) in an OS
//! mapping of its own, with linear probing. It is never more than half full, so every probe
//! ends at an empty slot. A removal shifts later entries back rather than leaving a mark, so
//! the cost of a lookup depends on the pages present, not on those that came and went.
//!
//! The same structure as `orisnitsa`'s `pages.zig`, hash included. The position of an entry
//! depends on addresses, but no answer does, so no state transition does either.

use crate::os;
use core::cell::Cell;
use core::ptr::NonNull;

/// A slot that holds no page. Page number 0 would be the first 64 KiB of the address space,
/// which no system here maps.
const EMPTY: usize = 0;

/// Slots of the first table: one `PAGE_SIZE` mapping, room for 4096 pages (256 MiB of small
/// allocations) on a 64-bit target.
const FIRST_CAPACITY: usize = os::PAGE_SIZE / size_of::<usize>();

/// An exact set of `PAGE_SIZE`-aligned addresses.
///
/// # Invariants
/// - `slots` is `None` exactly when `capacity` is 0. Otherwise it points at `capacity` live,
///   initialised slots, in one mapping this set owns.
/// - `capacity` is 0 or a power of two, and `2 * len <= capacity`.
/// - Each page number present is in exactly one slot, and no slot between its home
///   ([`home_slot`]) and that one, going up and around, is [`EMPTY`].
pub(crate) struct PageSet {
    /// The table; `None` until the first page is added, and after [`PageSet::release`].
    slots: Cell<Option<NonNull<usize>>>,
    /// Number of slots: 0, or a power of two.
    capacity: Cell<usize>,
    /// Number of pages present.
    len: Cell<usize>,
}

/// The number of the page that holds `address`.
const fn page_number(address: usize) -> usize {
    address / os::PAGE_SIZE
}

/// Where the search for `number` starts, in a table of `capacity` slots (a power of two).
const fn home_slot(number: usize, capacity: usize) -> usize {
    // CAST: usize -> u64, lossless on every supported target (at most 64 bits); `From` is
    // not available in a `const fn`.
    #[allow(clippy::as_conversions)]
    let product = (number as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    // CAST: u64 -> usize, a value below 2^32 after the shift.
    #[allow(clippy::as_conversions, clippy::cast_possible_truncation)]
    let hash = (product >> 32) as usize;
    hash & (capacity - 1)
}

/// Reads slot `i`.
///
/// # Safety
/// `slots` must point at more than `i` live, initialised slots.
unsafe fn load(slots: NonNull<usize>, i: usize) -> usize {
    // SAFETY: slot `i` is inside the mapping (this function's contract).
    let slot = unsafe { slots.add(i) };
    // SAFETY: `slot` is live and initialised (this function's contract).
    unsafe { slot.read() }
}

/// Writes slot `i`.
///
/// # Safety
/// `slots` must point at more than `i` live slots.
unsafe fn store(slots: NonNull<usize>, i: usize, number: usize) {
    // SAFETY: slot `i` is inside the mapping (this function's contract).
    let slot = unsafe { slots.add(i) };
    // SAFETY: `slot` is live (this function's contract).
    unsafe { slot.write(number) };
}

/// The slot that holds `number`, or the empty slot where the search for it ends.
///
/// # Safety
/// `slots` must point at `capacity` live, initialised slots, `capacity` a power of two, at
/// least one of them [`EMPTY`].
unsafe fn find(slots: NonNull<usize>, capacity: usize, number: usize) -> usize {
    let mut i = home_slot(number, capacity);
    // EXPLICIT: a probe loop; `i` is the state, and the search ends at the first match or
    // empty slot, one of which exists (this function's contract).
    loop {
        // SAFETY: `i < capacity`, by the mask in `home_slot` and below.
        let found = unsafe { load(slots, i) };
        if found == number || found == EMPTY {
            return i;
        }
        i = (i + 1) & (capacity - 1);
    }
}

impl PageSet {
    /// An empty set, which has mapped nothing.
    #[must_use]
    pub(crate) const fn new() -> Self {
        Self {
            slots: Cell::new(None),
            capacity: Cell::new(0),
            len: Cell::new(0),
        }
    }

    /// Whether the page that holds `address` is in the set. Reads only the table.
    ///
    /// The search of [`find`], written out: this is the hot path, and it needs what the slot
    /// holds, not where it is. Reading it again through [`find`]'s index was measurably slower
    /// in `orisnitsa`.
    #[inline]
    #[must_use]
    pub(crate) fn contains(&self, address: usize) -> bool {
        let Some(slots) = self.slots.get() else {
            return false;
        };
        let (number, capacity) = (page_number(address), self.capacity.get());
        let mut i = home_slot(number, capacity);
        // EXPLICIT: a probe loop, as in `find`; `i` is the state, and the type's invariants
        // give the empty slot that ends it.
        loop {
            // SAFETY: `slots` has `capacity` initialised slots (the type's invariants), and
            // `i < capacity`, by the mask in `home_slot` and below.
            let found = unsafe { load(slots, i) };
            if found == number {
                // Page number 0 is never in the set: it is the mark of an empty slot.
                return number != EMPTY;
            }
            if found == EMPTY {
                return false;
            }
            i = (i + 1) & (capacity - 1);
        }
    }

    /// Makes room for one more page. Returns `false`, with the set unchanged, if that takes
    /// a larger table and the OS refuses it.
    #[must_use]
    pub(crate) fn reserve(&self) -> bool {
        let capacity = self.capacity.get();
        if 2 * (self.len.get() + 1) <= capacity {
            return true;
        }
        let larger = if capacity == 0 {
            FIRST_CAPACITY
        } else {
            2 * capacity
        };
        let Some(mapping) = os::map(larger * size_of::<usize>()) else {
            return false;
        };
        // ALIGN: a mapping is `PAGE_SIZE`-aligned, more than `usize` needs. The OS hands it
        // over filled with zeros, so every slot is initialised, and `EMPTY`.
        let new = mapping.cast::<usize>();
        if let Some(old) = self.slots.get() {
            // EXPLICIT: moves every entry to its slot in the larger table; the state is the
            // new table, filled as the loop goes.
            for i in 0..capacity {
                // SAFETY: `i < capacity`, the number of slots of `old`.
                let number = unsafe { load(old, i) };
                if number != EMPTY {
                    // SAFETY: `new` has `larger` initialised slots, a power of two, and
                    // receives at most `capacity / 2` entries.
                    let to = unsafe { find(new, larger, number) };
                    // SAFETY: `find` returns a slot of `new`.
                    unsafe { store(new, to, number) };
                }
            }
            // SAFETY: `old` is the mapping of `capacity` slots this set made, and nothing
            // refers to it once `slots` is replaced below.
            unsafe { os::unmap(old.cast::<u8>(), capacity * size_of::<usize>()) };
        }
        self.slots.set(Some(new));
        self.capacity.set(larger);
        true
    }

    /// Adds the page that starts at `address`, which must not be present. Needs a successful
    /// [`PageSet::reserve`] since the last insertion.
    pub(crate) fn insert(&self, address: usize) {
        let number = page_number(address);
        debug_assert!(address % os::PAGE_SIZE == 0 && number != EMPTY);
        debug_assert!(2 * (self.len.get() + 1) <= self.capacity.get());
        debug_assert!(!self.contains(address));
        let Some(slots) = self.slots.get() else {
            return;
        };
        // SAFETY: the type's invariants, as in `contains`.
        let i = unsafe { find(slots, self.capacity.get(), number) };
        // SAFETY: `find` returns a slot of the table.
        unsafe { store(slots, i, number) };
        self.len.set(self.len.get() + 1);
    }

    /// Removes the page that starts at `address`, which must be present.
    pub(crate) fn remove(&self, address: usize) {
        debug_assert!(self.contains(address));
        let Some(slots) = self.slots.get() else {
            return;
        };
        let capacity = self.capacity.get();
        // SAFETY: the type's invariants, as in `contains`.
        let mut hole = unsafe { find(slots, capacity, page_number(address)) };
        let mut i = hole;
        // EXPLICIT: shifts back each later entry that the hole would cut off from its home;
        // the state is `hole`, the slot to fill, and `i`, the entry looked at.
        loop {
            i = (i + 1) & (capacity - 1);
            // SAFETY: `i < capacity`, by the mask.
            let number = unsafe { load(slots, i) };
            if number == EMPTY {
                break;
            }
            // The entry may move to the hole only if its home is not between the two, that is
            // if it stands at least as far from its home as from the hole.
            let displacement = i.wrapping_sub(home_slot(number, capacity)) & (capacity - 1);
            let gap = i.wrapping_sub(hole) & (capacity - 1);
            if displacement >= gap {
                // SAFETY: `hole` is a slot of the table: `find`'s result, or an earlier `i`.
                unsafe { store(slots, hole, number) };
                hole = i;
            }
        }
        // SAFETY: as above.
        unsafe { store(slots, hole, EMPTY) };
        self.len.set(self.len.get() - 1);
    }

    /// Whether the set holds no page.
    #[must_use]
    pub(crate) fn is_empty(&self) -> bool {
        self.len.get() == 0
    }

    /// The mapping that holds the table, for a test that must return a leaked one itself.
    #[cfg(test)]
    pub(crate) fn table(&self) -> Option<(NonNull<u8>, usize)> {
        let slots = self.slots.get()?;
        Some((slots.cast::<u8>(), self.capacity.get() * size_of::<usize>()))
    }

    /// Empties the set and returns its table to the OS.
    pub(crate) fn release(&self) {
        if let Some(slots) = self.slots.take() {
            // SAFETY: `slots` is the mapping of `capacity` slots this set made, and the set
            // has just forgotten it.
            unsafe { os::unmap(slots.cast::<u8>(), self.capacity.get() * size_of::<usize>()) };
        }
        self.capacity.set(0);
        self.len.set(0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::os::test_vm;
    use crate::rand::VintageRand;
    use std::collections::HashSet;

    /// The address of page number `number`. Nothing is mapped there: the set never reads it.
    fn address(number: usize) -> usize {
        number * os::PAGE_SIZE
    }

    fn add(set: &PageSet, number: usize) {
        assert!(set.reserve(), "the OS refused the table");
        set.insert(address(number));
    }

    /// The first `count` page numbers whose home, in the first table, is one of its last four
    /// or first four slots: their runs collide, and go around the end.
    fn colliding(count: usize) -> Vec<usize> {
        (1..)
            .filter(|number| (home_slot(*number, FIRST_CAPACITY) + 4) % FIRST_CAPACITY < 8)
            .take(count)
            .collect()
    }

    /// Every slot of the table, folded into one number that depends on each one's place.
    /// `pages.zig` expects the same numbers for the same operations.
    fn fingerprint(set: &PageSet) -> u64 {
        let slots = set.slots.get().expect("the set has a table");
        (0..set.capacity.get()).fold(0_u64, |sum, i| {
            // SAFETY: `i < capacity`.
            let number = unsafe { load(slots, i) };
            let number = u64::try_from(number).expect("at most 64 bits");
            sum.wrapping_mul(31).wrapping_add(number)
        })
    }

    #[test]
    fn an_empty_set_contains_nothing_and_has_mapped_nothing() {
        let before = test_vm::live_mappings();
        let set = PageSet::new();
        assert!(!set.contains(0) && !set.contains(address(1)) && set.is_empty());
        set.release();
        assert_eq!(test_vm::live_mappings(), before);
    }

    #[test]
    fn a_page_is_found_from_every_address_in_it_and_from_no_other() {
        let set = PageSet::new();
        add(&set, 7);
        assert!(set.contains(address(7)) && set.contains(address(8) - 1));
        assert!(!set.contains(address(7) - 1) && !set.contains(address(8)));
        // Below `PAGE_SIZE` the page number is the mark of an empty slot.
        assert!(!set.contains(0) && !set.contains(os::PAGE_SIZE - 1));
        set.remove(address(7));
        assert!(!set.contains(address(7)) && set.is_empty());
        set.release();
    }

    #[test]
    fn agrees_with_a_plain_set_on_colliding_pages() {
        let set = PageSet::new();
        let mut plain = HashSet::new();
        // Miri runs fewer: looking for colliding numbers is most of its time.
        let (pages, operations) = if cfg!(miri) { (12, 300) } else { (48, 20_000) };
        let pool = colliding(pages);
        let mut rand = VintageRand::new(6);
        for _ in 0..operations {
            let pick = usize::try_from(rand.next()).expect("15 bits") % pool.len();
            let number = *pool.get(pick).expect("in range");
            if plain.remove(&number) {
                set.remove(address(number));
            } else {
                plain.insert(number);
                add(&set, number);
            }
            for other in &pool {
                assert_eq!(set.contains(address(*other)), plain.contains(other));
            }
            assert_eq!(set.len.get(), plain.len());
        }
        set.release();
    }

    #[test]
    fn keeps_every_page_through_two_doublings() {
        let before = test_vm::live_mappings();
        let set = PageSet::new();
        let count = FIRST_CAPACITY + 1;
        for number in 1..=count {
            add(&set, number);
        }
        assert_eq!(set.capacity.get(), 4 * FIRST_CAPACITY);
        assert_eq!(test_vm::live_mappings(), before + 1, "one table at a time");
        for number in (1..=count).step_by(2) {
            set.remove(address(number));
        }
        for number in 1..=count {
            assert_eq!(set.contains(address(number)), number % 2 == 0);
        }
        set.release();
        assert!(set.is_empty() && !set.contains(address(2)));
        assert_eq!(test_vm::live_mappings(), before);
    }

    #[test]
    fn a_refused_table_changes_nothing() {
        let set = PageSet::new();
        {
            let _oom = test_vm::fail_map_after(0);
            assert!(!set.reserve(), "the first table is refused");
        }
        for number in 1..=FIRST_CAPACITY / 2 {
            add(&set, number);
        }
        {
            let _oom = test_vm::fail_map_after(0);
            assert!(!set.reserve(), "the doubling is refused");
        }
        for number in 1..=FIRST_CAPACITY / 2 {
            assert!(set.contains(address(number)));
        }
        // A page leaves, and there is room again without the OS.
        set.remove(address(1));
        {
            let _oom = test_vm::fail_map_after(0);
            add(&set, FIRST_CAPACITY);
        }
        set.release();
    }

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn places_entries_exactly_as_orisnitsa_does() {
        let set = PageSet::new();
        let pool = colliding(40);
        for number in &pool {
            add(&set, *number);
        }
        assert_eq!(fingerprint(&set), 17_002_937_411_820_365_682);
        for number in pool.iter().step_by(3) {
            set.remove(address(*number));
        }
        assert_eq!(fingerprint(&set), 16_991_290_749_035_367_953);
        for number in 1..=FIRST_CAPACITY / 2 {
            if !set.contains(address(number)) {
                add(&set, number);
            }
        }
        assert_eq!(set.capacity.get(), 2 * FIRST_CAPACITY);
        assert_eq!(fingerprint(&set), 16_777_837_842_429_443_544);
        set.release();
    }
}
