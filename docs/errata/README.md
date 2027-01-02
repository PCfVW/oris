# ERRATA — defects in the HPHA reference, and what each port does about them

The Oris ports are defined *relative to* the C++ in [`Cpp/`](../../Cpp/) (see
[`ROADMAP.md`](../../ROADMAP.md)'s cross-language invariant). That makes every place the
ports knowingly differ from it a fact worth recording once, in one place, rather than
leaving it distributed across code comments and release notes.

This file is that register. It covers six distinct situations, which are easy to
conflate and shouldn't be:

| | |
|---|---|
| **[A. Fixed](#a-defects-the-ports-fix)** | HPHA is wrong; the ports deliberately differ |
| **[B. Preserved](#b-defects-the-ports-preserve)** | HPHA is wrong; the ports reproduce it on purpose |
| **[C. Unreachable](#c-defects-unreachable-through-the-ports-surface)** | HPHA is wrong; no Oris configuration can reach it |
| **[D. Upstream's own](#d-upstreams-own-later-revisions)** | a later refactor by the author, after the source in `Cpp/` (see E9's correction) |
| **[E. Open](#e-open-defects)** | HPHA is wrong, the ports still reproduce it, at least in part, and a fix is planned |
| **[F. The ports' own](#f-defects-of-the-ports-alone)** | HPHA is right; one port, or both, was wrong, in a way worth recording |

Provenance and licensing live in [`Cpp/NOTICE.md`](../../Cpp/NOTICE.md); this file is only about
behaviour.

## Why this register exists

Two concrete reasons, beyond tidiness.

**The v0.3.0 trace-corpus gate needs it.** That gate replays every trace of the corpus
(`examples/traces/`) through the C++ oracle
([`Cpp/oracle/trace_replay.cpp`](../../Cpp/oracle/README.md)) and both ports, and asserts
the transition records match. Every entry in section A is a *potential* expected difference.
Each entry below therefore carries a **Trace-visible** verdict: whether the gate should
expect the oracle and the ports to disagree on a trace the C++ can execute without invoking
undefined behaviour. Without this list the gate either fires spuriously or gets weakened
until it stops catching anything.

In practice no entry needs an exception: the trace grammar's semantic constraints
([`examples/traces/GRAMMAR.md`](../../examples/traces/GRAMMAR.md) §1.3) refuse every input on
which this source is undefined — E1/E2 (C4), E3 (C6), E4 (C7), E5 (C8), E7 (C5) — so on any
trace a replayer accepts, the oracle and the ports must agree exactly, and the corpus's 20
traces do. E11 is the exception the other way: HPHA's behaviour there is defined, only wrong,
so the corpus keeps the branch, and the oracle carries the ports' fix as a patch of its own
(`Cpp/oracle/errata/`), so that the gate checks the fixed behaviour. It carries E6's too, though no
trace can set that defect up.

**The versioning policy depends on it.** [`ROADMAP.md`](../../ROADMAP.md#fidelity-fixes-are-patches)
lets a fidelity fix ship as a patch when two conditions hold — the reference decides, and
no previously-correct input changes. An entry here is where the evidence for those two
conditions is recorded, so a later reader can check the reasoning rather than trust it.

## Which reference governs

`hpha.h`/`hpha.cpp` in `Cpp/` are the 2007 source (see `Cpp/NOTICE.md`). A later
revision by the author exists, dated 2012-04-21, and it is **not** what `Cpp/`
carries. Diffed in full, the two revisions differ in exactly two places: the
`MULTITHREADED` build toggle (a configuration choice, recorded in `Cpp/NOTICE.md`) and the
`debug_replace` change recorded as **E9** below — the only *code* difference besides the
threading toggle (and, per E9's own correction, not an observable behavioural one). Anything ported from that
later revision must say so explicitly, entry by entry; the default reference is the
source in `Cpp/`.

---

## A. Defects the ports fix

### E1 — unchecked size arithmetic on the tree path

**HPHA:** every `tree_alloc*`/`tree_realloc*`/`tree_resize` opens with
`if (size < sizeof(free_node)) size = sizeof(free_node); size = round_up(size, sizeof(block_header));`,
and `round_up` is a bare mask —
`template<class T> inline T round_up(T x, size_t a) {return (x + (a-1)) & -(int)a;}`
(`hpha.h:117`). `tree_grow` then adds `3 * sizeof(block_header)` and rounds up to
`PAGE_SIZE`. None of it is checked.

**Why it is wrong:** `alloc(SIZE_MAX)` wraps to a normalized size of **zero**. The
allocator maps an arena, splits a zero-payload block out of it, marks it used, and
returns a pointer to a caller expecting `SIZE_MAX` bytes. The first write corrupts the
heap.

**Ports:** both reject any request above `tree::MAX_ALLOCATION` / `tree.MAX_ALLOCATION`
(≈ `usize::MAX − 64 KiB`, derived term-by-term from the headroom each rounding step
needs) before the arithmetic runs. `orisnik` `tree.rs`, `orisnitsa` `tree.zig`.

**Trace-visible:** **No.** The bound is above any allocation a real machine can serve,
and every request above it was already undefined upstream.

**Fixed in:** v0.1.1 (audit finding F1).

### E2 — `calloc`'s unchecked `count * size`

**HPHA:** `void* calloc(size_t count, size_t size) { void* p = alloc(count * size); if (p) memset(p, 0, count * size); return p; }`
(`hpha.h`). The product is computed twice, unchecked, and used for two different
purposes.

**Why it is wrong:** the pairing is what makes it fatal rather than merely wrong. The
wrapped product under-allocates, while the same wrapped value drives the `memset` — so
`calloc(2, SIZE_MAX)` acquires a few bytes and then zeroes exabytes across them. This is
not theoretical: reproduced as an immediate segfault in `orisnik`'s release build during
the 2026-08-29 audit.

**Ports:** `checked_mul` (`orisnik`) / `@mulWithOverflow` (`orisnitsa`); null on overflow.

**Trace-visible:** **No.** Same reasoning as E1.

**Fixed in:** v0.1.1 (audit finding F1, `calloc` half).

### E3 — `free(ptr, origSize)` with `origSize == 0` underflows the size-class index

**HPHA:** `allocator::free(void* ptr, size_t origSize)` (`hpha.h`) tests
`is_small_allocation(origSize)` — true for 0 — then calls
`bucket_free_direct(ptr, bucket_spacing_function(origSize + MEMORY_GUARD_SIZE))`.
`bucket_spacing_function(0)` is `((0 + 7) >> 3) - 1`, which underflows to `SIZE_MAX`.
The same applies to `free(ptr, origSize, oldAlignment)`.

**Why it is wrong:** the underflowed value indexes `mBuckets`, a 32-element array, with
no bounds check. No allocation can legitimately have an original size of 0 — `alloc(0)`
returns `NULL` — so this is a caller error, but HPHA turns it into an out-of-bounds
access rather than reporting it.

**Ports:** all three entry points route a zero `orig_size` through `free`'s
pointer-based dispatch, which re-derives bucket-vs-tree ownership from the pointer and
releases the block correctly regardless. Deliberately not an assert — see
`free_zero_orig_size` / `freeZeroOrigSize` for why.

Worth recording that the consequence was *not* symmetric before the fix: `orisnik` was
contained to a bounds-check panic by Rust's always-on slice check, while `orisnitsa`'s
`ReleaseFast` build has no such check and wrote out of bounds silently — in the build
users ship. A defect inherited identically by both ports can still differ in severity
between them.

**Trace-visible:** **No.** Undefined upstream.

**Fixed in:** v0.1.1 (audit finding F10).

### E4 — `free(ptr, origSize, 0)` computes `round_up(origSize, 0)`

**HPHA:** `allocator::free(void*, size_t, size_t)` computes
`bucket_spacing_function(round_up(origSize + MEMORY_GUARD_SIZE, oldAlignment))`
unconditionally. With `oldAlignment == 0`, `round_up`'s `(x + (a-1)) & -(int)a` becomes
`(v + SIZE_MAX) & 0`, which is 0 — and 0 then underflows `bucket_spacing_function`
exactly as in E3.

**Why it is wrong:** zero is an alignment HPHA *accepts* on the allocation side — its
own precondition is `assert((alignment & (alignment-1)) == 0)`, which passes for zero, so
`alloc(size, 0)` routes to the unaligned path and succeeds. The matching
`free(ptr, size, 0)` is therefore a call a caller can reasonably make, straight into
undefined behaviour. (v0.1.0 had *also* got the allocation side wrong, in the opposite
direction: it checked `is_power_of_two`, which rejects zero, and so aborted where HPHA
succeeds. Both halves were corrected in v0.1.1 — see the ports' `is_hpha_alignment` /
`isHphaAlignment`, which port HPHA's expression verbatim.)

**Ports:** map `old_alignment == 0` to `DEFAULT_ALIGNMENT`, which names exactly the
bucket `alloc(size, 0)` allocated from. Both ports carry a test pinning the two
expressions together across the whole `1..=MAX_SMALL_ALLOCATION` range, so the mapping is
verified rather than argued.

**Trace-visible:** **No.** Undefined upstream.

**Fixed in:** v0.1.1 (audit finding F5, downstream half).

### E5 — bucket→tree aligned realloc copies `elem_size` bytes unconditionally

**HPHA:** in `realloc(void* ptr, size_t size, size_t alignment)`'s bucket branch
(`hpha.h`), when the request cannot stay in a bucket:
`memcpy(newPtr, ptr, ptr_get_page(ptr)->elem_size() - MEMORY_GUARD_SIZE);`

**Why it is wrong:** sound in the branch's *common* case, where `size` is too large for
any bucket and so exceeds `elem_size`. But the branch is also reachable with a small
`size` and merely `alignment > MAX_SMALL_ALLOCATION` — and then `elem_size` (up to 256)
can exceed `size`, while `tree_alloc_aligned` only guarantees room for `size`. The copy
overruns the new block.

**Ports:** copy `min(elem_size, size)`.

**Trace-visible:** **No** for state transitions — it changes only which stale bytes past
the caller's requested size get copied, never a split, coalesce, or page spawn. It *is* a
memory-content difference, so a trace format that hashes payload bytes (rather than
transitions) would see it. The trace grammar excludes the input all the same (constraint
C8: a `realloc_aligned` above alignment 256 needs a size above 256): on the reference the
overrun can land on the next block's header, after which the oracle's own state — and so
its record — would be undefined.

**Fixed in:** v0.1.0.

### E11 — an aligned realloc that moves between buckets loses its alignment

**Status:** fixed (found 2026-12-21). Write-up, with the reproducers, the corpus impact, the fix
and the Lean theorems: [`E11-aligned-bucket-realloc.md`](E11-aligned-bucket-realloc.md).

**HPHA:** `realloc(void* ptr, size_t size, size_t alignment)` (`hpha.h`), for a bucket pointer
already aligned, a small `size` and `alignment <= MAX_SMALL_ALLOCATION`, calls the unaligned
`bucket_realloc(ptr, size + MEMORY_GUARD_SIZE)`. When the request no longer fits the slot,
`bucket_realloc` moves it to the bucket of the size alone, not to the bucket of the size rounded
up to `alignment`, which `alloc(size_t, size_t)` uses.

**Why it is wrong:** a bucket's slots are at multiples of its element size from a page-aligned
base, so when that element size is not a multiple of `alignment`, some slots are misaligned. The
call returns a pointer that may be only 8-byte aligned, and nothing reports it:
`realloc_aligned(p, 24, 16)` on a 16-byte block returns 8 modulo 16 once slot 0 of the
24-byte bucket is taken. Reproduced on the unmodified 2007 source (MSVC, release and
debug-allocator builds) and on both ports.

**Ports:** move through the bucket of `round_up(size + guard, alignment)`, as `alloc_aligned`
does (`Orisnik::bucket_realloc_aligned` / `bucketReallocAligned`, over
`Buckets::realloc_direct` / `Buckets.reallocDirect`); a request that still fits stays in place.
Up to v0.3.2 they reproduced the defect. A size that is a multiple of its alignment was never
affected in a normal build, so typed Rust allocations (`Vec<T>`, `Box<T>`) were safe there;
`Layout::from_size_align(24, 16)`, the C ABI's `oris_realloc_aligned` and Zig's `remap` of an
over-aligned `[]u8` were not. Under the debug allocator, whose 16-byte guard enters the bucket
choice, sizes that are multiples of an alignment of 32 or more were affected too.

**Trace-visible:** **Yes.** The fix changes the bucket of two operations of the corpus
(`#2689` of `synthetic-mixed` and `#976` of `synthetic-realloc`). The oracle carries the same fix,
[`Cpp/oracle/errata/E11.patch`](../../Cpp/oracle/errata/E11.patch), applied to its scratch copy
of HPHA after `letopis.patch`, and the records were regenerated from it, so the trace gate checks
the fixed behaviour on all three. `examples/traces/handwritten/realloc-aligned-bucket.trace`
covers the branch at every alignment it can misalign.

**Found by:** checking, for the Lean memory-layer design note, which callers reach
`Tree::realloc_aligned` and what each assumes.

**Code:** the comments in `Orisnik::realloc_aligned` / `Orisnitsa.reallocAligned`, on
`bucket_realloc_aligned` / `bucketReallocAligned` and on `Buckets::realloc_direct` /
`Buckets.reallocDirect`.

**Lean:** `Oris.Arith.plainBucket_misaligned` (the defect) and
`Oris.Arith.alignedBucket_slots_aligned` (the fix's bucket is aligned in every slot).

**Fixed in:** [Unreleased], for v0.4.0. Not a patch-level fidelity fix: the fix departs from
HPHA, and it changes the bucket of some requests that already returned an aligned pointer
([`ROADMAP.md`](../../ROADMAP.md#fidelity-fixes-are-patches)).

---

### E6 — `ptr_in_bucket` can report a false positive

**Status:** fixed, in [Unreleased] (PR #58), with the last read of E12. Preserved on purpose in every release
up to v0.3.2.

**HPHA:** `ptr_in_bucket` recovers a candidate `page` by rounding the pointer down to
`PAGE_SIZE`, reads a bucket index and marker out of whatever bytes sit there, and trusts
the marker check. For a non-bucket pointer those bytes are not a `page` at all. HPHA's
own comment acknowledges this, and its `#ifndef NDEBUG` build adds an exhaustive scan of
the candidate bucket's page list to catch disagreement.

**Why it is wrong:** the program can hold those bytes in its own large block, by accident or not.
Its `free`, `realloc`, `resize` or `size` then takes the bucket path, for a block of the tree.

**Why it was preserved until now:** the marker check *is* the dispatch mechanism of HPHA, and an entry
here said that replacing it would change how every call routes. It does not: an exact answer differs
only where HPHA's is wrong.

**Ports:** both keep the addresses of their bucket pages in a small hash table, `PageSet`, and look
the pointer's page up in it. Nothing in the page is read. The page keeps its marker, for HPHA's layout
and for the check of debug builds, which compares the table with every bucket's list of pages.
The alternatives, what they cost and the design are in
[`E6-exact-routing.md`](E6-exact-routing.md).

**When HPHA's answer is wrong (2027-01-02).** Found while writing the design note for the Lean proofs of the
small-allocation path, and by its review:

- *The program can cause it alone.* In an arena of several pages, the bytes read can lie inside a live
  block. A program that writes a page's marker at the right place in its own 200,000-byte block gets
  a `size` of 8 (measured on `orisnik` 0.3.2). For random data the chance is 32 in 2^48 per call.
- *One call can ask twice.* `realloc_aligned`, for a pointer that `alignment` does not divide, calls
  `size`, copies, then calls `free`. The copy can put the bytes in place between the two, and the
  `free` then takes the wrong path: the new block is written to, and the old one is never freed
  (measured, same version).
- *By hand, not proven:* a pointer in the last page of its arena is never mistaken, so a program
  whose requests, alignment included, stay at or below 65,488 bytes cannot meet this defect.
- *The read itself can be undefined behaviour in Rust*, when those bytes are not initialised: E12.

The first two are now tests of both ports, which fail on the old routing.

**In Lumberyard and O3DE:** the marker went from 32 to 64 bits, and O3DE fixed a related failure in
2022: [`lumberyard-o3de.md`](lumberyard-o3de.md).

**Trace-visible:** No. A trace says nothing of what the program writes in its blocks, and no record of
the corpus meets the defect. The oracle carries the fix all the same (`Cpp/oracle/errata/E6.patch`: a
search of the page lists), so that it follows the same rule as the ports.

**What a user can see:** one more mapping, of 64 KiB while small allocations take up to 256 MiB, and
doubling with them. It keeps the size of the peak until a purge leaves no bucket page. It is not in
`allocated()`, which counts what HPHA counts.

**Code:** `Rust/src/pages.rs`, `Zig/src/pages.zig`, `ptr_in_bucket` / `ptrInBucket`.

### E12 — bytes of a payload are read before anything initialises them

**Status:** fixed, in [Unreleased]: the first two places in PR #57, the third with E6 in PR #58. Found 2027-01-02. Present in
every release up to v0.3.2.

**HPHA:** three places read bytes that belonged, or still belong, to the program:

1. `block_header::link_after` (`hpha.h`), called by `split_block` and `shift_block`, makes a header
   in the middle of a block's payload: a free block's, or the program's own when a `realloc` shrinks
   it. Its `next(...)` calls `size(size_t)`, which computes `(mSizeAndFlags & 3) | size`: it keeps
   two flag bits of a header that was never written.
2. `tree_attach` casts a free block's payload to a `free_node` without constructing it. Its insertion
   (`node_base::attach_to` or `link`) assigns `mParent`, and `ptr_bits::operator=` keeps the low two
   bits of the old word.
3. `ptr_in_bucket` reads a page's index and marker where a tree block's payload may be (E6).

**Why it is wrong:** in Rust, reading an integer from uninitialised memory is undefined behaviour,
and the padding of a struct is uninitialised even after the struct is written. No wrong result has
been observed: the first read keeps bit 1 only, which nothing uses, since `set_unused` clears bit 0;
the bits the second one keeps are both set just after. But the compiler may assume that such a read
never happens, so nothing is guaranteed.

**Reproducer** (Miri, `-Zmiri-strict-provenance -Zmiri-tree-borrows`, as a test in a copy of
`orisnik` 0.3.2). "Filled" means with values of `#[repr(C)] struct Padded(u64, u8)`, whose last 7
bytes are padding; "filled, padding first", of `#[repr(C)] struct Lead(u8, u64)`, as the word read in a
tree node falls on the first half of a 16-byte value:

| Program | Result |
|---|---|
| `alloc(4096)`, fill, `free`, `alloc(992)` | undefined behaviour in `split_block` |
| `alloc(4096)`, fill, `free`, `alloc_aligned(4000, 64)` | undefined behaviour in `shift_block` |
| three blocks of 512 bytes with used blocks between them, the first filled, padding first; the three freed in turn | undefined behaviour in `attach_to` |
| the same, the second filled, padding first | undefined behaviour in `link_into_chain` |
| these two, filled with `Padded` | pass: the word read is a `u64` |
| `alloc(70000)`, fill, `size` | undefined behaviour in `ptr_in_bucket` |
| the first one, filled with initialised bytes | passes |

Not run on the 2007 source, nor on `orisnitsa`, which had the same reads, in `linkAfter` (through
`setSize`) and in `attachTo` and `linkIntoChain` (through `setParentPtr`).

**Ports:** both write the whole word of the new header or node (`init_next` and `init_parent` in
`orisnik`, `initNext` and `initParent` in `orisnitsa`), and no longer update it. The plan, the search
for other reads and the checks are in [`E12-uninitialised-reads.md`](E12-uninitialised-reads.md). The
third read was the routing itself. It is gone with E6's fix: the routing reads no byte of the page.

**Trace-visible:** **No.** No event, size or choice depends on the bits kept, and every record of the
corpus is unchanged. The oracle keeps HPHA's code for the first two; for the third it has `E6.patch`.

**Found by:** the first, writing `split_block` in Verus, for a comparison with the Lean proofs: Verus
refuses a read that is not proven initialised. The second, looking for others of the same kind before
fixing it, with random operations on uninitialised payloads under Miri. Neither the Lean model, whose
memory always holds a value, nor the Miri tests, which never wrote padding, could show it.

**Lean:** the model has no uninitialised memory, so it can state neither the defect nor its absence. It
can state something weaker: what a function leaves does not depend on what the new header or node held.
For `link_after` that is what the fix gives (`linkAfter_congr`): it is false of HPHA's, which keeps old
bits. For a tree node it was true before the fix (`attachTo_congr`, `linkIntoChain_congr`): HPHA reads
two old bits and then overwrites both. So these two theorems do not show that the tree's read is
gone; Miri does, on the runs it makes.

**Code:** `BlockHeader::init_next`, `NodeBase::init_parent`, `PageSet` and their tests, and the same in Zig.

**In Lumberyard and O3DE:** unchanged in both: [`lumberyard-o3de.md`](lumberyard-o3de.md).

### E10 — under `DEBUG_ALLOCATOR`, a sized `free` of a sub-minimum allocation asserts

**Status: withdrawn (2026-11-15) — see the correction note below: the defect this entry describes does not exist. HPHA's clamp accounts for the memory guard, and in a debug build it leaves `alloc(5)`'s size at 5. The ports' clamp did not, which is where the 8 came from; they now port HPHA's clamp exactly.**

**Superseded — see the correction below. What this entry claimed:** **HPHA:** `allocator::alloc(size_t size)` (`hpha.h`) clamps a small request up to
`MIN_ALLOCATION` (`size = clamp_small_allocation(size)`) *before* `debug_add(ptr, size,
…)`, so the debug record for `alloc(5)` holds size **8**. `free(void* ptr, size_t
origSize)` passes the caller's `origSize` — 5 — unclamped to `debug_remove(ptr, origSize)`,
whose `debug_record_map::remove(void* ptr, size_t size)` does `assert(size ==
record->size())`.

**Why it is wrong:** the call is exactly what the sized-free contract asks for (the size
the allocation was made with), yet the debug build's assertion fires: 5 ≠ 8. Any request
below `MIN_ALLOCATION` (1–7 bytes) followed by a sized free trips it. Release builds have
no such assert, so the same program runs cleanly there.

**Ports:** compare the caller's size the way the record holds it.

- A **bucket-path** record holds the *clamped* size, so the caller's size is clamped before
  the comparison: `free(p, 5)` of an `alloc(5)` passes.
- A **tree-path** record holds the *raw* size, because the tree path never clamps — an
  `alloc_aligned(5, 4096)` (sub-minimum size, alignment past `MAX_SMALL_ALLOCATION`) and a
  tree-path `realloc(p, 5)` both record 5. HPHA's raw compare is correct there; an
  unconditional clamp would *introduce* a false report, which is exactly what the ports'
  first version of this fix did until review caught it.
- A genuinely wrong size (`free(p, 64)` of an `alloc(100)`) is still detected on both. See `Orisnik::verify` / `Orisnitsa.verify` (the hooks'
detection step).

**Trace-visible:** **No.** The assertion sits on a debug-only path and changes no
allocator state; where HPHA's assert would have aborted, the ports continue.

**Fixed in:** v0.2.0.

**Correction (2026-11-15).** HPHA's `clamp_small_allocation` is guard-aware:

```cpp
static inline size_t clamp_small_allocation(size_t s) {
    return (s + MEMORY_GUARD_SIZE < MIN_ALLOCATION) ? MIN_ALLOCATION - MEMORY_GUARD_SIZE : s;
}
```

and `MEMORY_GUARD_SIZE` is 16 exactly when `DEBUG_ALLOCATOR` is defined (`hpha.h`, in
`class allocator`), 0 otherwise. So in the debug build, the only build that has the
assertion, the clamp leaves every small size alone (`s + 16 < 8` never holds): `alloc(5)`
records **5**, and `free(p, 5)` passes `assert(size == record->size())`. Without
`DEBUG_ALLOCATOR` the clamp is `max(s, 8)`, but there is no record to compare. The entry above
read HPHA through the ports' own clamp, which had dropped the guard term
(`size < MIN_ALLOCATION ? MIN_ALLOCATION : size`) and so recorded 8.

Checked by compiling `Cpp/`'s `hpha.h` and `hpha.cpp`, unmodified, with MSVC as a debug
build (`/D_DEBUG /MTd`, which defines `DEBUG_ALLOCATOR`; asserts on), on 2026-11-15:

| Program | Result |
|---|---|
| `alloc(5)` | recorded size 5 (`requested()` grows by 5 + 16 = 21) |
| `alloc(5)`, then `free(p, 5)` | passes the assertion |
| `alloc(5)`, then `free(p, 8)` | `Assertion failed: size == record->size()` (`hpha.cpp`, line 809) |
| `alloc(3)`, then `free(p, 3)`; `alloc(12)`, then `free(p, 12)` | pass |

**What the ports' clamp changed**, in debug-allocator builds only and for requests of 1 to 7
bytes: the record held 8 instead of the size asked for, and the guard bytes started at byte 8,
so an overrun into bytes `[size, 8)` went undetected, which HPHA detects. The bucket chosen
was the same (the guard alone fills the smallest class). The v0.2.0 "fix" above, comparing
the caller's size after the same clamp on the bucket path, compensated for the ports' own
divergence.

**Ports, since the correction (`[Unreleased]`):** `clamp_small_allocation` /
`clampSmallAllocation` port HPHA's guard-aware clamp exactly (with a saturating add, as
`is_small_allocation` has, because `realloc` clamps before it tests smallness); the debug
record holds the size asked for on both paths; and `verify` compares the caller's size raw, as
HPHA does. Release builds are unchanged (a guard of 0 makes the two clamps equal), and so is
the trace corpus, which the oracle and both replayers run without the debug allocator.


## B. Defects the ports preserve

### E7 — `resize(ptr, 0)` asserts rather than answering

**HPHA:** `allocator::resize` opens with `assert(size > 0)`.

**Why it is preserved:** unlike E3 and E4, this one is *guarded* upstream rather than
silently undefined — the assert is the documented contract, not an oversight. Both ports
reproduce it as a `debug_assert!` / `std.debug.assert`, elided in release, where the call
then returns the block's current size unchanged (a harmless answer). The
`std.mem.Allocator` vtable additionally declines a zero `new_len` before it can reach
this, so the assert is unreachable from that surface.

**Trace-visible:** No — preserved exactly.

---

## C. Defects unreachable through the ports' surface

### E8 — 32-bit `block_header` is size-correct but alignment-wrong

**HPHA:** `block_header` (`hpha.h:1075`) is padded to `DEFAULT_ALIGNMENT`
(`sizeof(double)`, 8) past `sizeof(block_header*) + sizeof(size_t)`:
`unsigned char _padding[DEFAULT_ALIGNMENT <= sizeof(block_header*) + sizeof(size_t) ? 0 : ...]`
(`hpha.h:1083`). On a 32-bit build both fields are 4-byte
aligned, so the *size* comes out right while the *alignment* does not — a latent gap in
the 2007 source itself.

**Why it is unreachable:** both ports are 64-bit only, enforced at compile time
(`const _: () = assert!(usize::BITS == 64)` / the `comptime` equivalent), and say so in
`INSTALL.md` and both READMEs. A 32-bit target fails to build rather than
mis-aligning.

**Trace-visible:** N/A.

---

## D. Upstream's own later revisions

### E9 — `debug_replace` loses a live allocation's record when a realloc fails

**Status: resolved in v0.2.0 (Phase 4) — see the correction note below: the defect this entry describes does not exist, and the ports carry HPHA's own `if (!newPtr) return;` guard in `debug_replace`.**

This is the one entry where the source in `Cpp/` is *behind* the author's own
later work, and it lands directly in the v0.2.0 debug-allocator milestone.

**This directory (2007)** has a single `debug_record_map::replace`:

```cpp
this->erase(record);
*record = debug_record(newPtr, size, source);   // unconditional
this->insert(record);
```

**The 2012-04-21 revision** splits it into `replace_begin`/`replace_end` and guards the
overwrite:

```cpp
// replace_end
if (ptr)                                        // <-- only if the alloc succeeded
    *dr = debug_record(ptr, size, source);
this->insert(dr);
```

**Superseded — see the correction below. Why the 2007 form was *thought* wrong:** two of `realloc`'s three debug call sites pass `newPtr`
straight into `debug_replace` with **no null check** —

```cpp
void* newPtr = bucket_realloc(ptr, size + MEMORY_GUARD_SIZE);
debug_replace(ptr, newPtr, size, DEBUG_SOURCE_BUCKETS);   // newPtr may be NULL
...
void* newPtr = tree_realloc(ptr, size + MEMORY_GUARD_SIZE);
debug_replace(ptr, newPtr, size, DEBUG_SOURCE_TREE);      // newPtr may be NULL
```

— and both `bucket_realloc` and `tree_realloc` return `NULL` on allocation failure. The
unconditional overwrite then stores a `NULL`-keyed record, destroying the record of the
**still-live original allocation**. The debug allocator's leak report and `check()` both
lose that block. (The third call site, the bucket→tree path, has its own
`if (!newPtr) return NULL;` earlier and is unaffected.)

The 2012 split also erases the record *before* the new allocation runs rather than after,
which is the structural reason the guard is expressible at all.

**Superseded — see the correction below. Recommendation originally made for v0.2.0:** port the **2012 `replace_begin`/`replace_end` form**, and
record that choice here and in `Cpp/NOTICE.md`. Adopting the 2007 form would mean knowingly
porting a defect the author had already fixed — and the failure mode (a lost record for a
live block) is precisely the thing v0.2.0's leak detection exists to catch.

**Trace-visible:** N/A — the debug subsystem changes no allocator state, and a failed realloc leaves the original block and its record untouched in both ports (`Orisnik::debug_replace`/`Orisnitsa.debugReplace`).

> **Correction (added while planning v0.2.0, 2026-09-28).** The analysis above is
> **wrong** — the described defect does not occur, because the "no null check" claim at
> the two quoted call sites doesn't hold up against the actual call chain. Re-read
> directly: `allocator::debug_replace` (`hpha.cpp:908-910`) is
>
> ```cpp
> void allocator::debug_replace(void* ptr, void* newPtr, size_t size, debug_source source) {
>     if (!newPtr)
>         return;
>     ...
> ```
>
> — one call frame **above** `debug_record_map::replace`, the function this entry's code
> excerpt quotes. `debug_record_map::replace`'s unconditional overwrite is therefore
> never reached with a NULL `newPtr` from either of the two "plain" `realloc` call
> sites: `debug_replace` itself no-ops first. And `bucket_realloc` (`hpha.cpp:256-267`)
> and `tree_realloc` (`hpha.cpp:522-587`, every branch, including the alloc-copy-free
> fallback at `:579-587`) never free or move the original block before their own new
> allocation has already succeeded — on failure both return `NULL` with `ptr` fully
> untouched. So on a failed realloc: `debug_replace` no-ops, and the **original**
> record — still keyed under the original, still-fully-live `ptr` — is left completely
> alone. That is correct behaviour, not a lost record.
>
> The 2012 `replace_begin`/`replace_end` split is still a perfectly reasonable shape
> (erase-before-realloc is arguably cleaner than erase-after), but it is not fixing a
> reachable defect in this source, and porting it is not required for v0.2.0's
> correctness. What **is** required, and what falls out of ordinary idiomatic Rust/Zig
> anyway (`Option<NonNull<u8>>`/`?[*]u8` matched before any record mutation): only
> retarget an allocation record when the new allocation actually succeeded. No
> `debug_replace`-shaped guard needs inventing — the type system already forces the
> check at the one call site that matters.

---

## E. Open defects

None today.

---

## F. Defects of the ports alone

### E13 — `orisnitsa` ran HPHA's debug scan in release builds

**Status:** fixed, in [Unreleased] (PR #58). Found 2027-01-02. Present in every release of `orisnitsa` up to
v0.3.2. `orisnik` never had it.

**HPHA:** correct. `ptr_in_bucket` checks its answer with a walk over the bucket's list of pages, inside
`#ifndef NDEBUG`.

**The port:** `ptrInBucket` wrote that check as `std.debug.assert(result == bucket.pages.contains(...))`.
In Zig, `assert` is an ordinary function: in `ReleaseFast` it checks nothing, but its argument is still
evaluated, unless the compiler can show that it has no effect. Here it did not. So each `free`,
`realloc`, `resize` and `querySize` of a small block walked the list of its bucket's pages, up to its
own, in the builds meant to be fast. In Rust, `debug_assert!` does not evaluate its argument in a
release build.

**Reproducer** (MEASURED 2027-01-02, `ReleaseFast`, Ryzen 9 5950X, Windows 11): allocate 400,000 blocks
of 64 bytes, which takes 391 pages, then free them in random order.

| | Time per `free` |
|---|---|
| v0.3.2 | 1,941 ns |
| v0.3.2 with the walk put behind `if (std.debug.runtime_safety)` | 10 ns |

No result was wrong, and no test could fail. With one page in the bucket the walk costs about half a
nanosecond, and on the `planner` and `parser` traces it is within the noise: that is why the
benchmarks of v0.3.0 did not show it.

**Ports:** the check is now inside `if (std.debug.runtime_safety)`. Every other `assert` of `orisnitsa`'s
default build was read: none calls anything that loops.

**Trace-visible:** No.

**Found by:** timing the fix of E6 on the Zig port before building on it. The new check walks all 32
lists, and made the same mistake visible: `querySize` went from 1.5 to 30 ns.

**Code:** `Buckets.ptrInBucket`, and the rule in `Zig/CONVENTIONS.md`, *`assert` and Safety Checks*.

### E14 — the predecessor of the tree's smallest element

**Status:** fixed, in [Unreleased] (PR #59). Found 2027-01-02. Present in every release of both ports, v0.1.0 to
v0.3.2. Full account: [its write-up](E14-tree-assertions.md).

**HPHA:** correct. `node_base::pred_or_succ` asserts that its climb never reaches the sentinel
(`assert(!xessor->nil())`), which forbids asking for the predecessor of the smallest element.

**The ports:** both lost the assertion, and documented that the sentinel may be returned. The call never
ends, or returns a node that is not a predecessor. Nothing in Oris makes it, so no program was
affected. It was one of 14 assertions of HPHA's tree that both ports had lost, of 18 (the write-up says
what the count leaves out).

**Reproducer** (MEASURED 2027-01-02 on `orisnik`, debug build, before the fix): insert 10 in an empty tree
and ask `pred_or_succ` for the element to its left. No answer after 10 s. With 10, 20 and 30 inserted in order,
it returns a node. `orisnitsa` has the same code; the call was not run there.

**Ports:** the 14 assertions are back where HPHA has them, in Rust's debug builds and in Zig's `Debug` and
`ReleaseSafe`. Rust's release builds and Zig's `ReleaseFast` do not change. No assertion fires in the tests, nor in the 20 traces.

**Trace-visible:** No.

**Found by:** a language model, given the Lean model and asked to write the Rust. It noted that the climb
does not stop at the sentinel. HPHA's assertion was then found by comparing with the source.

**Code:** `NodeBase::pred_or_succ`, `NodeBase.predOrSucc`.

**Lean:** `pred_of_smallest_diverges` (`Lean/Oris/RB/Heap/Search.lean`): on a tree of one node, no
number of steps is enough.

---

## How they were found

| Entry | Found by |
|---|---|
| E1, E2, E3, E4 | The audit of 2026-08-29 |
| E5 | The port itself (v0.1.0) |
| E6 | HPHA's own comment. When its answer is wrong, and the call that asks twice: the Lean design note for the small-allocation path, and its review |
| E10, withdrawn | Not a defect of HPHA. What was behind it was one of the ports, whose clamp had dropped a term; it was settled by compiling the 2007 source |
| E11 | Writing the Lean design note for the large-allocation path: asking which callers reach a function, and what each assumes |
| E12 | Writing the same code in Verus, to compare it with the Lean proofs; then, before the fix, a search for reads of the same kind under Miri |
| E13 | Timing the fix of E6 on the Zig port, before building on it |
| E14 | A language model, given the Lean model and asked to write the Rust |

No theorem found a defect by failing. Writing a model or a specification did: it makes one ask, of
each call, what it relies on. The theorems then say exactly which inputs go wrong, and that a fix
covers them all.

---

## Adding an entry

One entry per defect, in the section that matches what the ports actually do about it.
Each needs: what HPHA does (with the function named, so it survives line drift), why it
is wrong, what each port does instead, a **Trace-visible** verdict for the v0.3.0 gate,
and the release that changed it. Where the reasoning also lives in a code comment, name
the function that carries it — the code comment is the detailed argument, this file is
the index.

Entries from E11 on also carry:

- **Status:** open, fixed, preserved, unreachable or withdrawn, with the date it was found;
- **Found by:** how it came to light (an audit, a test, a proof, a user report);
- a **reproducer**, the smallest program that shows it, run on the reference and on both ports;
- **Code:** the comments that cite it. Every code comment in `Rust/` or `Zig/` that calls
  something an HPHA quirk, bug or deviation cites its entry, written `docs/errata/README.md` E<n>.
  The errata check in CI (`errata-ci.yml`) looks for those words, and refuses a comment that has
  them but no `E<n>`, or that cites a number this file has no heading for;
- **Lean:** the theorems that state it or its fix, when there are any.

An entry that needs more than a page (a reproducer, numbers, a fix with choices to make) gets its
own write-up next to this file, `E<n>-<short-name>.md`, and the entry here stays the summary.

A change that makes a port *better* than HPHA by some standard other than correctness is
not an entry here: it is a feature, and takes a minor version bump under
[`ROADMAP.md`](../../ROADMAP.md#fidelity-fixes-are-patches).
