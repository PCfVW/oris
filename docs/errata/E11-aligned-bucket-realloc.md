# E11: an aligned realloc that moves between buckets loses its alignment

**Status:** fixed, in [Unreleased] (v0.4.0). Found 2026-12-21, while writing the design note
for the Lean proofs' memory-management tier, by checking which callers reach
`Tree::realloc_aligned` and what each assumes. The 2007 reference has the bug, and both ports
reproduced it up to v0.3.2. They now move through the aligned bucket, and the trace oracle
carries the same fix as a patch of its own (see [The fix](#the-fix)).

Register entry:
[E11](README.md#e11--an-aligned-realloc-that-moves-between-buckets-loses-its-alignment).

## In one paragraph

`realloc_aligned(p, size, alignment)`, for a small `size` and an `alignment` from 16 to 256, keeps
the block on the bucket path. If the block no longer fits its slot, it moves to the bucket of
`size` alone, rounded up to 8 bytes, not to the bucket of `size` rounded up to `alignment`, which
is what `alloc_aligned` uses. Slots in a bucket sit at multiples of the element size from a
64 KiB-aligned page base, so when the element size is not a multiple of `alignment`, some of the
slots, often most, are misaligned. The returned pointer may then be only 8-byte aligned.
Nothing reports it.

## The smallest reproducer

These reproducers show the defect on the unpatched 2007 source and on Oris up to v0.3.2; on the
fixed ports their assertions fail, because the result is aligned.

Rust, through the allocator's own API:

```rust
use orisnik::Orisnik;

fn main() {
    let oris = Orisnik::new();
    let _other = oris.alloc(24).unwrap(); // takes slot 0 of the 24-byte bucket
    let p = oris.alloc_aligned(16, 16).unwrap(); // a 16-byte slot: aligned
    let q = unsafe { oris.realloc_aligned(Some(p), 24, 16) }.unwrap();
    assert_eq!(q.as_ptr() as usize % 16, 8); // slot 1 of the 24-byte bucket
}
```

`p` sits in the 16-byte bucket and is aligned. Growing it to 24 bytes moves it to the 24-byte
bucket, whose slot 0 is taken, so it lands in slot 1, at `base + 24`: 8 modulo 16.

The same through `GlobalAlloc`, as any Rust program using `orisnik` as its global allocator
would do it:

```rust
use std::alloc::{GlobalAlloc, Layout};

let oris = orisnik::Orisnik::new();
let layout = Layout::from_size_align(16, 16).unwrap();
unsafe {
    let _other = GlobalAlloc::alloc(&oris, Layout::from_size_align(24, 8).unwrap());
    let p = GlobalAlloc::alloc(&oris, layout);
    let q = GlobalAlloc::realloc(&oris, p, layout, 24); // new layout (24, 16)
    assert_eq!(q as usize % 16, 8);
}
```

(`GlobalAlloc::alloc(&oris, …)` rather than `oris.alloc(…)`: `Orisnik`'s own `alloc(usize)`
would take the method call.)

The C ABI reaches it the same way: `oris_realloc_aligned(handle, p, 24, 16)`
([`include/oris.h`](../../include/oris.h)).

In Zig, the allocator's own API gives the same result
(`reallocAligned(p, 24, 16)` returns 8 modulo 16). Through `std.mem.Allocator` the bug is caught
in a safe build: `remap` of a 16-aligned `[]u8` from 16 to 24 bytes goes through
`Orisnitsa.reallocAligned`, and the standard library's own `@alignCast` on the result panics
with `incorrect alignment`. In `ReleaseFast` that check is off, and the misaligned slice goes
through unnoticed.

The 2007 reference does the same. These lines, compiled with MSVC against `Cpp/hpha.h` and
`Cpp/hpha.cpp`, unmodified, print `p % 16 = 0, q % 16 = 8`, in a release build (asserts on)
and in a debug-allocator build (`/D_DEBUG /MTd`) alike:

```cpp
allocator* a = new allocator();
void* other = a->alloc(24);
void* p = a->alloc(16, 16);
void* q = a->realloc(p, 24, 16);
```

## Root cause

HPHA's `realloc(void* ptr, size_t size, size_t alignment)` (`hpha.h`, in `class allocator`)
takes four branches. A pointer not aligned to `alignment` is moved with
`alloc(size, alignment)`, copy and free, which is correct. A tree pointer goes to
`tree_realloc_aligned`, which is correct. A bucket pointer whose new request is too large for
the buckets goes to `tree_alloc_aligned`, which is correct (bar E5). The remaining branch is
the bug: a bucket pointer, already aligned, with a small `size` and `alignment ≤ 256`:

```cpp
if (is_small_allocation(size) && alignment <= MAX_SMALL_ALLOCATION) {
    void* newPtr = bucket_realloc(ptr, size + MEMORY_GUARD_SIZE);
    ...
```

`bucket_realloc` is the *unaligned* realloc. If the new size fits the current slot, it returns
`ptr` unchanged, which is aligned because the branch checked. Otherwise it allocates with
`bucket_alloc(size)`, that is from the bucket `bucket_spacing_function(size)`, and the alignment
is gone. The aligned allocation, `alloc(size_t, size_t)`, picks its bucket by
`bucket_spacing_function(round_up(size + MEMORY_GUARD_SIZE, alignment))` instead.

Up to v0.3.2, both ports ported this branch faithfully:

- `orisnik`: `Orisnik::realloc_aligned` ([`Rust/src/orisnik.rs`](../../Rust/src/orisnik.rs))
  called `bucket_realloc`, which called `Buckets::realloc` (`bucket.rs`), which moved with
  `Buckets::alloc`;
- `orisnitsa`: `Orisnitsa.reallocAligned` ([`Zig/src/orisnitsa.zig`](../../Zig/src/orisnitsa.zig))
  called `bucketRealloc`, likewise.

## Who was affected

Every user of HPHA's aligned realloc, and of Oris up to v0.3.2, on the inputs below.

A move happens only when the block grows past its slot. The result is misaligned only when the
new bucket's element size is not a multiple of `alignment`, and then only in some slots. So:

The bucket is chosen by the inflated size, `size + guard`, where the guard is 0 in a normal
build and 16 bytes under the debug allocator (`orisnik`'s `debug-allocator` feature, `orisnitsa`'s
`.debug = true`, HPHA's `DEBUG_ALLOCATOR`). So:

- **Not affected, in a normal build:** requests whose size is a multiple of the alignment. Every
  typed Rust allocation is one (a `Layout` from `Layout::new::<T>()` or `Layout::array::<T>(n)`
  has a size that is a multiple of its alignment), so `Vec<T>`, `Box<T>` and the like never see
  it there.
- **Affected, in a normal build:** a size that is not a multiple of the alignment, with an
  alignment from 16 to 256: `Layout::from_size_align(24, 16)`, a C caller of
  `oris_realloc_aligned`, a Zig `[]u8` with an explicit alignment that is `remap`ped, or the
  nightly `Allocator` trait's `grow` with such a layout.
- **Also affected, under the debug allocator:** sizes that are multiples of an alignment of 32 to
  256, because the 16-byte guard makes the inflated size not a multiple of it. With
  `debug-allocator`, after `alloc(64)` and `p = alloc_aligned(32, 32)`,
  `realloc_aligned(p, 64, 32)` moves to the 80-byte bucket and returns 16 modulo 32; a
  `Vec<T>` of a `#[repr(align(32))]` type growing from one element to two can do the same.
  Alignment 16 stays safe there, since the guard is a multiple of 16.

A probe in a normal build, over alignments 16 to 256 and sizes 8 to 256, with buckets partly
filled, misaligned 5,707 of 35,840 aligned reallocs. None of them was misaligned when both the
old and the new size were multiples of the alignment.

## The fix

Move through the aligned bucket: when the request no longer fits the slot, allocate from
`bucket_spacing_function(round_up(size + guard, alignment))`, as `alloc_aligned` does
(`bucket_alloc_aligned` / `bucketAllocAligned`), copy, and free. When it still fits, stay in
place, as before. The current slot is aligned, since the branch checked.

The fix is **trace-visible**, so it could not ship as a port-only change. The trace corpus
(`examples/traces/`) contains four bucket-to-bucket aligned moves, all with a size that is not a
multiple of the alignment. For two of them the fix picks a different bucket:

| Record | Operation | Bucket before the fix | Bucket with the fix |
|---|---|---|---|
| `synthetic-mixed.record` | `#2689 realloc_aligned h272 157 64` | 19 (160 bytes) | 23 (192 bytes) |
| `synthetic-realloc.record` | `#976 realloc_aligned h159 177 16` | 22 (184 bytes) | 23 (192 bytes) |

Both happened to land on an aligned slot; before the fix, none of the corpus's 311 aligned reallocs
with an alignment above 8 returned a misaligned pointer, which is why the trace gate never saw the
bug. With the fix, these two operations, and every transition after them, change.

Two ways forward were weighed:

1. **Patch the oracle.** Apply the same fix to the oracle's scratch copy of HPHA (the reference
   files themselves are never modified), regenerate every record from the patched oracle, and
   record the departure here and in `Cpp/NOTICE.md`. The trace gate then checks the fixed
   behaviour.
2. **Constrain the grammar.** Add a semantic constraint to
   [`examples/traces/GRAMMAR.md`](../../examples/traces/GRAMMAR.md) §1.3 that refuses a
   bucket-branch `realloc_aligned` whose size is not a multiple of its alignment, as C4 to C8
   do for E1 to E7, and regenerate the corpus without it. The trace gate then never exercises
   the branch where the ports and the reference differ.

Option 1 was chosen: HPHA's behaviour on this branch is defined, only wrong, so excluding it
would leave the one branch the fix changes outside the gate. The fix is
[`Cpp/oracle/errata/E11.patch`](../../Cpp/oracle/errata/E11.patch), applied after
`letopis.patch`; [Plan](#plan) has the details.

Under [`ROADMAP.md`](../../ROADMAP.md#fidelity-fixes-are-patches)'s versioning policy, the fix
changes the bucket of requests that already returned a correct, aligned pointer (the two corpus
moves above are examples), so it is not a patch-level fidelity fix.

## What Lean shows

[`Lean/Oris/Arith.lean`](../../Lean/Oris/Arith.lean), section *The aligned bucket path, and
ERRATA E11*, proves four theorems about the arithmetic of both paths, kernel-checked like the
rest of `Lean/`:

- `bucketSlot_aligned`: on a 64 KiB-aligned page, slot `j` of a bucket with element size `e` is
  aligned to `2^k ≤ 64 KiB` whenever `e` is a multiple of `2^k`.
- `alignedBucket_spec`: for every inflated size `x` in `[1, 256]` and every alignment
  `2^k ≤ 256`, the bucket `alloc_aligned` picks is one of the 32, its element size holds `x`,
  and that element size is a multiple of the alignment.
- `alignedBucket_slots_aligned`: the two together. Every slot of every page of the bucket
  `alloc_aligned` picks is aligned. This is also the arithmetic E11's fix relies on, since the
  fix moves through that same bucket.
- `plainBucket_misaligned`: the defect. The bucket the plain path picks for a 24-byte request
  has element size 24, or 40 under the debug allocator's 16-byte guard, and every odd slot of
  every page of it is at 8 modulo 16, so misaligned for every alignment of 16 or more.

What the theorems do not cover is the pointer code: that `Buckets::realloc_direct` really allocates
from the bucket the arithmetic names (through `Buckets::alloc_direct`), or that slots are really
laid out at `base + j * elem_size`. They are statements about the size and layout arithmetic, which
is where the bug is; tying them to the bucket pages' pointer code is the job of the
memory-management tier, which is still to be written.

The theorems did not find this bug. Lean's role here is narrower: it states precisely which
inputs go wrong, and proves that the bucket the fix moves to is aligned in every slot for every
size and alignment, not just for the ones a probe tried.

## Plan

**Status:** Done (2026-12-21, PR #39); see [As implemented](#as-implemented). Decision: option 1
of [The fix](#the-fix). Both ports are fixed, and the oracle carries the same fix as a separate
patch, so the trace gate checks the fixed behaviour on all three. The fix ships in the next
minor release, v0.4.0.

**Design.** In all three implementations the bucket branch of `realloc_aligned` becomes: if the
inflated size `x = clamp_small_allocation(size) + guard` fits the current slot, return `ptr`,
which is aligned because the branch checked. Otherwise allocate from
`bucket_spacing_function(round_up(x, alignment))`, copy, free the old slot, and update the debug
record as before. For `x <= 256` and `alignment <= 256`, `round_up(x, alignment) <= 256`, so the
index names one of the 32 buckets (`Oris.Arith.alignedBucket_spec`).

- `orisnik`: `Buckets::realloc(ptr, size)` is factored into `Buckets::realloc_direct(ptr, size,
  bi)`, which stays in place when the size fits and otherwise moves through `alloc_direct(bi)`.
  `realloc` keeps its behaviour by passing `bucket_spacing_function(size)`. A new
  `Orisnik::bucket_realloc_aligned(ptr, size, alignment)`, next to `bucket_realloc` and
  `bucket_alloc_aligned`, computes the aligned bucket, and `realloc_aligned` calls it.
- `orisnitsa`: the same, `Buckets.reallocDirect` and `bucketReallocAligned`.
- The oracle: `Cpp/oracle/errata/E11.patch`, applied to the scratch copy after `letopis.patch`,
  makes the same change in HPHA's branch. `build_trace_oracle.ps1` applies every
  `errata/E*.patch` in order, each checked with `git apply --check` first. `Cpp/hpha.h` and
  `Cpp/hpha.cpp` are not modified.
- Events: the move emits what `bucket_alloc_direct` and `bucket_free` already emit, at the sites
  `examples/traces/EVENTS.md` lists, so the event set does not change.

**Commits.**

1. `docs(errata): plan the E11 fix` (this section).
2. `fix: E11, aligned realloc moves through the aligned bucket`: both ports, `E11.patch` and the
   build script, every record regenerated from the patched oracle, port tests (the reproducer,
   an exhaustive loop over alignments and sizes with buckets partly filled, the debug-allocator
   case), and the code comments.
3. `test(traces): a handwritten trace for E11`, with its record from the oracle.
4. `docs: E11 fixed`: the register, this write-up, `Cpp/NOTICE.md`, `Cpp/oracle/README.md`,
   `docs/traces.md`, the CHANGELOG and the Lean documentation.
5. A consistency pass, after a fresh-eyes review.

**Verification.**

- Regenerated records differ only in `synthetic-mixed.record` and `synthetic-realloc.record`,
  first at `#2689` and `#976` respectively, plus the new trace's record.
- Both ports' gates (format, lints, tests in every feature lane and build mode, the corpus
  replay, targeted Miri for the Rust), the oracle's replay of the corpus, and the Lean build and
  audit.
- The reproducers above, rerun on the fixed ports and on the oracle's patched HPHA, return
  pointers aligned to the requested alignment.

**Not in this change:** the version bump (at release time); the comparison tools in
`Cpp/oracle/` other than `trace_replay.cpp`, which use HPHA unpatched and produce no records;
the corpus traces themselves, which do not change.

## As implemented

The plan held, commit for commit. What it did not spell out, and what was found on the way:

- **`Buckets::alloc` became test-only** in `orisnik`. Once `Buckets::realloc` reaches its bucket
  through `realloc_direct` and `alloc_direct`, nothing else calls it, as in HPHA, where
  `bucket_alloc` serves `bucket_realloc` alone. It stays as the tests' entry point;
  `orisnitsa`, which compiles lazily, keeps it unconditionally.
- **The build script applies patches with `core.autocrlf` off.** With it on, which is the Git
  default on Windows, `git apply` writes CRLF even outside a repository, and the next patch's
  LF context no longer matches.
- **Memory safety does not depend on the alignment being a power of two.** `round_up`'s mask
  clears at most the `alignment - 1` it added, so the rounded size is never below the inflated
  size; a rounded size past 256 gives an index past the last bucket, which panics rather than
  reading out of bounds. The contracts of `bucket_realloc_aligned` and `realloc_direct` say so,
  rather than requiring a power of two.
- **Records:** regenerated from the patched oracle, only `synthetic-mixed.record` and
  `synthetic-realloc.record` changed, first at `#2689` and `#976`. Both ports reproduce every
  record, and the new trace's.
- **Tests that fail without the fix:** with the call swapped back to the plain `bucket_realloc`,
  all three new tests fail in each port, and the new trace replayed on HPHA without `E11.patch`
  puts each of its four moves 8 bytes past a multiple of the alignment.
- **Review:** a fresh-eyes review found the trace counts stale after the new trace (13
  handwritten, 20 in all), and ten wording points in comments and these documents. All were
  applied.
