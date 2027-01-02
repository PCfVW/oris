-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Tree

/-!
# The memory layer's model: `orisnik.rs`'s routing

Step 2b of the memory layer (`Lean/docs/memory-layer.md`, §10; decision 5). `Orisnik`'s public
functions send each call to the bucket path or to the tree. The corpus replay
(`Tools/MemReplay.lean`) calls them, so that each trace operation reaches the tree exactly when
`orisnik` sends it there; the routing lemma (decision 1, `Mem/Router.lean`) is about this code.
Every function below transcribes one public function of `Rust/src/orisnik.rs`, its tests in the
Rust's order, calling `Mem/Tree.lean`'s functions where the Rust calls `Tree`'s.

## The model

- **The default build.** Without `debug-allocator`, `MEMORY_GUARD_SIZE` is 0: `guard::inflate`
  returns its argument, `guard::deflate` too, and `bucket::is_small_allocation(size)` is
  `size <= MAX_SMALL_ALLOCATION` (its saturating addition adds 0). The wrappers `tree_alloc`,
  `tree_alloc_aligned`, `tree_realloc`, `tree_realloc_aligned` and `tree_resize` are then the
  `Tree` calls they wrap, and are not written out.
- **The bucket path is an input** (`Buckets`), as the OS is: whether a pointer lies in a bucket
  page (`Buckets::ptr_in_bucket`), and the bucket path's answer to the operation, a pointer
  (`bucket_alloc`, `bucket_alloc_aligned`, `bucket_realloc`, `bucket_realloc_aligned`) or a
  number (`bucket_resize`, a bucket page's element size). Every answering call of an operation
  takes the one answer of its kind: `realloc_aligned`'s misaligned path makes two, `alloc_aligned`
  (a pointer) and `size` (a number, the copy's length, unused where the copy is not modelled).
  The bucket path's frees and `Buckets::purge` change nothing here.

## Departures

- **The bucket path and `ptr_in_bucket` are inputs**, not computed: `ptr_in_bucket` looks the
  pointer's page up in the table of bucket pages (`pages.rs`; it reads nothing of the tree's
  memory), which the bucket path's model (its own tier) will hold.
- **`orisnik`'s payload writes that touch a bucket are not modelled, nor is `calloc`'s zeroing**:
  the copies of the bucket-to-tree `realloc` and `realloc_aligned`, and that of `realloc_aligned`'s
  misaligned path unless both allocations are the tree's. No tree line depends on them. Where such a
  write lands in a tree block, it is in the payload just allocated: for the tree, a write of the
  program's, as `run_good` allows.
- **A copy of bytes is a copy of words** (`copyBytes`), the last one merged with what was there if
  the count is not a multiple of 8, in little-endian byte order: every target of the CI is.
- **The `debug-allocator` build is out**: its guard bytes and its debug hooks
  (`debug_add`, `debug_remove`, `debug_replace`, `debug_purge`, `debug_assert_not_moved`).
-/

namespace Oris.Mem

open Oris.Arith (Usize)
open Oris.RB.Heap (Addr)

variable {σ : Type} [WordMem σ]

/-- `block.rs` `DEFAULT_ALIGNMENT`: every block's alignment, so a request for at most this
alignment takes the unaligned path. A copy of the Rust's constant. -/
def DEFAULT_ALIGNMENT : Usize := 8

/-- `bucket.rs` `MIN_ALLOCATION`: the smallest bucket element. A copy of the Rust's constant. -/
def MIN_ALLOCATION : Usize := 8

/-- `bucket::is_small_allocation`, with `MEMORY_GUARD_SIZE = 0`: the size fits a bucket. -/
def isSmallAllocation (size : Usize) : Bool := size ≤ MAX_SMALL_ALLOCATION

/-- `bucket::clamp_small_allocation`, with `MEMORY_GUARD_SIZE = 0`: a size below
`MIN_ALLOCATION` raised to it. -/
def clampSmallAllocation (size : Usize) : Usize :=
  if size < MIN_ALLOCATION then MIN_ALLOCATION else size

/-- `old` with its `k` low bytes replaced by `new`'s: what copying `k` bytes, `k < 8`, leaves in a
word (a departure, module doc). -/
def mergeLow (k : Nat) (new old : Word) : Word :=
  let mask : Word := BitVec.ofNat 64 (2 ^ (8 * k) - 1)
  (new &&& mask) ||| (old &&& ~~~mask)

/-- `copy_from_nonoverlapping` of `n` bytes from `src` to `dst`: the whole words, then the rest (a
departure, module doc). -/
def copyBytes (m : σ) (dst src n : Nat) : σ :=
  let m := copyWords m dst src (n / 8)
  if n % 8 = 0 then m
  else
    let off := 8 * (n / 8)
    wr m (dst + off) (mergeLow (n % 8) (rd m (src + off)) (rd m (dst + off)))

/-- The bucket path, an input to each operation (a departure, module doc). -/
structure Buckets where
  /-- `Buckets::ptr_in_bucket`: the pointer lies in a bucket page. -/
  inBucket : Addr → Bool
  /-- The bucket path's answer when the operation's one answering call returns a pointer. -/
  answer : Option Addr
  /-- The bucket path's answer when it returns a number: `bucket_resize`'s, or the element
  size of the pointer's page (`size`). The corpus replay supplies the entry's numeric result,
  which is neither for `realloc_aligned`'s misaligned path; that path does not use it. -/
  number : Usize

namespace Orisnik

/-- `Orisnik::alloc`: a size that is not small goes to `tree_alloc`; size 0 is `None`; else
`bucket_alloc` of the clamped size. -/
def alloc (fuel : Nat) (os : Option Addr) (bk : Buckets) (size : Usize) :
    M σ (Option Addr) := do
  if !isSmallAllocation size then
    return ← Oris.Mem.alloc fuel os size
  if size == 0 then return none
  return bk.answer

/-- `Orisnik::alloc_aligned`: an alignment of at most `DEFAULT_ALIGNMENT` is `alloc`; a size
that is not small, or an alignment above `MAX_SMALL_ALLOCATION`, goes to `tree_alloc_aligned`;
size 0 is `None`; else `bucket_alloc_aligned`. -/
def allocAligned (fuel : Nat) (os : Option Addr) (bk : Buckets) (size alignment : Usize) :
    M σ (Option Addr) := do
  if alignment ≤ DEFAULT_ALIGNMENT then
    return ← alloc fuel os bk size
  if !isSmallAllocation size || alignment > MAX_SMALL_ALLOCATION then
    return ← Oris.Mem.allocAligned fuel os size alignment
  if size == 0 then return none
  return bk.answer

/-- `Orisnik::calloc`: `count.checked_mul(size)?`, then `alloc` (the zeroing is not modelled, a
departure, module doc). -/
def calloc (fuel : Nat) (os : Option Addr) (bk : Buckets) (count size : Usize) :
    M σ (Option Addr) := do
  if count.toNat * size.toNat ≥ 2 ^ 64 then return none
  alloc fuel os bk (count * size)

/-- `Orisnik::free`: null does nothing; a bucket pointer goes to `Buckets::free`; else
`Tree::free`. -/
def free (fuel : Nat) (bk : Buckets) (ptr : Option Addr) : M σ Unit := do
  let some p := ptr | return ()
  if bk.inBucket p then return ()
  Oris.Mem.free fuel p

/-- `Orisnik::free_with_size`: null does nothing; an original size of 0 is `free`; a small one
goes to `Buckets::free_direct`; else `Tree::free`. The owner is not asked. -/
def freeWithSize (fuel : Nat) (bk : Buckets) (ptr : Option Addr) (origSize : Usize) :
    M σ Unit := do
  let some p := ptr | return ()
  if origSize == 0 then return ← free fuel bk (some p)
  if isSmallAllocation origSize then return ()
  Oris.Mem.free fuel p

/-- `Orisnik::free_with_size_aligned`: null does nothing; an original size of 0 is `free`; an
alignment of 0 means `DEFAULT_ALIGNMENT`; a small size with an alignment of at most
`MAX_SMALL_ALLOCATION` goes to `Buckets::free_direct`; else `Tree::free`. -/
def freeWithSizeAligned (fuel : Nat) (bk : Buckets) (ptr : Option Addr)
    (origSize oldAlignment : Usize) : M σ Unit := do
  let some p := ptr | return ()
  if origSize == 0 then return ← free fuel bk (some p)
  let oldAlignment := if oldAlignment == 0 then DEFAULT_ALIGNMENT else oldAlignment
  if isSmallAllocation origSize && oldAlignment ≤ MAX_SMALL_ALLOCATION then return ()
  Oris.Mem.free fuel p

/-- `Orisnik::realloc`: null is `alloc`; size 0 frees and is `None`; a bucket pointer stays in
the buckets when the clamped size is small (`bucket_realloc`), else moves to the tree
(`tree_alloc`, a copy not modelled, `Buckets::free`); a tree pointer goes to `Tree::realloc`. -/
def realloc (fuel : Nat) (os : Option Addr) (bk : Buckets) (ptr : Option Addr) (size : Usize) :
    M σ (Option Addr) := do
  let some p := ptr | return ← alloc fuel os bk size
  if size == 0 then
    free fuel bk (some p)
    return none
  if bk.inBucket p then
    let size := clampSmallAllocation size
    if isSmallAllocation size then return bk.answer
    let some newPtr ← Oris.Mem.alloc fuel os size | return none
    return some newPtr
  Oris.Mem.realloc fuel os p size

/-- `Orisnik::size`: null is 0; a bucket pointer's page's element size (an input); else the
block's size, read from its header. -/
def size (bk : Buckets) (ptr : Option Addr) : M σ Usize := do
  let some p := ptr | return 0
  if bk.inBucket p then return bk.number
  return Oris.Mem.size (← getMem) (headerOf p)

/-- `Orisnik::realloc_aligned`: an alignment of at most `DEFAULT_ALIGNMENT` is `realloc`; null
is `alloc_aligned`; size 0 frees and is `None`; a pointer the alignment does not divide moves
(`alloc_aligned`, `size` for the copy's length, the copy, modelled if both allocations are the
tree's, `free`); a bucket pointer stays when the clamped size is small and the alignment at most
`MAX_SMALL_ALLOCATION` (`bucket_realloc_aligned`), else moves to the tree (`tree_alloc_aligned`, a
copy not modelled, `Buckets::free`); a tree pointer goes to `Tree::realloc_aligned`. -/
def reallocAligned (fuel : Nat) (os : Option Addr) (bk : Buckets) (ptr : Option Addr)
    (size alignment : Usize) : M σ (Option Addr) := do
  if alignment ≤ DEFAULT_ALIGNMENT then
    return ← realloc fuel os bk ptr size
  let some p := ptr | return ← allocAligned fuel os bk size alignment
  if size == 0 then
    free fuel bk (some p)
    return none
  if (ofAddr p &&& (alignment - 1)) != 0 then
    let some newPtr ← allocAligned fuel os bk size alignment | return none
    let count ← Orisnik.size bk (some p)
    let count := if count ≤ size then count else size
    if !bk.inBucket p && (!isSmallAllocation size || alignment > MAX_SMALL_ALLOCATION) then
      withMem fun m => copyBytes m newPtr p count.toNat
    free fuel bk (some p)
    return some newPtr
  if bk.inBucket p then
    let size := clampSmallAllocation size
    if isSmallAllocation size && alignment ≤ MAX_SMALL_ALLOCATION then return bk.answer
    let some newPtr ← Oris.Mem.allocAligned fuel os size alignment | return none
    return some newPtr
  Oris.Mem.reallocAligned fuel os p size alignment

/-- `Orisnik::resize`: null is 0; a bucket pointer's `bucket_resize` (an input); else
`Tree::resize`. -/
def resize (fuel : Nat) (bk : Buckets) (ptr : Option Addr) (size : Usize) : M σ Usize := do
  let some p := ptr | return 0
  if bk.inBucket p then return bk.number
  Oris.Mem.resize fuel p size

/-- `Orisnik::purge`: `Tree::purge`, then `Buckets::purge` (which changes nothing here). -/
def purge (fuel : Nat) : M σ Unit := Oris.Mem.purge fuel

end Orisnik

end Oris.Mem
