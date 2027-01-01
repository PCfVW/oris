-- SPDX-License-Identifier: MIT OR Apache-2.0
/-!
# Tier 0 — the size arithmetic of `orisnik`

Models, on 64-bit machine words (`BitVec 64`, i.e. Rust's `usize` on the 64-bit targets the
crate is restricted to by `block.rs`'s compile-time assertion `usize::BITS == 64`), the size
arithmetic of the tree path's normalization, growth and block surgery, and of the bucket size
classes:

- `roundUp`: `align.rs` `round_up`.
- `normalizeSize`, `MAX_ALLOCATION`: `tree.rs` `normalize_size`, `MAX_ALLOCATION`.
- `growSize`: `tree.rs` `Tree::grow` (its two size lines).
- `SIZE_MASK`, `BL_USED`, `hdrSize`, `hdrSetSize`, `hdrUsed`, `hdrSetUsed`, `hdrSetUnused`:
  `block.rs`'s header word and its accessors.
- `blockMem`, `blockNext`, `setNextSize`, `headerOf`, `splitPoint`, `SPLIT_REMAINDER_MIN`:
  `block.rs` `BlockHeader::mem`, `next`, `set_next`'s size, `ptr_get_block_header` and
  `FreeNode::get_block`, `tree.rs` `split_block`'s split point and `SPLIT_REMAINDER_MIN`.
- `addBlockEndFence`, `threadSlot`: `tree.rs` `add_block`'s end fence and `thread_slot`.
- `alignUp`, `alignmentOffs`: `align.rs` `align_up`, and the alignment offset of `tree.rs`
  (`extract_aligned`, `alloc_aligned`, `realloc_aligned`).
- `neighbourSize`: `realloc`'s and `realloc_aligned`'s `next_size` and `prev_size`.
- `wholeArenaEnd`, `minPurgeable`: `tree.rs` `whole_arena`'s `mem_end` and `purge`'s
  `min_purgeable`.
- `bucketSpacing`, `bucketSpacingAligned`, `bucketSpacingInverse`: `bucket.rs`
  `bucket_spacing_function{,_aligned,_inverse}`.
- `clampSmall`, `isSmall`: `bucket.rs` `clamp_small_allocation`, `is_small_allocation`.
- `hphaMask`, `hphaRoundUp`, `hphaNormalize`: `Cpp/hpha.h` `round_up`, its mask `-(int)a`, and
  the normalization in `tree_alloc`.

`alloc_aligned`'s guard is stated directly on its expression (`alloc_aligned_guard`), and the
plain small-allocation path (`is_small_allocation`, `clamp_small_allocation`, `guard::inflate`,
`bucket_spacing_function`, in `orisnik.rs` `alloc`) is composed in `small_alloc_bucket`. The
aligned bucket path (`bucket_alloc_aligned`'s `round_up(size + guard, alignment)`) is in
`alignedBucket_spec` and `alignedBucket_slots_aligned`; `realloc_aligned`'s bucket branch moves
through the same bucket (`bucket_realloc_aligned`). ERRATA E11, HPHA's version of that branch,
which skips the round-up and which the ports followed up to v0.3.2, is in
`plainBucket_misaligned` (`docs/errata/E11-aligned-bucket-realloc.md`).

The tree path's block surgery (the memory layer's step 1, `docs/memory-layer.md`) is in the last
section: the header word (`hdr_fields`), `split_block` (`split_spec`), `unlink` (`merge_spec`),
`shift_block` (`shift_spec`, `alignedShift_spec`, `alignedShift_front`), `add_block`
(`addBlock_spec`), the alignment offsets (`alignmentOffs_spec`, `alignmentOffs_lt`, `alignUp_spec`,
`alignmentOffs_modPow`, `alignmentOffs_mod16`, `alignedFit`, `alignedSplit_spec`), the neighbour
sums (`reallocSums_spec`, `resizeSum_toNat`, `prevMove_below`), `purge` (`wholeArena_spec`,
`minPurgeable_toNat`, `threadSlot_spec`) and the `allocated_bytes` counters (`allocated_map`,
`allocated_unmap`). Addresses are words like
sizes: a pointer offset (`byte_add`, `byte_sub`) is modelled as an addition or subtraction on
the address, and its theorem shows that it does not overflow, since the Rust's offset is
undefined on overflow where `BitVec` wraps.

**Departures from the Rust: none.** Every definition above transcribes its Rust expression;
`isSmall` and `clampSmall` take the guard size as a parameter where the Rust reads the constant
`MEMORY_GUARD_SIZE` (16 with `debug-allocator`, 0 without), so their theorems cover both
builds. Not modelled: the Rust's `debug_assert!`s (`round_up`'s power-of-two alignment, the
bucket functions' range checks), which the theorems' hypotheses satisfy wherever they matter;
where a doc mentions a value outside that range, it describes the release build.

**Not modelled yet**, among the size arithmetic of `tree.rs`, `bucket.rs` and `align.rs`, all
of it unchecked `usize` arithmetic that the memory-management tier will need:
- `bucket.rs`'s page carving (`usable / elem_size`, `slot_count * elem_size`, and the slot
  walk's `n - elem_size` and `i + elem_size`);
- `align.rs`'s `round_down` and `align_down`, used only on the bucket path and in tests;
- `orisnik.rs`'s debug guard, `ptr.add(requested)` (with `debug-allocator`).

Each definition transcribes the Rust expression operator for operator. Rust's `+`/`-` on `usize`
panic on overflow in debug builds and wrap in release builds; `BitVec` wraps. So every theorem
about a transcribed computation that adds or subtracts comes in two halves: *the operation does
not overflow* (so debug builds never panic and the wrapped value is the mathematical one), and
*the mathematical value is what the caller needs*. (The rest, such as `hphaMask_eq` or
`bucketSpacing_inverse`, are plain equations.)

Layout constants: `BLOCK_HEADER = 16` and `FREE_NODE = 40` are the values of the Rust's
compile-time assertions `size_of::<BlockHeader>() == 2 * size_of::<usize>()` (`block.rs`) and
`size_of::<NodeBase>() == 5 * size_of::<usize>()` (`rbtree.rs`; `FreeNode`, in `block.rs`, is
`#[repr(C)]` with `NodeBase` as its only field) on 64-bit `usize`; `PAGE_SIZE = 65536` is
`os.rs`'s constant `PAGE_SIZE`, fixed at 64 KiB on every platform. HPHA's own
`sizeof(block_header)` and `sizeof(free_node)` are the same 16 and 40 on x64 (`Cpp/hpha.h`: a
pointer and a `size_t`, then a padding array of length 0 at `DEFAULT_ALIGNMENT = sizeof(double)`;
a tree node of five pointers). The bucket functions' literals are `bucket.rs`'s constants:
`8 = MIN_ALLOCATION`, `>>> 3` and `<<< 3` for `MIN_ALLOCATION_LOG2 = 3`,
`256 = MAX_SMALL_ALLOCATION`, and 32 buckets (`NUM_BUCKETS`).
-/

namespace Oris.Arith

/-- Rust's `usize` on the crate's 64-bit-only targets. -/
abbrev Usize := BitVec 64

/-- `size_of::<BlockHeader>()`. -/
def BLOCK_HEADER : Usize := 16
/-- `size_of::<FreeNode>()` = `size_of::<NodeBase>()` = `MIN_BLOCK_SIZE`. -/
def FREE_NODE : Usize := 40
/-- `os::PAGE_SIZE`. -/
def PAGE_SIZE : Usize := 65536

/-- `align.rs` `round_up`: `(value + (align - 1)) & !(align - 1)`. -/
def roundUp (value align : Usize) : Usize := (value + (align - 1)) &&& ~~~(align - 1)

/-! ## `round_up` -/

/-- The mask `!(2^k - 1)` keeps exactly the multiple of `2^k` below `x`. -/
theorem and_not_two_pow_sub_one (x : Usize) (k : Nat) (hk : k < 64) :
    (x &&& ~~~(BitVec.ofNat 64 (2^k - 1))).toNat = x.toNat / 2^k * 2^k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
  simp only [BitVec.toNat_and, BitVec.toNat_not, Nat.testBit_and, BitVec.toNat_ofNat]
  have hpk : 2^k ≤ 2^63 := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : (2^k - 1) % 2^64 = 2^k - 1 := Nat.mod_eq_of_lt (by omega)
  have h64 : (2:Nat)^64 = 2^(64-k) * 2^k := by rw [← Nat.pow_add]; congr 1; omega
  have h2 : 2^64 - 1 - (2^k - 1) = (2^(64-k) - 1) * 2^k := by
    rw [h64, Nat.sub_mul, Nat.one_mul]
    have : 1 ≤ 2^k := Nat.one_le_two_pow
    have : 2^k ≤ 2^(64-k) * 2^k := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    omega
  rw [h1, h2, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases hki : k ≤ i
  · have e : i - k + k = i := by omega
    rw [e]
    by_cases hi : i < 64
    · simp [hki, show i - k < 64 - k by omega]
    · have : x.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [hki]

/-- `round_up` computes the mathematical round-up whenever its one addition does not overflow
(which is also exactly when a debug build does not panic). -/
theorem roundUp_toNat (v : Usize) (k : Nat) (hk : k < 64) (h : v.toNat + (2^k - 1) < 2^64) :
    (roundUp v (BitVec.ofNat 64 (2^k))).toNat = (v.toNat + (2^k - 1)) / 2^k * 2^k := by
  have hpk : 2^k ≤ 2^63 := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < 2^k := Nat.two_pow_pos k
  have hsub : BitVec.ofNat 64 (2^k) - 1 = BitVec.ofNat 64 (2^k - 1) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (1 : Usize).toNat = 1 := rfl
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h1]
    rw [Nat.mod_eq_of_lt (by omega : 2^k < 2^64), Nat.mod_eq_of_lt (by omega : 2^k - 1 < 2^64)]
    omega
  unfold roundUp
  rw [hsub, and_not_two_pow_sub_one _ k hk]
  congr 2
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : 2^k - 1 < 2^64)]
  exact Nat.mod_eq_of_lt h

/-- What every caller of `round_up` relies on: the result is a multiple of the alignment, at
least the input, and less than one alignment step above it. -/
theorem roundUp_spec (v : Usize) (k : Nat) (hk : k < 64) (h : v.toNat + (2^k - 1) < 2^64) :
    let r := (roundUp v (BitVec.ofNat 64 (2^k))).toNat
    r % 2^k = 0 ∧ v.toNat ≤ r ∧ r < v.toNat + 2^k := by
  intro r
  have e : r = (v.toNat + (2^k - 1)) / 2^k * 2^k := roundUp_toNat v k hk h
  have hpos : 0 < 2^k := Nat.two_pow_pos k
  have h1 := Nat.div_mul_le_self (v.toNat + (2^k - 1)) (2^k)
  have h2 := Nat.lt_div_mul_add (a := v.toNat + (2^k - 1)) hpos
  refine ⟨by rw [e]; exact Nat.mul_mod_left _ _, by omega, by omega⟩

/-! ## `round_up` agrees with HPHA's -/

/-- HPHA's mask, `-(int)a` converted to `size_t`: the negation happens in 32-bit `int`, and the
conversion to the 64-bit `size_t` sign-extends. -/
def hphaMask (a : Usize) : Usize := (-(a.truncate 32)).signExtend 64

/-- For every power-of-two alignment up to `2^30`, HPHA's mask is the port's `!(a - 1)`
(`hphaRoundUp_eq` draws the consequence for `round_up`). At `a = 2^31` HPHA's `(int)a` is
`INT_MIN` and `-INT_MIN` is undefined behaviour in C++; from `2^32` on, `(int)a` is `0` and so is
the mask, a defined but wrong value. The port's mask stays correct up to `2^63`. -/
theorem hphaMask_eq : ∀ k : Fin 31,
    hphaMask (BitVec.ofNat 64 (2^k.val)) = ~~~(BitVec.ofNat 64 (2^k.val) - 1) := by
  decide

/-- `Cpp/hpha.h` `round_up`, with its own mask: `(x + (a-1)) & -(int)a`. -/
def hphaRoundUp (x a : Usize) : Usize := (x + (a - 1)) &&& hphaMask a

/-- **`round_up` is a faithful port of HPHA's** for every power-of-two alignment up to `2^30`:
on every value, the two compute the same word. -/
theorem hphaRoundUp_eq (x : Usize) (k : Fin 31) :
    hphaRoundUp x (BitVec.ofNat 64 (2^k.val)) = roundUp x (BitVec.ofNat 64 (2^k.val)) := by
  unfold hphaRoundUp roundUp
  rw [hphaMask_eq k]

/-! ## `normalize_size` and `MAX_ALLOCATION` -/

/-- `tree.rs` `MAX_ALLOCATION`:
`usize::MAX - PAGE_SIZE - 3 * size_of::<BlockHeader>() - size_of::<BlockHeader>()`. -/
def MAX_ALLOCATION : Usize := BitVec.allOnes 64 - PAGE_SIZE - 3 * BLOCK_HEADER - BLOCK_HEADER

/-- `MAX_ALLOCATION`'s value: its three subtractions do not underflow. -/
theorem MAX_ALLOCATION_toNat : MAX_ALLOCATION.toNat = 2^64 - 1 - 65536 - 48 - 16 := by decide

/-- `tree.rs` `normalize_size`. -/
def normalizeSize (size : Usize) : Option Usize :=
  if size > MAX_ALLOCATION then none
  else
    let size := if size < FREE_NODE then FREE_NODE else size
    some (roundUp size BLOCK_HEADER)

/-- The clamped size `normalize_size` hands to `round_up`, as a natural number. -/
private theorem clamp_toNat (size : Usize) :
    (if size < FREE_NODE then FREE_NODE else size).toNat = max size.toNat 40 := by
  have : FREE_NODE.toNat = 40 := by decide
  split <;> rename_i h <;> rw [BitVec.lt_def] at h <;> omega

/-- **ERRATA E1, port side.** Every request at or below `MAX_ALLOCATION` normalizes without
overflow to a block size that is a multiple of 16, at least the request, at least
`MIN_BLOCK_SIZE` (room for a `FreeNode` once free), and at most 15 bytes of rounding above the
clamped request. Every request above it is rejected. -/
theorem normalizeSize_spec (size : Usize) :
    (size.toNat ≤ MAX_ALLOCATION.toNat →
      ∃ n, normalizeSize size = some n ∧
        max size.toNat 40 + 15 < 2^64 ∧
        n.toNat % 16 = 0 ∧ size.toNat ≤ n.toNat ∧ 40 ≤ n.toNat ∧
        n.toNat < max size.toNat 40 + 16) ∧
    (MAX_ALLOCATION.toNat < size.toNat → normalizeSize size = none) := by
  rw [MAX_ALLOCATION_toNat]
  constructor
  · intro h
    have hnot : ¬ size > MAX_ALLOCATION := by
      rw [gt_iff_lt, BitVec.lt_def, MAX_ALLOCATION_toNat]; omega
    refine ⟨_, by simp only [normalizeSize, hnot]; rfl, ?_⟩
    have hc := clamp_toNat size
    have hb : BLOCK_HEADER = BitVec.ofNat 64 (2^4) := by decide
    have hfit : (if size < FREE_NODE then FREE_NODE else size).toNat + (2^4 - 1) < 2^64 := by
      rw [hc]; omega
    obtain ⟨m, ge, lt⟩ := roundUp_spec _ 4 (by decide) hfit
    rw [hb]
    rw [hc] at ge lt
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · intro h
    have : size > MAX_ALLOCATION := by rw [gt_iff_lt, BitVec.lt_def, MAX_ALLOCATION_toNat]; omega
    simp [normalizeSize, this]

/-- `Cpp/hpha.h` `tree_alloc`'s normalization, unchecked:
`if (size < sizeof(free_node)) size = sizeof(free_node); size = round_up(size,
sizeof(block_header));`, with HPHA's own `round_up`. -/
def hphaNormalize (size : Usize) : Usize :=
  let size := if size < FREE_NODE then FREE_NODE else size
  hphaRoundUp size BLOCK_HEADER

/-- **ERRATA E1, HPHA side.** HPHA's unchecked normalization of `SIZE_MAX`, computed with HPHA's
own `round_up` and mask, wraps to a block size of **zero**, exactly as the register says. -/
theorem hpha_normalize_SIZE_MAX : hphaNormalize (BitVec.allOnes 64) = 0 := by decide

/-! ## `Tree::grow` -/

/-- `tree.rs` `Tree::grow`'s arena size: `round_up(size + 3 * size_of::<BlockHeader>(),
PAGE_SIZE)`. -/
def growSize (size : Usize) : Usize := roundUp (size + 3 * BLOCK_HEADER) PAGE_SIZE

/-- `grow` never overflows for any size the tree path can hand it, and maps a whole number of
pages with room for the block plus its two fences and fake header. "Any size the tree path can
hand it" covers both callers: `alloc` passes a normalized size (below `MAX_ALLOCATION + 16`, by
`normalizeSize_spec`; `alloc_sizes_no_overflow` composes the two), and `alloc_aligned` passes
`size + alignment` only after checking `size ≤ MAX_ALLOCATION - alignment` (see
`alloc_aligned_guard`). -/
theorem growSize_spec (size : Usize) (h : size.toNat ≤ MAX_ALLOCATION.toNat + 16) :
    size.toNat + 48 + (2^16 - 1) < 2^64 ∧
    (growSize size).toNat % 65536 = 0 ∧
    size.toNat + 48 ≤ (growSize size).toNat ∧
    (growSize size).toNat < size.toNat + 48 + 65536 := by
  rw [MAX_ALLOCATION_toNat] at h
  have hadd : (size + 3 * BLOCK_HEADER).toNat = size.toNat + 48 := by
    have : (3 * BLOCK_HEADER).toNat = 48 := by decide
    rw [BitVec.toNat_add, this]; omega
  have hp : PAGE_SIZE = BitVec.ofNat 64 (2^16) := by decide
  have hfit : (size + 3 * BLOCK_HEADER).toNat + (2^16 - 1) < 2^64 := by rw [hadd]; omega
  obtain ⟨m, ge, lt⟩ := roundUp_spec _ 16 (by decide) hfit
  unfold growSize
  rw [hp]
  rw [hadd] at ge lt
  exact ⟨by omega, by omega, ge, lt⟩

/-- **The whole `Tree::alloc` size path is overflow-free.** For every request the tree path
accepts, `normalize_size` and then `grow` run without overflowing (so a debug build never panics on
them), and `grow` maps whole pages with room for the block, its two fences and its fake header. -/
theorem alloc_sizes_no_overflow (size : Usize) (h : size.toNat ≤ MAX_ALLOCATION.toNat) :
    ∃ n, normalizeSize size = some n ∧
      n.toNat + 48 + (2^16 - 1) < 2^64 ∧
      (growSize n).toNat % 65536 = 0 ∧ n.toNat + 48 ≤ (growSize n).toNat := by
  obtain ⟨n, hn, -, -, -, -, hlt⟩ := (normalizeSize_spec size).1 h
  have hb : n.toNat ≤ MAX_ALLOCATION.toNat + 16 := by
    rw [MAX_ALLOCATION_toNat] at h ⊢; omega
  obtain ⟨h1, h2, h3, -⟩ := growSize_spec n hb
  exact ⟨n, hn, h1, h2, h3⟩

/-- `alloc_aligned`'s guard `alignment > MAX_ALLOCATION || size > MAX_ALLOCATION - alignment`:
the subtraction cannot underflow (the left disjunct short-circuits first), and when the guard
passes, `size + alignment` neither overflows nor exceeds what `grow` and `extract_aligned`'s
`size + alignment` upper bound can take. -/
theorem alloc_aligned_guard (size alignment : Usize)
    (h1 : ¬ alignment > MAX_ALLOCATION) (h2 : ¬ size > MAX_ALLOCATION - alignment) :
    (MAX_ALLOCATION - alignment).toNat = MAX_ALLOCATION.toNat - alignment.toNat ∧
    (size + alignment).toNat = size.toNat + alignment.toNat ∧
    size.toNat + alignment.toNat ≤ MAX_ALLOCATION.toNat := by
  rw [gt_iff_lt, BitVec.lt_def] at h1 h2
  have hsub : (MAX_ALLOCATION - alignment).toNat = MAX_ALLOCATION.toNat - alignment.toNat := by
    rw [BitVec.toNat_sub]; rw [MAX_ALLOCATION_toNat] at h1 ⊢; omega
  rw [hsub] at h2
  refine ⟨hsub, ?_, by omega⟩
  rw [BitVec.toNat_add]; rw [MAX_ALLOCATION_toNat] at h2; omega

/-! ## The bucket size classes (`bucket.rs`) -/

/-- `bucket.rs` `bucket_spacing_function`: `((size + (MIN_ALLOCATION - 1)) >> 3) - 1`. -/
def bucketSpacing (size : Usize) : Usize := ((size + (8 - 1)) >>> 3) - 1
/-- `bucket.rs` `bucket_spacing_function_aligned`: `(size >> 3) - 1`. -/
def bucketSpacingAligned (size : Usize) : Usize := (size >>> 3) - 1
/-- `bucket.rs` `bucket_spacing_function_inverse`: `(index + 1) << 3`. -/
def bucketSpacingInverse (index : Usize) : Usize := (index + 1) <<< 3

/-- Rust's `usize::saturating_add`. -/
def saturatingAdd (a b : Usize) : Usize :=
  if a.toNat + b.toNat < 2^64 then a + b else BitVec.allOnes 64

/-- `bucket.rs` `clamp_small_allocation`, for a guard size `guard` (`MEMORY_GUARD_SIZE`), HPHA's
guard-aware clamp: `if size.saturating_add(guard) < MIN_ALLOCATION {
MIN_ALLOCATION.wrapping_sub(guard) } else { size }` (`BitVec` subtraction wraps, as
`wrapping_sub` does). -/
def clampSmall (guard size : Usize) : Usize :=
  if saturatingAdd size guard < 8 then 8 - guard else size

/-- `bucket.rs` `is_small_allocation`, for a guard size `guard` (`MEMORY_GUARD_SIZE`: 16 with
`debug-allocator`, 0 without). -/
def isSmall (guard size : Usize) : Bool := saturatingAdd size guard ≤ 256

/-- `bucket_spacing_function` on `[1, 256]`, in two halves: its addition does not overflow and
its subtraction does not underflow, and its value is the mathematical one. -/
theorem bucketSpacing_toNat (s : Usize) (h1 : 1 ≤ s.toNat) (h2 : s.toNat ≤ 256) :
    s.toNat + 7 < 2^64 ∧ 1 ≤ (s.toNat + 7) / 8 ∧
    (bucketSpacing s).toNat = (s.toNat + 7) / 8 - 1 := by
  refine ⟨by omega, by omega, ?_⟩
  unfold bucketSpacing
  have a : (1 : Usize).toNat = 1 := rfl
  have b : (8 : Usize).toNat = 8 := rfl
  simp only [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_add,
    Nat.shiftRight_eq_div_pow, a, b]
  omega

/-- `bucket_spacing_function_inverse` on the 32 buckets, in two halves: its addition does not
overflow and its shift drops no bit, and its value is the mathematical one. -/
theorem bucketSpacingInverse_toNat (i : Usize) (h : i.toNat < 32) :
    i.toNat + 1 < 2^64 ∧ (i.toNat + 1) * 8 < 2^64 ∧
    (bucketSpacingInverse i).toNat = (i.toNat + 1) * 8 := by
  refine ⟨by omega, by omega, ?_⟩
  unfold bucketSpacingInverse
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq]
  simp only [BitVec.ofNat_eq_ofNat, BitVec.toNat_ofNat, Nat.reducePow, Nat.one_mod,
    Nat.mod_mul_mod, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one, Nat.reduceAdd]
  omega

/-- Every `bucket_spacing_function` input in `[1, 256]` maps to one of the 32 buckets, and that
bucket's element size is the **smallest** size class that fits it: at least the input, less than
one class (8 bytes) above it. (`small_alloc_bucket` composes this with the plain allocation path,
from the request.) -/
theorem bucketSpacing_spec (s : Usize) (h1 : 1 ≤ s.toNat) (h2 : s.toNat ≤ 256) :
    (bucketSpacing s).toNat < 32 ∧
    s.toNat ≤ (bucketSpacingInverse (bucketSpacing s)).toNat ∧
    (bucketSpacingInverse (bucketSpacing s)).toNat < s.toNat + 8 := by
  have e := (bucketSpacing_toNat s h1 h2).2.2
  have hi : (bucketSpacing s).toNat < 32 := by omega
  rw [(bucketSpacingInverse_toNat _ hi).2.2, e]
  omega

/-- The inverse really is an inverse: bucket `i`'s element size maps back to bucket `i`, and
every element size lies in `[8, 256]`. -/
theorem bucketSpacing_inverse (i : Usize) (h : i.toNat < 32) :
    bucketSpacing (bucketSpacingInverse i) = i ∧
    8 ≤ (bucketSpacingInverse i).toNat ∧ (bucketSpacingInverse i).toNat ≤ 256 := by
  have e := (bucketSpacingInverse_toNat i h).2.2
  refine ⟨?_, by omega, by omega⟩
  apply BitVec.eq_of_toNat_eq
  rw [(bucketSpacing_toNat _ (by omega) (by omega)).2.2, e]
  omega

/-- On every multiple of 8 the cheaper aligned form computes the same word (at `0` both wrap to
`usize::MAX` in a release build; a debug build's assertion rejects `0`). -/
theorem bucketSpacingAligned_eq (s : Usize) (h8 : s.toNat % 8 = 0) :
    bucketSpacingAligned s = bucketSpacing s := by
  apply BitVec.eq_of_toNat_eq
  unfold bucketSpacingAligned bucketSpacing
  have hs := s.isLt
  have a : (1 : Usize).toNat = 1 := rfl
  have b : (8 : Usize).toNat = 8 := rfl
  simp only [BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_add,
    Nat.shiftRight_eq_div_pow, a, b]
  simp only [Nat.reducePow, Nat.add_one_sub_one, Nat.reduceAdd, Nat.reduceMod]
  omega

/-- `clamp_small_allocation` is `max(size, MIN_ALLOCATION - guard)`, on every input and for
every guard (the subtraction truncating at 0): `max(size, 8)` without the guard, and `size`
itself with the 16-byte guard, which alone fills the smallest class. -/
theorem clampSmall_spec (guard s : Usize) :
    (clampSmall guard s).toNat = max s.toNat (8 - guard.toNat) := by
  unfold clampSmall saturatingAdd
  have hs := s.isLt
  have hg := guard.isLt
  have e8 : (8 : Usize).toNat = 8 := rfl
  split <;> rename_i h₁
  · split <;> rename_i h₂
    · rw [BitVec.lt_def, BitVec.toNat_add, Nat.mod_eq_of_lt h₁] at h₂
      rw [BitVec.toNat_sub]
      omega
    · rw [BitVec.lt_def, BitVec.toNat_add, Nat.mod_eq_of_lt h₁] at h₂
      omega
  · split <;> rename_i h₂
    · simp at h₂
    · omega

/-- `is_small_allocation` is exactly the mathematical test `size + guard ≤ 256`: the saturating
add means no huge request can wrap around and be misrouted to a bucket. -/
theorem isSmall_iff (guard size : Usize) :
    isSmall guard size = true ↔ size.toNat + guard.toNat ≤ 256 := by
  unfold isSmall saturatingAdd
  split
  · rename_i h; simp only [decide_eq_true_eq, BitVec.le_def, BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt h]; simp
  · rename_i h
    simp only [decide_eq_true_eq, BitVec.le_def, BitVec.reduceAllOnes, BitVec.toNat_ofNat,
      Nat.reducePow, Nat.mod_succ, BitVec.ofNat_eq_ofNat, Nat.reduceMod, Nat.reduceLeDiff,
      false_iff, Nat.not_le]
    omega

/-- **The plain small-allocation path lands in the smallest bucket that fits.** `orisnik.rs`
`alloc` sends a nonzero request `s` (it returns `None` on `0` first) with
`is_small_allocation(s)` to the bucket
`bucket_spacing_function(inflate(clamp_small_allocation(s)))`, where `inflate` adds the guard.
For every guard (the Rust's is 0 or 16): the inflated size is `max(s + guard, 8)` (neither step
overflows), the bucket is one of the 32, and its element size holds `s` and the guard and is
less than one class (8 bytes) above the inflated size. (The aligned bucket path takes the bucket
of `round_up(size + guard, alignment)` instead: `alignedBucket_spec`.) -/
theorem small_alloc_bucket (guard s : Usize) (hs : isSmall guard s = true) :
    (clampSmall guard s + guard).toNat = max (s.toNat + guard.toNat) 8 ∧
    (bucketSpacing (clampSmall guard s + guard)).toNat < 32 ∧
    s.toNat + guard.toNat ≤
      (bucketSpacingInverse (bucketSpacing (clampSmall guard s + guard))).toNat ∧
    (bucketSpacingInverse (bucketSpacing (clampSmall guard s + guard))).toNat <
      max (s.toNat + guard.toNat) 8 + 8 := by
  have hsg := (isSmall_iff guard s).1 hs
  have hc := clampSmall_spec guard s
  have hn : (clampSmall guard s + guard).toNat = max (s.toNat + guard.toNat) 8 := by
    rw [BitVec.toNat_add, hc, Nat.mod_eq_of_lt (by omega)]
    omega
  have spec := bucketSpacing_spec (clampSmall guard s + guard) (by omega) (by omega)
  rw [hn] at spec
  exact ⟨hn, spec.1, by omega, spec.2.2⟩

/-! ## The aligned bucket path, and ERRATA E11 (`docs/errata/E11-aligned-bucket-realloc.md`) -/

/-- `bucket.rs` `init_page_at`: a bucket page's slot `j` is at `base + j * elemSize`, where
`base` is the page's `PAGE_SIZE`-aligned mapping (the `Page` header sits at the page's tail). So
every slot is aligned to `2^k ≤ PAGE_SIZE` as soon as the element size is a multiple of `2^k`. -/
theorem bucketSlot_aligned (base e j k : Nat) (hbase : base % 65536 = 0) (hk : k ≤ 16)
    (he : e % 2^k = 0) : (base + j * e) % 2^k = 0 := by
  have hb : 2^k ∣ base :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) (Nat.dvd_of_mod_eq_zero (by simpa using hbase))
  have hj : 2^k ∣ j * e := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero he) (Nat.dvd_mul_left e j)
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add hb hj)

/-- **What `alloc_aligned` gets right.** `orisnik.rs` `alloc_aligned` sends a small request
`size`, aligned to `alignment = 2^k ≤ 256` (`MAX_SMALL_ALLOCATION`), to the bucket of
`round_up(x, alignment)`, where `x` is the inflated size `clamp_small_allocation(size) + guard`
(`bucket_alloc_aligned`). For every `x` in `[1, 256]`, every such alignment and every guard: the
bucket is one of the 32, its element size holds `x`, and it is a multiple of the alignment
(`alignedBucket_slots_aligned`: so every slot of every page of that bucket is aligned). -/
theorem alignedBucket_spec (x : Usize) (k : Nat) (hk : k ≤ 8) (h1 : 1 ≤ x.toNat)
    (h2 : x.toNat ≤ 256) :
    (bucketSpacing (roundUp x (BitVec.ofNat 64 (2^k)))).toNat < 32 ∧
    x.toNat ≤ (bucketSpacingInverse (bucketSpacing (roundUp x (BitVec.ofNat 64 (2^k))))).toNat ∧
    (bucketSpacingInverse (bucketSpacing (roundUp x (BitVec.ofNat 64 (2^k))))).toNat % 2^k
      = 0 := by
  have hpk : 2^k ≤ 2^8 := Nat.pow_le_pow_right (by decide) hk
  obtain ⟨hr0, hxr, hrx⟩ := roundUp_spec x k (by omega) (by omega)
  generalize roundUp x (BitVec.ofNat 64 (2^k)) = r at hr0 hxr hrx ⊢
  have hk9 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  have hr256 : r.toNat ≤ 256 := by
    rcases hk9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Nat.reducePow] at hr0 hrx <;> omega
  obtain ⟨hi, hle, hlt⟩ := bucketSpacing_spec r (by omega) hr256
  have he := (bucketSpacingInverse_toNat _ hi).2.2
  refine ⟨hi, by omega, ?_⟩
  rw [he] at hle hlt ⊢
  rcases hk9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reducePow] at hr0 ⊢ <;> omega

/-- **Every slot `alloc_aligned`'s bucket hands out is aligned**: `alignedBucket_spec` composed
with `bucketSlot_aligned`, for every page-aligned page and every slot. This is also the
arithmetic E11's fix relies on: `realloc_aligned`'s bucket branch moves through this same bucket
(`bucket_realloc_aligned`, `round_up(x, alignment)` instead of `x`), so any slot it lands on is
aligned. -/
theorem alignedBucket_slots_aligned (x : Usize) (k : Nat) (hk : k ≤ 8) (h1 : 1 ≤ x.toNat)
    (h2 : x.toNat ≤ 256) (base j : Nat) (hbase : base % 65536 = 0) :
    (base + j *
      (bucketSpacingInverse (bucketSpacing (roundUp x (BitVec.ofNat 64 (2^k))))).toNat) % 2^k
      = 0 :=
  bucketSlot_aligned base _ j k hbase (by omega) (alignedBucket_spec x k hk h1 h2).2.2

/-- **E11, the defect.** HPHA's `realloc(void*, size_t, size_t)`, and `orisnik.rs` `realloc_aligned`
up to v0.3.2, given a small, already aligned bucket pointer and a small `size` with `alignment ≤
256`, call the plain `bucket_realloc`; when the request no longer fits the slot, it moves to the
bucket of the inflated size alone, `clamp_small_allocation(size) + guard`, with no round-up to the
alignment. For a 24-byte request the element size is 24 (40 under `debug-allocator`'s 16-byte
guard), so every odd slot of every page of that bucket is at 8 modulo 16: misaligned for every
alignment from 16 to 256. -/
theorem plainBucket_misaligned (base j : Nat) (hbase : base % 65536 = 0) (hj : j % 2 = 1) :
    (bucketSpacingInverse (bucketSpacing (clampSmall 0 24 + 0))).toNat = 24 ∧
    (bucketSpacingInverse (bucketSpacing (clampSmall 16 24 + 16))).toNat = 40 ∧
    (base + j * 24) % 16 = 8 ∧ (base + j * 40) % 16 = 8 ∧
    ∀ k, 4 ≤ k → (base + j * 24) % 2^k ≠ 0 ∧ (base + j * 40) % 2^k ≠ 0 := by
  have h24 : (base + j * 24) % 16 = 8 := by omega
  have h40 : (base + j * 40) % 16 = 8 := by omega
  refine ⟨by decide, by decide, h24, h40, fun k hk => ⟨?_, ?_⟩⟩ <;> intro h <;>
  · have h16 : 2^4 ∣ 2^k := Nat.pow_dvd_pow 2 hk
    have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h16 (Nat.dvd_of_mod_eq_zero h))
    simp only [Nat.reducePow] at this
    omega

/-! ## The tree path (the memory layer's step 1, `docs/memory-layer.md` §4, theorem 1)

The size and address arithmetic of `tree.rs` and of the `block.rs` it relies on. Addresses are
words like sizes; a pointer offset (`byte_add`, `byte_sub`) is an addition or subtraction on the
address. The Rust's pointer offsets are undefined on overflow rather than wrapping; the theorems
show that they do not overflow, so the two agree. Every pointer offset of `tree.rs` and
`block.rs` is here: `mem` and `next` (`blockNext_toNat`), the header back from a payload
(`headerOf_blockMem`), `split_block`'s and `shift_block`'s (`split_spec`, `shift_spec`),
`add_block`'s end fence (`addBlock_spec`), `whole_arena`'s (`wholeArena_spec`) and
`thread_slot`'s (`threadSlot_spec`). The hypotheses that rule overflow out say that a block ends
below `2^64`, which holds for every block inside an arena below `2^63`, the address bound of
`memory-layer.md`'s decision 6. The bound itself is used twice: `align_up`'s address does not
wrap (`alignUp_spec`, which `alignUp_needs_addrBound` shows needs it), and the mapped regions'
total fits the counters (`allocated_map`). -/

/-! ### The header word (`block.rs`) -/

/-- `block.rs` `SIZE_MASK`: `!0b11`. -/
def SIZE_MASK : Usize := ~~~3
/-- `block.rs` `BL_USED`: `1`. -/
def BL_USED : Usize := 1

/-- `BlockHeader::size`: `raw_size_and_flags & SIZE_MASK`. -/
def hdrSize (w : Usize) : Usize := w &&& SIZE_MASK
/-- `BlockHeader::set_size`'s new word: `(raw_size_and_flags & !SIZE_MASK) | size`. -/
def hdrSetSize (w s : Usize) : Usize := (w &&& ~~~SIZE_MASK) ||| s
/-- `BlockHeader::used`: `(raw_size_and_flags & BL_USED) != 0`. -/
def hdrUsed (w : Usize) : Bool := (w &&& BL_USED) != 0
/-- `BlockHeader::set_used`'s new word: `raw_size_and_flags | BL_USED`. -/
def hdrSetUsed (w : Usize) : Usize := w ||| BL_USED
/-- `BlockHeader::set_unused`'s new word: `raw_size_and_flags & !BL_USED`. -/
def hdrSetUnused (w : Usize) : Usize := w &&& ~~~BL_USED

/-- `size` reads the word down to a multiple of 4. -/
theorem hdrSize_toNat (w : Usize) : (hdrSize w).toNat = w.toNat / 4 * 4 :=
  and_not_two_pow_sub_one w 2 (by decide)

/-- `used` reads the word's lowest bit. -/
theorem hdrUsed_eq (w : Usize) : hdrUsed w = decide (w.toNat % 2 = 1) := by
  have e : (w &&& BL_USED).toNat = w.toNat % 2 := by
    have : BL_USED.toNat = 2^1 - 1 := rfl
    rw [BitVec.toNat_and, this, Nat.and_two_pow_sub_one_eq_mod]
  by_cases hz : w &&& BL_USED = 0
  · have h0 : w.toNat % 2 = 0 := by rw [← e, hz]; rfl
    simp only [hdrUsed, hz, bne_self_eq_false]
    simp only [h0]; decide
  · have h1 : w.toNat % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one w.toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by rw [e, h]; rfl)) hz
      · exact h
    simp only [hdrUsed, bne_iff_ne, ne_eq, hz, not_false_eq_true, h1, decide_true]

/-- `set_size`'s word, as a number: the size plus the old flag bits, for a size that is a
multiple of 4 (`set_size`'s `debug_assert!`). -/
theorem hdrSetSize_toNat (w s : Usize) (h : s.toNat % 4 = 0) :
    (hdrSetSize w s).toNat = s.toNat + w.toNat % 4 := by
  have e1 : (w &&& ~~~SIZE_MASK).toNat = w.toNat % 4 := by
    have : ~~~SIZE_MASK = BitVec.ofNat 64 (2^2 - 1) := by decide
    rw [this, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide),
      Nat.and_two_pow_sub_one_eq_mod]
  unfold hdrSetSize
  rw [BitVec.toNat_or, e1, Nat.or_comm]
  have hs : s.toNat = 2^2 * (s.toNat / 4) := by omega
  rw [hs, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]

/-- `set_used`'s word, as a number. -/
theorem hdrSetUsed_toNat (w : Usize) : (hdrSetUsed w).toNat = w.toNat / 2 * 2 + 1 := by
  unfold hdrSetUsed BL_USED
  rw [BitVec.toNat_or]
  have h1 : (1 : Usize).toNat = 1 := rfl
  rw [h1]
  have key : ∀ n b : Nat, b < 2 → (2^1 * n + b) ||| 1 = 2^1 * n + 1 := by
    intro n b hb
    rw [Nat.two_pow_add_eq_or_of_lt hb, Nat.or_assoc]
    have : b ||| 1 = 1 := by
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> rfl
    rw [this, ← Nat.two_pow_add_eq_or_of_lt (by decide)]
  have hw : w.toNat = 2^1 * (w.toNat / 2) + w.toNat % 2 := by omega
  rw [hw, key _ _ (Nat.mod_lt _ (by decide))]
  omega

/-- `set_unused`'s word, as a number. -/
theorem hdrSetUnused_toNat (w : Usize) : (hdrSetUnused w).toNat = w.toNat / 2 * 2 :=
  and_not_two_pow_sub_one w 1 (by decide)

/-- **The header word keeps its two fields apart.** For a size that is a multiple of 4, as
`set_size`'s `debug_assert!` requires (every block size is a multiple of 16): `set_size` writes
the size and keeps the used flag; `set_used` and `set_unused` set the flag and keep the size. -/
theorem hdr_fields (w s : Usize) (h : s.toNat % 4 = 0) :
    hdrSize (hdrSetSize w s) = s ∧ hdrUsed (hdrSetSize w s) = hdrUsed w ∧
    hdrSize (hdrSetUsed w) = hdrSize w ∧ hdrUsed (hdrSetUsed w) = true ∧
    hdrSize (hdrSetUnused w) = hdrSize w ∧ hdrUsed (hdrSetUnused w) = false := by
  have a := hdrSetSize_toNat w s h
  have b := hdrSetUsed_toNat w
  have c := hdrSetUnused_toNat w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq; rw [hdrSize_toNat, a]; omega
  · rw [hdrUsed_eq, hdrUsed_eq, a]; congr 1; apply propext; omega
  · apply BitVec.eq_of_toNat_eq; rw [hdrSize_toNat, hdrSize_toNat, b]; omega
  · rw [hdrUsed_eq, b]; simp only [decide_eq_true_eq]; omega
  · apply BitVec.eq_of_toNat_eq; rw [hdrSize_toNat, hdrSize_toNat, c]; omega
  · rw [hdrUsed_eq, c]; simp only [decide_eq_false_iff_not]; omega

/-! ### Block positions, `split_block`, `unlink` and `shift_block` -/

/-- `tree.rs` `SPLIT_REMAINDER_MIN`: `size_of::<BlockHeader>() + size_of::<FreeNode>()`. -/
def SPLIT_REMAINDER_MIN : Usize := BLOCK_HEADER + FREE_NODE

/-- `BlockHeader::mem`: `this.byte_add(size_of::<BlockHeader>())`, on the address. -/
def blockMem (bl : Usize) : Usize := bl + BLOCK_HEADER
/-- `BlockHeader::next`: `mem.byte_add(size)`, on the address. -/
def blockNext (bl size : Usize) : Usize := blockMem bl + size
/-- `BlockHeader::set_next`'s size: `next.addr() - mem.addr()`. -/
def setNextSize (bl next : Usize) : Usize := next - blockMem bl
/-- `split_block`'s split point: `bl.byte_add(size + size_of::<BlockHeader>())`. -/
def splitPoint (bl size : Usize) : Usize := bl + (size + BLOCK_HEADER)

/-- `mem` and `next` do not overflow for a block that ends below `2^64`. -/
theorem blockNext_toNat (bl s : Usize) (h : bl.toNat + 16 + s.toNat < 2^64) :
    (blockMem bl).toNat = bl.toNat + 16 ∧ (blockNext bl s).toNat = bl.toNat + 16 + s.toNat := by
  have hm : (blockMem bl).toNat = bl.toNat + 16 := by
    unfold blockMem; rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by
      show bl.toNat + 16 < 2^64; omega)
  refine ⟨hm, ?_⟩
  unfold blockNext; rw [BitVec.toNat_add, hm]; exact Nat.mod_eq_of_lt h

/-- `block.rs` `ptr_get_block_header` and `FreeNode::get_block`:
`ptr.byte_sub(size_of::<BlockHeader>())`, on the address. -/
def headerOf (mem : Usize) : Usize := mem - BLOCK_HEADER

/-- `ptr_get_block_header` and `get_block` give back the header of the payload `mem` returned,
and their subtraction does not underflow. -/
theorem headerOf_blockMem (bl : Usize) (h : bl.toNat + 16 < 2^64) :
    headerOf (blockMem bl) = bl ∧ (blockMem bl).toNat - 16 = bl.toNat ∧
    16 ≤ (blockMem bl).toNat := by
  have hm := (blockNext_toNat bl 0 (by simp; omega)).1
  refine ⟨?_, by omega, by omega⟩
  unfold headerOf blockMem; exact BitVec.add_sub_cancel bl BLOCK_HEADER

/-- `set_next`'s subtraction does not underflow when its target is at or after the block's
payload (`set_next`'s `debug_assert!`). -/
theorem setNextSize_toNat (bl nx : Usize) (h : bl.toNat + 16 ≤ nx.toNat) :
    (setNextSize bl nx).toNat = nx.toNat - (bl.toNat + 16) := by
  have hm := (blockNext_toNat bl 0 (by have := nx.isLt; simp; omega)).1
  unfold setNextSize; rw [BitVec.toNat_sub, hm]; have := nx.isLt; omega

/-- The split test `size + SPLIT_REMAINDER_MIN` (in `alloc`, `alloc_aligned`, `realloc`,
`realloc_aligned` and `resize`) does not overflow for a normalized size (`normalizeSize_spec`:
at most `MAX_ALLOCATION + 16`). -/
theorem splitTest_toNat (n : Usize) (h : n.toNat ≤ MAX_ALLOCATION.toNat + 16) :
    (n + SPLIT_REMAINDER_MIN).toNat = n.toNat + 56 := by
  rw [MAX_ALLOCATION_toNat] at h
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by
    show n.toNat + 56 < 2^64; omega)

/-- **`split_block` cuts a block in two.** Given `split_block`'s precondition
`size + SPLIT_REMAINDER_MIN ≤ BlockHeader::size(bl)` and a block that ends below `2^64`:
`size + size_of::<BlockHeader>()` (the last conjunct) and the split point do not overflow, and
`link_after`'s two `set_next`s leave `bl` with `size` bytes and the new block at the split point
with the rest, `s - size - 16 ≥ 40` (room for a `FreeNode`), ending where `bl` ended. -/
theorem split_spec (bl s n : Usize) (hfit : n.toNat + 56 ≤ s.toNat)
    (hend : bl.toNat + 16 + s.toNat < 2^64) :
    (splitPoint bl n).toNat = bl.toNat + 16 + n.toNat ∧
    setNextSize bl (splitPoint bl n) = n ∧
    (setNextSize (splitPoint bl n) (blockNext bl s)).toNat = s.toNat - n.toNat - 16 ∧
    40 ≤ (setNextSize (splitPoint bl n) (blockNext bl s)).toNat ∧
    blockNext (splitPoint bl n) (setNextSize (splitPoint bl n) (blockNext bl s)) =
      blockNext bl s ∧
    (n + BLOCK_HEADER).toNat = n.toNat + 16 := by
  have hin : (n + BLOCK_HEADER).toNat = n.toNat + 16 := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by show n.toNat + 16 < 2^64; omega)
  have hsp : (splitPoint bl n).toNat = bl.toNat + 16 + n.toNat := by
    unfold splitPoint
    rw [BitVec.toNat_add, hin, Nat.mod_eq_of_lt (by omega)]; omega
  have hnx := (blockNext_toNat bl s hend).2
  have hr := setNextSize_toNat (splitPoint bl n) (blockNext bl s) (by omega)
  refine ⟨hsp, ?_, by omega, by omega, ?_, hin⟩
  · apply BitVec.eq_of_toNat_eq
    rw [setNextSize_toNat _ _ (by omega), hsp]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [(blockNext_toNat _ _ (by omega)).2, hr, hsp, hnx]; omega

/-- **`BlockHeader::unlink` (`Tree::merge`) joins two blocks.** For a block `t` right after `p`
(`p`'s `next`), ending below `2^64`: `set_next(prev, next)` gives `p` the size
`ps + 16 + ts` (its own, `t`'s header and `t`'s payload), and `p` then ends where `t` ended. -/
theorem merge_spec (p ps t ts : Usize) (ht : t.toNat = p.toNat + 16 + ps.toNat)
    (hend : t.toNat + 16 + ts.toNat < 2^64) :
    (setNextSize p (blockNext t ts)).toNat = ps.toNat + 16 + ts.toNat ∧
    blockNext p (setNextSize p (blockNext t ts)) = blockNext t ts := by
  have hnx := (blockNext_toNat t ts hend).2
  have hm := setNextSize_toNat p (blockNext t ts) (by omega)
  refine ⟨by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [(blockNext_toNat _ _ (by omega)).2, hm, hnx]; omega

/-- **`shift_block` moves a boundary.** For a block `bl` right after `p`, of size `s`, ending
below `2^64`, and an offset `o ≤ s` (`shift_block`'s precondition): `unlink` gives `p` the
size `ps + 16 + s`; the shifted header `bl + o` does not overflow; `link_after` then gives it
`s - o` bytes and `p` the `ps + o` bytes before it, and the shifted block ends where `bl`
ended. -/
theorem shift_spec (p ps bl s o : Usize) (hbl : bl.toNat = p.toNat + 16 + ps.toNat)
    (ho : o.toNat ≤ s.toNat) (hend : bl.toNat + 16 + s.toNat < 2^64) :
    (bl + o).toNat = bl.toNat + o.toNat ∧
    (setNextSize (bl + o) (blockNext p (setNextSize p (blockNext bl s)))).toNat =
      s.toNat - o.toNat ∧
    (setNextSize p (bl + o)).toNat = ps.toNat + o.toNat ∧
    blockNext (bl + o) (setNextSize (bl + o) (blockNext p (setNextSize p (blockNext bl s)))) =
      blockNext bl s := by
  obtain ⟨-, hlink⟩ := merge_spec p ps bl s hbl hend
  have hnx := (blockNext_toNat bl s hend).2
  have hsh : (bl + o).toNat = bl.toNat + o.toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  rw [hlink]
  have hr := setNextSize_toNat (bl + o) (blockNext bl s) (by omega)
  refine ⟨hsh, by omega, ?_, ?_⟩
  · rw [setNextSize_toNat _ _ (by omega), hsh]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [(blockNext_toNat _ _ (by omega)).2, hr, hsh, hnx]; omega

/-! ### The alignment offsets and the address bound -/

/-- `align.rs` `align_up`: `ptr.map_addr(|addr| round_up(addr, align))`, on the address. -/
def alignUp (addr align : Usize) : Usize := roundUp addr align

/-- The alignment offset of `extract_aligned` (its cached block), `alloc_aligned` and
`realloc_aligned`: `align_up(mem, alignment).addr() - mem.addr()`. `extract_aligned`'s walk
computes `round_up(addr, alignment) - addr` on a node's address, which is its block's `mem`:
the same expression. -/
def alignmentOffs (mem align : Usize) : Usize := alignUp mem align - mem

private theorem roundUp_toNat_mod (v : Usize) (k : Nat) (hk : k < 64) :
    (roundUp v (BitVec.ofNat 64 (2^k))).toNat = (v.toNat + (2^k - 1)) % 2^64 / 2^k * 2^k := by
  have hpk : 2^k ≤ 2^63 := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < 2^k := Nat.two_pow_pos k
  have hsub : BitVec.ofNat 64 (2^k) - 1 = BitVec.ofNat 64 (2^k - 1) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (1 : Usize).toNat = 1 := rfl
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h1]
    rw [Nat.mod_eq_of_lt (by omega : 2^k < 2^64), Nat.mod_eq_of_lt (by omega : 2^k - 1 < 2^64)]
    omega
  unfold roundUp
  rw [hsub, and_not_two_pow_sub_one _ k hk, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2^k - 1 < 2^64)]

/-- **The alignment offset.** For an alignment `2^k` (every alignment at or below
`MAX_ALLOCATION` has `k < 64`), at any address: the offset is less than the alignment and lands
on a multiple of it. This holds even where `align_up`'s address wraps (`alignUp_spec` is what
the address bound adds): the wrapped address is 0, a multiple of `2^k`, and the wrapped
subtraction gives the distance to `2^64`. That is the release build's value; a debug build
panics there, on `round_up`'s addition, which `alignUp_spec` rules out below `2^63`. -/
theorem alignmentOffs_spec (mem : Usize) (k : Nat) (hk : k < 64) :
    (alignmentOffs mem (BitVec.ofNat 64 (2^k))).toNat < 2^k ∧
    (mem.toNat + (alignmentOffs mem (BitVec.ofNat 64 (2^k))).toNat) % 2^k = 0 := by
  have hpk : 2^k ≤ 2^63 := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < 2^k := Nat.two_pow_pos k
  have hlt := mem.isLt
  have hr := roundUp_toNat_mod mem k hk
  have ho : (alignmentOffs mem (BitVec.ofNat 64 (2^k))).toNat =
      (2^64 - mem.toNat + (roundUp mem (BitVec.ofNat 64 (2^k))).toNat) % 2^64 := by
    unfold alignmentOffs alignUp; rw [BitVec.toNat_sub]
  by_cases hw : mem.toNat + (2^k - 1) < 2^64
  · obtain ⟨h0, hge, hlt'⟩ := roundUp_spec mem k hk hw
    have hrlt := (roundUp mem (BitVec.ofNat 64 (2^k))).isLt
    have hoe : (alignmentOffs mem (BitVec.ofNat 64 (2^k))).toNat =
        (roundUp mem (BitVec.ofNat 64 (2^k))).toNat - mem.toNat := by rw [ho]; omega
    refine ⟨by omega, ?_⟩
    rw [hoe, show mem.toNat + ((roundUp mem (BitVec.ofNat 64 (2^k))).toNat - mem.toNat) =
      (roundUp mem (BitVec.ofNat 64 (2^k))).toNat by omega]
    exact h0
  · have hs : (mem.toNat + (2^k - 1)) % 2^64 < 2^k := by omega
    have hr0 : (roundUp mem (BitVec.ofNat 64 (2^k))).toNat = 0 := by
      rw [hr, Nat.div_eq_of_lt hs, Nat.zero_mul]
    have hoe : (alignmentOffs mem (BitVec.ofNat 64 (2^k))).toNat = 2^64 - mem.toNat := by
      rw [ho, hr0]; omega
    refine ⟨by omega, ?_⟩
    rw [hoe, show mem.toNat + (2^64 - mem.toNat) = 2^64 by omega]
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega))

/-- **The offset is less than the alignment**, for any alignment but 0: a power of two or not. It
is all `extract_aligned`'s walk needs; for a power of two, the offset also lands on a multiple
(`alignmentOffs_spec`). -/
theorem alignmentOffs_lt (mem align : Usize) (h : align ≠ 0) :
    (alignmentOffs mem align).toNat < align.toNat := by
  have hsplit : ∀ w m : Usize, w = (w &&& m) + (w &&& ~~~m) := fun w m => by
    rw [BitVec.add_eq_or_of_and_eq_zero]
    · ext i hi; simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not]
      cases w[i] <;> cases m[i] <;> rfl
    · ext i hi; simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
      cases w[i] <;> cases m[i] <;> rfl
  have h0 : align.toNat ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
  have hm : (align - 1).toNat = align.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by show 1 ≤ _; omega))]; rfl
  have hle : ((mem + (align - 1)) &&& (align - 1)).toNat ≤ (align - 1).toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_right
  have e : alignmentOffs mem align = (align - 1) - ((mem + (align - 1)) &&& (align - 1)) := by
    have := hsplit (mem + (align - 1)) (align - 1)
    unfold alignmentOffs alignUp roundUp
    generalize (mem + (align - 1)) &&& ~~~(align - 1) = x at this ⊢
    generalize (mem + (align - 1)) &&& (align - 1) = y at this ⊢
    generalize align - 1 = z at this ⊢
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat this
    simp only [BitVec.toNat_add, BitVec.toNat_sub] at this ⊢
    omega
  rw [e, BitVec.toNat_sub_of_le (BitVec.le_def.2 hle)]; omega

/-- **`align_up`'s address, from the address bound.** For an address below `2^63` and an
alignment `2^k` with `k < 64`: `round_up`'s addition does not overflow (no debug panic), and
`align_up`'s address is the address plus the offset, at or above it, so the offset's
subtraction does not underflow. -/
theorem alignUp_spec (mem : Usize) (k : Nat) (hk : k < 64) (hmem : mem.toNat < 2^63) :
    mem.toNat + (2^k - 1) < 2^64 ∧
    (alignUp mem (BitVec.ofNat 64 (2^k))).toNat =
      mem.toNat + (alignmentOffs mem (BitVec.ofNat 64 (2^k))).toNat := by
  have hpk : 2^k ≤ 2^63 := Nat.pow_le_pow_right (by decide) (by omega)
  have hfit : mem.toNat + (2^k - 1) < 2^64 := by omega
  obtain ⟨-, hge, -⟩ := roundUp_spec mem k hk hfit
  refine ⟨hfit, ?_⟩
  unfold alignmentOffs alignUp at *
  rw [BitVec.toNat_sub]; have := mem.isLt; omega

/-- `alignUp_spec` needs the address bound: at `2^63 + 16`, with alignment `2^63`, `round_up`'s
addition overflows (a panic in a debug build) and `align_up`'s address wraps to 0. The offset
itself, `2^63 - 16`, is still right (`alignmentOffs_spec`). -/
theorem alignUp_needs_addrBound :
    let mem : Usize := BitVec.ofNat 64 (2^63 + 16)
    (alignUp mem (BitVec.ofNat 64 (2^63))).toNat ≠
      mem.toNat + (alignmentOffs mem (BitVec.ofNat 64 (2^63))).toNat := by
  decide

/-- For a `mem` that is a multiple of `2^j`, the offset is one too, whatever the alignment, a power
of two or not: the sum `mem + (align - 1)` has the `j` low bits of `align - 1`, which the mask
clears. -/
theorem alignmentOffs_modPow (mem align : Usize) {j : Nat} (hj : j ≤ 64)
    (h : mem.toNat % 2 ^ j = 0) : (alignmentOffs mem align).toNat % 2 ^ j = 0 := by
  have low : ∀ x : Usize, (x.setWidth j).toNat = x.toNat % 2 ^ j := fun x =>
    BitVec.toNat_setWidth ..
  have hm : mem.setWidth j = 0#j := BitVec.eq_of_toNat_eq (by rw [low, h]; simp)
  have hup : (alignUp mem align).setWidth j = 0#j := by
    unfold alignUp roundUp
    rw [BitVec.setWidth_and, BitVec.setWidth_add _ _ hj, BitVec.setWidth_not hj, hm]
    simp
  have := congrArg (BitVec.setWidth j) (BitVec.sub_add_cancel (alignUp mem align) mem)
  rw [BitVec.setWidth_add _ _ hj, hm, hup, BitVec.add_zero] at this
  rw [← low]
  exact congrArg BitVec.toNat this

/-- For a `mem` that is a multiple of 16 (every block's is), the offset is a multiple of 16,
whatever the alignment (`alignmentOffs_modPow`). -/
theorem alignmentOffs_mod16 (mem align : Usize) (h16 : mem.toNat % 16 = 0) :
    (alignmentOffs mem align).toNat % 16 = 0 :=
  alignmentOffs_modPow mem align (j := 4) (by decide) h16

/-- **Why an arena's first block moves at most once, by 32 bytes** (`alignBlock_spec`). Its payload
starts 32 bytes after the base, a multiple of 64, and a shift is of 1 to 55 bytes. A payload that is
a multiple of 32 and is shifted at all was 32 bytes past a multiple of 64, and moves by 32 bytes, to
one: it is not shifted again. This holds whatever the alignment. -/
theorem alignedShift_front (mem align : Usize) (h32 : mem.toNat % 32 = 0)
    (h0 : 0 < (alignmentOffs mem align).toNat) (h56 : (alignmentOffs mem align).toNat < 56) :
    mem.toNat % 64 = 32 ∧ (alignmentOffs mem align).toNat = 32 := by
  have h5 := alignmentOffs_modPow mem align (j := 5) (by decide) h32
  have h6 := alignmentOffs_modPow mem align (j := 6) (by decide)
  omega

/-- **The fit test `size + alignment_offs`** (`extract_aligned`, `alloc_aligned`'s
`debug_assert!`, `realloc_aligned`) does not overflow once `alloc_aligned`'s guard has passed
(`alloc_aligned_guard`; `realloc_aligned` has the same guard), the offset being less than the
alignment. And a block bigger than `size + alignment`, as `extract_aligned`'s upper bound
returns, always fits. -/
theorem alignedFit (size align o : Usize) (hg : size.toNat + align.toNat ≤ MAX_ALLOCATION.toNat)
    (ho : o.toNat < align.toNat) :
    (size + o).toNat = size.toNat + o.toNat ∧
    ∀ s : Nat, size.toNat + align.toNat < s → size.toNat + o.toNat ≤ s := by
  rw [MAX_ALLOCATION_toNat] at hg
  refine ⟨?_, fun s hs => by omega⟩
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by omega)

/-- **`alloc_aligned` and `realloc_aligned` split the padding off** when the offset is at least
`SPLIT_REMAINDER_MIN`: for a block of `s ≥ size + o` bytes (in `realloc_aligned`, the merged
block), a normalized size of at least 40 (`normalizeSize_spec`) and an offset that is a multiple
of 16, `alignment_offs - size_of::<BlockHeader>()` does not underflow, is a multiple of 16 and
meets `split_block`'s precondition, and the block after the padding has `s - o ≥ size` bytes. By
`split_spec`, that block's payload is `o` bytes after the old one. -/
theorem alignedSplit_spec (s n : Nat) (o : Usize) (hn : 40 ≤ n) (hfit : n + o.toNat ≤ s)
    (h56 : 56 ≤ o.toNat) (h16 : o.toNat % 16 = 0) :
    (o - BLOCK_HEADER).toNat = o.toNat - 16 ∧ (o.toNat - 16) % 16 = 0 ∧
    (o.toNat - 16) + 56 ≤ s ∧ s - (o.toNat - 16) - 16 = s - o.toNat ∧ n ≤ s - o.toNat := by
  refine ⟨?_, by omega, by omega, by omega, by omega⟩
  rw [BitVec.toNat_sub]; have : BLOCK_HEADER.toNat = 16 := rfl; rw [this]; omega

/-- `alignedSplit_spec` needs the size to be at least 40: with nothing to keep, an offset of 64
in a 64-byte block leaves no room for the split's remainder. -/
theorem alignedSplit_needs_minBlock :
    ∃ s n o : Nat, n + o ≤ s ∧ 56 ≤ o ∧ o % 16 = 0 ∧ ¬ (o - 16) + 56 ≤ s :=
  ⟨64, 0, 64, by decide, by decide, by decide, by decide⟩

/-- **`alloc_aligned` and `realloc_aligned` shift the block** when the offset is positive but below
`SPLIT_REMAINDER_MIN`: a multiple of 16, the gap is 16, 32 or 48 bytes, within the block
(`shift_block`'s precondition), and the shifted block (`shift_spec`) keeps at least `size`
bytes. -/
theorem alignedShift_spec (s n o : Nat) (hfit : n + o ≤ s) (h0 : 0 < o) (h56 : o < 56)
    (h16 : o % 16 = 0) :
    (o = 16 ∨ o = 32 ∨ o = 48) ∧ o ≤ s ∧ n ≤ s - o := by omega

/-! ### The neighbour sums of `realloc`, `realloc_aligned` and `resize` -/

/-- `realloc`'s and `realloc_aligned`'s `next_size` and `prev_size`:
`if used { 0 } else { BlockHeader::size(b) + size_of::<BlockHeader>() }`. -/
def neighbourSize (used : Bool) (size : Usize) : Usize := if used then 0 else size + BLOCK_HEADER

/-- **`realloc`'s and `realloc_aligned`'s neighbour sums do not overflow.** For three
consecutive blocks `p`, `bl`, `nx` whose last ends below `2^64`: `next_size`, `prev_size`,
`bl_size + next_size` and `bl_size + prev_size + next_size` (in the Rust's order) are their
mathematical values. A free neighbour's term is its size plus its header, so the tests compare
against the size the merges produce (`merge_spec`). -/
theorem reallocSums_spec (p ps bl bs nx ns : Usize) (up un : Bool)
    (hbl : bl.toNat = p.toNat + 16 + ps.toNat) (hnx : nx.toNat = bl.toNat + 16 + bs.toNat)
    (hend : nx.toNat + 16 + ns.toNat < 2^64) :
    (neighbourSize un ns).toNat = (if un then 0 else ns.toNat + 16) ∧
    (neighbourSize up ps).toNat = (if up then 0 else ps.toNat + 16) ∧
    (bs + neighbourSize un ns).toNat = bs.toNat + (if un then 0 else ns.toNat + 16) ∧
    (bs + neighbourSize up ps + neighbourSize un ns).toNat =
      bs.toNat + (if up then 0 else ps.toNat + 16) + (if un then 0 else ns.toNat + 16) := by
  have hb : BLOCK_HEADER.toNat = 16 := rfl
  have hn : (neighbourSize un ns).toNat = (if un then 0 else ns.toNat + 16) := by
    unfold neighbourSize
    cases un
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, hb]
      exact Nat.mod_eq_of_lt (by omega)
    · rfl
  have hp : (neighbourSize up ps).toNat = (if up then 0 else ps.toNat + 16) := by
    unfold neighbourSize
    cases up
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, hb]
      exact Nat.mod_eq_of_lt (by omega)
    · rfl
  have hnle : (if un then 0 else ns.toNat + 16) ≤ ns.toNat + 16 := by split <;> omega
  have hple : (if up then 0 else ps.toNat + 16) ≤ ps.toNat + 16 := by split <;> omega
  have h2 : (bs + neighbourSize un ns).toNat = bs.toNat + (if un then 0 else ns.toNat + 16) := by
    rw [BitVec.toNat_add, hn]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hn, hp, h2, ?_⟩
  have h3 : (bs + neighbourSize up ps).toNat = bs.toNat + (if up then 0 else ps.toNat + 16) := by
    rw [BitVec.toNat_add, hp]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, h3, hn]; exact Nat.mod_eq_of_lt (by omega)

/-- `resize`'s sum `bl_size + next_size + size_of::<BlockHeader>()`, where `next_size` is the
next block's raw size, does not overflow for two consecutive blocks ending below `2^64`. -/
theorem resizeSum_toNat (bl bs nx ns : Usize) (hnx : nx.toNat = bl.toNat + 16 + bs.toNat)
    (hend : nx.toNat + 16 + ns.toNat < 2^64) :
    (bs + ns + BLOCK_HEADER).toNat = bs.toNat + ns.toNat + 16 := by
  have hb : BLOCK_HEADER.toNat = 16 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_add, hb,
    Nat.mod_eq_of_lt (a := bs.toNat + ns.toNat) (by omega), Nat.mod_eq_of_lt (by omega)]

/-- **Growing into the previous block moves the payload down.** `realloc` and
`realloc_aligned` grow into a free previous block `p` only after growing into the next block
alone fell short (`bl_size + next_size < size`) while the previous block, its header and the
next block suffice (`size + alignment_offs ≤ bl_size + prev_size + next_size`, the offset 0 for
`realloc`). So the offset is less than `prev_size`, and the new payload `p + 16 + offset` starts
below the old one, `bl + 16`, whether or not the old one is aligned. -/
theorem prevMove_below (p ps bl bs nsz n o : Nat) (hbl : bl = p + 16 + ps)
    (hnext : bs + nsz < n) (hfit : n + o ≤ bs + (ps + 16) + nsz) : p + 16 + o < bl + 16 := by
  omega

/-- `prevMove_below` needs the failed test of the next block alone: without it, a large
next block lets the offset reach past the previous block. -/
theorem prevMove_below_needs_nextShort :
    ∃ p ps bl bs nsz n o : Nat, bl = p + 16 + ps ∧ n + o ≤ bs + (ps + 16) + nsz ∧
      ¬ p + 16 + o < bl + 16 :=
  ⟨0, 48, 64, 48, 1000, 100, 112, rfl, by decide, by decide⟩

/-! ### `purge`: `whole_arena` and `min_purgeable` -/

/-- `whole_arena`'s `mem_end`: `bl.mem().byte_add(bl_size).byte_add(size_of::<BlockHeader>())`,
on the address. -/
def wholeArenaEnd (bl bs : Usize) : Usize := blockNext bl bs + BLOCK_HEADER

/-- **`whole_arena`'s span.** For a block `bl` right after the arena's front fence at `base`
(whose size `f` is 0, or what `shift` gave it), ending below `2^64` with the end fence's
header: `mem_end` does not overflow, `mem_end - mem_start` does not underflow, and the span is
the two fences' headers, the front fence's payload, `bl`'s header and payload: `48 + f + bs`. -/
theorem wholeArena_spec (base f bl bs : Usize) (hbl : bl.toNat = base.toNat + 16 + f.toNat)
    (hend : bl.toNat + 16 + bs.toNat + 16 < 2^64) :
    (wholeArenaEnd bl bs).toNat = bl.toNat + 16 + bs.toNat + 16 ∧
    (wholeArenaEnd bl bs - base).toNat = 48 + f.toNat + bs.toNat := by
  have hnx := (blockNext_toNat bl bs (by omega)).2
  have he : (wholeArenaEnd bl bs).toNat = bl.toNat + 16 + bs.toNat + 16 := by
    unfold wholeArenaEnd
    have hb : BLOCK_HEADER.toNat = 16 := rfl
    rw [BitVec.toNat_add, hnx, hb]; exact Nat.mod_eq_of_lt hend
  refine ⟨he, ?_⟩
  rw [BitVec.toNat_sub, he]; have := base.isLt; omega

/-- `add_block`'s end fence: `mem.byte_add(size - size_of::<BlockHeader>())`, on the address. -/
def addBlockEndFence (mem size : Usize) : Usize := mem + (size - BLOCK_HEADER)

/-- **`add_block` lays out a fresh arena.** For a mapping of `size ≥ 48` bytes at `mem` (its
contract: at least three headers), ending below `2^64`: the end fence's subtraction and offset
do not overflow, it is the mapping's last 16 bytes, and `set_next(real_front, end_fence)` gives
the free block `real_front`, after the front fence `fence0`, `size - 48` bytes, ending at the end
fence. With `real_front` at `mem + 16` and a front fence of size 0, `wholeArena_spec`'s
hypotheses hold, and `whole_arena` spans the mapping: `48 + 0 + (size - 48)`. -/
theorem addBlock_spec (mem size : Usize) (h48 : 48 ≤ size.toNat)
    (hend : mem.toNat + size.toNat < 2^64) :
    (size - BLOCK_HEADER).toNat = size.toNat - 16 ∧
    (addBlockEndFence mem size).toNat + 16 = mem.toNat + size.toNat ∧
    (setNextSize (blockMem mem) (addBlockEndFence mem size)).toNat = size.toNat - 48 ∧
    blockNext (blockMem mem) (setNextSize (blockMem mem) (addBlockEndFence mem size)) =
      addBlockEndFence mem size := by
  have hb : BLOCK_HEADER.toNat = 16 := rfl
  have hs : (size - BLOCK_HEADER).toNat = size.toNat - 16 := by
    rw [BitVec.toNat_sub, hb]; have := size.isLt; omega
  have he : (addBlockEndFence mem size).toNat = mem.toNat + size.toNat - 16 := by
    unfold addBlockEndFence
    rw [BitVec.toNat_add, hs, Nat.mod_eq_of_lt (a := mem.toNat + (size.toNat - 16)) (by omega)]
    omega
  have hrf := (blockNext_toNat mem 0 (by simp; omega)).1
  have hn := setNextSize_toNat (blockMem mem) (addBlockEndFence mem size) (by omega)
  refine ⟨hs, by omega, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [(blockNext_toNat _ _ (by omega)).2, hn, hrf, he]; omega

/-- `thread_slot`: `mem.byte_add(size_of::<FreeNode>())`, on the address. -/
def threadSlot (bl : Usize) : Usize := blockMem bl + FREE_NODE

/-- `thread_slot`'s offset does not overflow, and for a payload of at least
`size_of::<FreeNode>() + size_of::<usize>()` bytes (its contract) the 8-byte slot lies inside
the block. -/
theorem threadSlot_spec (bl s : Usize) (h48 : 48 ≤ s.toNat)
    (hend : bl.toNat + 16 + s.toNat < 2^64) :
    (threadSlot bl).toNat = bl.toNat + 16 + 40 ∧
    (threadSlot bl).toNat + 8 ≤ (blockNext bl s).toNat := by
  obtain ⟨hm, hn⟩ := blockNext_toNat bl s hend
  have hs : (threadSlot bl).toNat = bl.toNat + 16 + 40 := by
    unfold threadSlot; rw [BitVec.toNat_add, hm]; exact Nat.mod_eq_of_lt (by
      show bl.toNat + 16 + 40 < 2^64; omega)
  exact ⟨hs, by omega⟩

/-- `tree.rs` `purge`'s `min_purgeable`:
`PAGE_SIZE - 3 * size_of::<BlockHeader>() - size_of::<FreeNode>()`. -/
def minPurgeable : Usize := PAGE_SIZE - 3 * BLOCK_HEADER - FREE_NODE

/-- `min_purgeable`'s value: its subtractions do not underflow. -/
theorem minPurgeable_toNat : minPurgeable.toNat = 65448 := by decide

/-! ### `allocated_bytes`

`tree.rs`'s counter is the total of the arenas `system_alloc` has mapped and `system_free` has not
unmapped (its doc on `Tree`); `bucket.rs`'s is the same for its pages, each `PAGE_SIZE` bytes.
The theorems state that invariant over a list of the mapped regions `(base, size)`, which the
Rust does not keep: a ghost list, standing for what the operating system has mapped. -/

/-- Two arenas `(base, size)` do not overlap. -/
def ArenaDisjoint (x y : Nat × Nat) : Prop := x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1

/-- The total size of a list of arenas `(base, size)`. -/
def totalSize (l : List (Nat × Nat)) : Nat := (l.map Prod.snd).sum

theorem totalSize_cons (x : Nat × Nat) (l : List (Nat × Nat)) :
    totalSize (x :: l) = x.2 + totalSize l := by
  simp [totalSize]

private theorem totalSize_filter (p : Nat × Nat → Bool) (l : List (Nat × Nat)) :
    totalSize l = totalSize (l.filter p) + totalSize (l.filter (fun x => !p x)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases hp : p x <;>
      simp only [List.filter_cons, hp, Bool.not_false, Bool.not_true, ↓reduceIte,
        totalSize_cons, Bool.false_eq_true] <;> omega

private theorem totalSize_le_aux (n : Nat) : ∀ (l : List (Nat × Nat)) (lo hi : Nat),
    l.length ≤ n → (∀ x ∈ l, lo ≤ x.1 ∧ x.1 + x.2 ≤ hi) → l.Pairwise ArenaDisjoint →
    totalSize l ≤ hi - lo := by
  induction n with
  | zero =>
    intro l lo hi hl _ _
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [totalSize]
  | succ n ih =>
    intro l lo hi hl hin hd
    cases l with
    | nil => simp [totalSize]
    | cons y rest =>
      have hy := hin y (by simp)
      rw [List.pairwise_cons] at hd
      obtain ⟨hyd, hrest⟩ := hd
      let p : Nat × Nat → Bool := fun x => decide (x.1 + x.2 ≤ y.1)
      have hlen : rest.length ≤ n := by simp at hl; omega
      have hL := ih (rest.filter p) lo y.1
        (Nat.le_trans (List.length_filter_le _ _) hlen)
        (fun x hx => by
          rw [List.mem_filter] at hx
          obtain ⟨hxr, hxp⟩ := hx
          have := (hin x (by simp [hxr])).1
          simp only [p, decide_eq_true_eq] at hxp
          exact ⟨this, hxp⟩)
        (hrest.sublist (List.filter_sublist))
      have hR := ih (rest.filter (fun x => !p x)) (y.1 + y.2) hi
        (Nat.le_trans (List.length_filter_le _ _) hlen)
        (fun x hx => by
          rw [List.mem_filter] at hx
          obtain ⟨hxr, hxp⟩ := hx
          have hxin := (hin x (by simp [hxr])).2
          simp only [p, Bool.not_eq_true', decide_eq_false_iff_not] at hxp
          rcases hyd x hxr with h | h
          · exact ⟨h, hxin⟩
          · exact absurd h hxp)
        (hrest.sublist (List.filter_sublist))
      rw [totalSize_cons, totalSize_filter p rest]
      omega

/-- Pairwise disjoint arenas inside `[lo, hi)` add up to at most `hi - lo`. -/
theorem totalSize_le (l : List (Nat × Nat)) (lo hi : Nat)
    (hin : ∀ x ∈ l, lo ≤ x.1 ∧ x.1 + x.2 ≤ hi) (hd : l.Pairwise ArenaDisjoint) :
    totalSize l ≤ hi - lo :=
  totalSize_le_aux l.length l lo hi (Nat.le_refl _) hin hd

/-- Removing one arena removes its size from the total. -/
theorem totalSize_erase (l : List (Nat × Nat)) (y : Nat × Nat) (hy : y ∈ l) :
    totalSize (l.erase y) + y.2 = totalSize l := by
  induction l with
  | nil => simp at hy
  | cons x l ih =>
    by_cases hxy : x = y
    · subst hxy; rw [List.erase_cons_head, totalSize_cons]; omega
    · rw [List.erase_cons_tail (by simpa using hxy), totalSize_cons, totalSize_cons]
      have : y ∈ l := by
        rcases List.mem_cons.1 hy with h | h
        · exact absurd h.symm hxy
        · exact h
      have := ih this
      omega

/-- **`system_alloc`'s `allocated_bytes + size` does not overflow.** While the counter is the
total of the mapped arenas, and the arenas, the new one included, are pairwise disjoint and
lie below `2^63` (the address bound): the sum is the new total, itself at most `2^63`. With
`s = PAGE_SIZE`, the same holds for `bucket.rs`'s page counter. -/
theorem allocated_map (l : List (Nat × Nat)) (y : Nat × Nat) (a s : Usize)
    (hin : ∀ x ∈ y :: l, x.1 + x.2 ≤ 2^63) (hd : (y :: l).Pairwise ArenaDisjoint)
    (ha : a.toNat = totalSize l) (hs : s.toNat = y.2) :
    (a + s).toNat = totalSize (y :: l) ∧ totalSize (y :: l) ≤ 2^63 := by
  have hle := totalSize_le (y :: l) 0 (2^63) (fun x hx => ⟨Nat.zero_le _, hin x hx⟩) hd
  rw [totalSize_cons] at hle ⊢
  refine ⟨?_, by omega⟩
  rw [BitVec.toNat_add, ha, hs, Nat.mod_eq_of_lt (a := totalSize l + y.2) (by omega)]
  omega

/-- `allocated_map` needs the arenas to be disjoint: two copies of a `2^63`-byte arena at 0,
each below the bound, overflow the counter. -/
theorem allocated_map_needs_disjoint :
    let l : List (Nat × Nat) := [(0, 2^63)]
    let y : Nat × Nat := (0, 2^63)
    let a : Usize := BitVec.ofNat 64 (2^63)
    (∀ x ∈ y :: l, x.1 + x.2 ≤ 2^63) ∧ a.toNat = totalSize l ∧ a.toNat = y.2 ∧
      (a + a).toNat ≠ totalSize (y :: l) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> decide

/-- **`system_free`'s `allocated_bytes - size` does not underflow**: for an arena that is
mapped, the difference is the total of the others. -/
theorem allocated_unmap (l : List (Nat × Nat)) (y : Nat × Nat) (a s : Usize) (hy : y ∈ l)
    (ha : a.toNat = totalSize l) (hs : s.toNat = y.2) :
    (a - s).toNat = totalSize (l.erase y) := by
  have := totalSize_erase l y hy
  rw [BitVec.toNat_sub, ha, hs]; have := a.isLt; omega

end Oris.Arith
