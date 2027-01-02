# The same defects in Lumberyard and O3DE

Amazon's Lumberyard engine, then its successor the Open 3D Engine (O3DE), used an allocator based on
HPHA for years ([`Cpp/NOTICE.md`](../../Cpp/NOTICE.md)). This page says what became there of each
defect of the [register](README.md). It was written on 2027-01-02 **by reading their code and commits;
nothing was run**. Versions read:

- Lumberyard: [`HphaSchema.cpp`](https://github.com/aws/lumberyard/blob/master/dev/Code/Framework/AzCore/AzCore/Memory/HphaSchema.cpp), branch `master`;
- O3DE: [`HphaAllocator.cpp`](https://github.com/o3de/o3de/blob/2610.0/Code/Framework/AzCore/AzCore/Memory/HphaAllocator.cpp), release 2610.0
  (November 2026).

| Entry | Lumberyard and O3DE |
|---|---|
| E1, sizes that wrap | No bound in `tree_alloc`: the size is rounded up as in 2007. `tree_grow` has one assertion on its own rounding |
| E2, `calloc` | The class has no `calloc` |
| E3, sized free of size 0 | The same computation, with an assertion on the index where it is used |
| E5, copy of the whole slot | The same copy. An assertion was added before it, which reports the case where it is enabled |
| E6, a tree pointer taken for a bucket one | **Hardened, and one failure fixed** (below) |
| E11, alignment lost between buckets | **Fixed, in the way Oris fixed it**: `bucket_realloc_aligned` takes the bucket of the size rounded up to the alignment |
| E12, reads before initialisation | **Unchanged**: `link_after`, `size(size_t)` and `split_block` are those of 2007. Their tree is another class, `AZStd::intrusive_multiset`, and its `setParent` keeps the old tag bits too |

## E11: two fixes that agree

Oris fixed E11 in December 2026 without knowing of Lumberyard's function. Both choose the same bucket.
They differ on a request that still fits: Oris keeps the block in place, the engines move it unless
the size is exactly the slot's. A comment there gives the reason: a later sized free would otherwise
compute the wrong bucket.

## E6: what they changed

- The marker has 64 bits, against 32, and comes from a better generator than `rand()`. By accident, a
  match is then out of the question. HPHA's comment stays: "there's a minimal chance the marker check
  is not sufficient".
- The `page` structure moved from the end of a page to its start. In the first page of an arena, the
  marker's place is then inside the first block's payload. The exact condition of our E6 entry, which
  rests on the end fence, does not carry over.
- **A failure happened.** In October 2022, O3DE's commit
  [`155266d8b9`](https://github.com/o3de/o3de/commit/155266d8b9), "Fix page reuse when an address
  switches between the small blocks and large trees", made `tree_add_block` clear the place of the
  `page` structure. The marker of a page given back was still there when its address came back as an
  arena. They already erased the marker when freeing a page; the commit also made that write
  `volatile`, presumably because the compiler removed it.

Oris is not exposed to that failure: a bucket page goes back to the operating system, and a region
newly mapped is filled with zeros. Since the fix of E6, no answer depends on the marker anyway.

## After HPHA

O3DE's development branch replaced HPHA with mimalloc in September 2026
([`34eee29711`](https://github.com/o3de/o3de/commit/34eee29711)). Release 2610.0, of November, still
has it. An
[earlier pull request](https://github.com/o3de/o3de/pull/19332) for mimalloc gives speed as its
reason. We found no mention of a defect of HPHA.
