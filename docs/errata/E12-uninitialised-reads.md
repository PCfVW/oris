# E12: bytes of a payload are read before anything initialises them

**Status:** fixed, in [Unreleased]: sites 1 to 3 in PR #57, and site 4 with E6, in PR #58
([`E6-exact-routing.md`](E6-exact-routing.md)). What follows is about sites 1 to 3. Found 2027-01-02, while writing
`split_block` in Verus to compare it with the Lean proofs. The 2007 reference has the defect, and
both ports reproduced it up to v0.3.2. The plan below was written before the code; [As
implemented](#as-implemented) says what differs.

Register entry:
[E12](README.md#e12--bytes-of-a-payload-are-read-before-anything-initialises-them).

## In one paragraph

A block's payload holds whatever the program left there. Some of those bytes may never have been
initialised: the padding of a struct, or a buffer that was allocated and never filled. When the
allocator makes a new header or a new tree node in such a payload, it updates a word that holds a
value and a few flag bits, and it keeps the old flag bits. So it reads the old word first. In Rust,
reading an integer or a pointer from uninitialised memory is undefined behaviour. No wrong result
has been observed, because the bits kept are overwritten just after, or are never used.

## The sites

| Site | Reads | Reached by | Here |
|---|---|---|---|
| 1. `link_after`, from `split_block` | the new header's `size_and_flags` | a block that is split | fixed |
| 2. `link_after`, from `shift_block` | the same | an aligned request whose gap is too small to split | fixed |
| 3. `attach_to` and `link_into_chain` | the new node's `parent` | a free block that enters the tree | fixed |
| 4. `ptr_in_bucket` | a page's index and marker | `free`, `realloc`, `resize` and `size` of a large block | fixed later, with E6 |

Site 3 was found while planning this fix, by looking for other reads of the same kind (below). It is
in the 2007 source: `tree_attach` casts the payload to a `free_node` without constructing one, and
`ptr_bits::operator=` keeps the low two bits of the old pointer. It is the easiest to reach: a free
block above 256 bytes enters the tree when a block that does not touch it is freed next, and no
request has used it in between.

Site 4 is the routing itself: the read is how the allocator tells a large block from a small one. It
has no fix as small as the others, and goes with
[E6](README.md#e6--ptr_in_bucket-can-report-a-false-positive).

## How the sites were searched for

In a scratch copy of `orisnik`, under Miri (`-Zmiri-strict-provenance -Zmiri-tree-borrows`), random
operations ran with every payload made uninitialised after each `alloc`, `realloc` and `resize`.
Each site found was fixed in the copy, and the run started again, until it found nothing. The runs
found `attach_to`; `link_into_chain` was found by reading the code next to it.

| Level | Operations | Runs | Result with sites 1 to 3 fixed |
|---|---|---|---|
| `Tree` | every operation, 2,100 in all | 3 | passes |
| `Orisnik` | every operation, `calloc` included, 2,500 in all, blocks up to 90,000 bytes | 3 | passes |
| `Orisnik`, `debug-allocator` | the same, 400 in all | 2 | passes |

The two `Orisnik` rows ran on the code of this change, with the last 64 bytes of each 64 KiB page
initialised, where site 4 reads. Without that, Miri stops at site 4. Random runs do not prove that no
other site exists.

`add_block` also reads a header it is about to write, but in memory just mapped, which the operating
system fills with zeros. That is initialised.

## Design

Write the whole word instead of updating it. Two functions are added to each port, used only where a
header or a node is created:

```rust
/// As `set_next`, for a header being created: both flag bits are clear.
unsafe fn init_next(this: *mut BlockHeader, next: *mut BlockHeader);   // block.rs
/// As `set_parent_ptr`, for a node being created: both tag bits are clear.
unsafe fn init_parent(this: *mut NodeBase, val: *mut NodeBase);        // rbtree.rs
```

- `link_after` calls `init_next` on the new header. `attach_to` and `link_into_chain` call
  `init_parent` on the new node. Every other step, and the order of the writes, stays.
- `orisnitsa` gets `initNext` and `initParent`, used at the same places.
- This is one read less and no write more. Fixing `link_after` itself, and not its two callers,
  covers any later caller.

What changes in memory: after a split or a shift, bit 1 of the new header is 0, where it was a
leftover bit. Nothing reads that bit. For a tree node nothing changes, since `attach_to` and
`link_into_chain` set both tag bits after the pointer.

**Trace-visible:** expected no. No event, size or choice depends on either. The oracle then needs no
patch, and no record changes. Checked by replaying the corpus on both ports.

**Versioning:** a patch-level fidelity fix: no request that worked before behaves differently.

## Commits

1. `docs(errata): plan the E12 fix`: this file, and the third site in the register.
2. `fix: a new header or tree node no longer reads the bytes it replaces (E12)`: both ports, their
   tests and the Lean model together, as the cross-port invariant asks.
3. `docs: E12's first three sites fixed`: register, this file, `CHANGELOG.md`.
4. `chore: consistency pass on the E12 fix`: a fresh reviewer, given the 2007 source, both ports, the
   model and the conventions.

## Verification

- **Rust:** one Miri test per site, each failing when its own fix is undone; random operations on
  `Tree` with uninitialised payloads; a plain test that the new header's flag bits are clear over
  bytes of `0xFF`, which fails without the fix in any build. Then every gate of `Rust/CLAUDE.md`.
- **Zig:** no tool shows such a read. The `0xFF` test is the same, for the header; for the node, a
  test that its `parent` word does not depend on the old bytes. Then every gate of `Zig/CLAUDE.md`.
- **Lean:** `linkAfter` and the two node functions write the whole word. New theorems state that
  their results do not depend on what the new header or node held. The existing theorems keep their
  statements. Then every gate of `Lean/CLAUDE.md`.
- **Corpus:** every trace replays to its record on both ports and on the model, unchanged.

## Risks

- A Lean proof may use that `link_after` keeps the new header's `used` bit (`linkAfter_reads` states
  it). Both callers clear that bit just after, so no conclusion should depend on it.
- A test of uninitialised bytes may pass for a wrong reason, such as a fill that initialises them.
  Undoing each fix in turn checks that.

## As implemented

- **No record changed**: the 20 traces replay byte for byte on both ports and on the Lean model. The
  oracle has no patch for E12, and keeps HPHA's code.
- **Each fix was undone in turn**, in a copy, under Miri. Undoing it in `link_after` fails the split
  and the shift test, and the plain test of the flag bits; in `attach_to`, the insertion and the
  split test; in `link_into_chain`, the chained insertion test. The random test fails for each. In
  Zig, the plain test finds 35 for 32, both leftover bits.
- **In Zig, nothing would show the node's fix undone.** `attachTo` and `linkIntoChain` leave the same
  node with `setParentPtr` as with `initParent`, since both tag bits are set next: no test of the
  result, and no record, can differ. A test checks `initParent` on its own, in both ports. In Rust,
  Miri also sees the read.
- **The first random test missed `link_into_chain`**: with that fix alone undone, it still passed,
  because two free blocks rarely had the same size. Half of its requests now have one size, and it
  fails when any of the three is undone.
- **Lean:** one existing statement changed: `linkAfter_reads` now says that the new header is
  unused, where it said that its flag was kept. No other theorem needed a change. The new ones are
  `linkAfter_congr`, `attachTo_congr` and `linkIntoChain_congr`. Only the first tells the fixed code
  from HPHA's. The other two hold of both: in a scratch file, `attach_to` and `link` written as HPHA
  has them are proven equal to ours, for every heap and every node. That a result does not depend on a
  word is weaker than that the word is not read, and the model cannot state the second.
- **The review** (a fresh reader, given the 2007 source, both ports, the model and the conventions)
  found no other site and no error in the fix. It found that two reproducers in the register did not
  reproduce (the word read was not padding), that `linkAfter_congr` had four conditions it does not
  need, that the other two theorems were presented as a result of the fix, that the Zig test of a new
  node passed without the fix, and that the setters the fix relies on still asked for an initialised
  header or node. All are corrected. The setters' contracts now say that they read nothing, so that
  a later change that adds a read breaks a written rule.

## Not in this change

Site 4 and E6; the bucket path's own words, where the search found nothing; any change to the
reference under `Cpp/`.
