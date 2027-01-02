# E6: telling a small block from a large one, exactly

**Status:** planned 2027-01-02. This change fixes E6, and the last of the four reads of E12. The 2007
reference has both defects, and both ports reproduced them up to v0.3.2.

Register entries: [E6](README.md#e6--ptr_in_bucket-can-report-a-false-positive),
[E12](README.md#e12--bytes-of-a-payload-are-read-before-anything-initialises-them).

## In one paragraph

Given a pointer alone, the allocator must know whether it is a small block (a slot of a bucket page)
or a large one (a block of the tree). HPHA rounds the pointer down to 64 KiB, and reads an index and
a marker in the last 32 bytes of that page. In a bucket page they are there. In a large block, those
bytes can be the program's own data. They can match by accident or by design, and then the allocator
treats a large block as a small one (E6). If the program never initialised them, reading them is
undefined behaviour (E12). From this change on, the allocator keeps a table of its bucket pages, and
looks the pointer's page up in it.

## The options, measured

- **A. HPHA's test.** Both defects stay.
- **B. A table of the bucket pages** (chosen): a hash table of page addresses, in an OS mapping of
  its own.
- **C. One reserved address range** for every bucket page (64 GiB in the trial): a comparison of
  addresses. It needs reserving and committing memory on each platform, for each allocator, and
  limits small allocations to the range.

MEASURED 2027-01-02 on scratch copies of `orisnik`, Ryzen 9 5950X, under Windows 11, and under Linux
in WSL 2 on the same machine. B and C both reproduce the 20 records on both systems. The change in
time against A is given (negative is faster), as the median of 4 runs for the traces of
`benchmarks/`, of 5 for the rest. "A again" is A measured twice: it shows the noise.

| | B, Windows | C, Windows | A again | B, Linux | C, Linux | A again |
|---|---|---|---|---|---|---|
| `planner` | +2.9 % | -20.0 % | -3.9 % | +0.8 % | -6.3 % | -0.6 % |
| `parser` | +0.1 % | -12.7 % | -0.8 % | -0.5 % | -3.9 % | -0.8 % |
| the five synthetic traces | -0.5 to +3.9 % | -14.5 to +0.6 % | -1.1 to +1.1 % | -0.9 to +1.4 % | -2.4 to +2.2 % | -2.7 to +1.5 % |
| `alloc` then `free` of 64 bytes, repeated | +13.3 % (4.9 to 5.5 ns) | +9.2 % | +0.2 % | +18.2 % (4.2 to 5.0 ns) | +4.9 % | +1.4 % |
| `size` of one large block, repeated | +0.2 % | -70.4 % | 0.0 % | -13.5 % | -70.8 % | +1.1 % |
| `free` of 2,000,000 small blocks, in random order | +1.2 % | +15.8 % | -0.3 % | +2.7 % | -1.8 % | +1.1 % |

Each trace purges, and giving pages back to the system and mapping them again is most of the time.
With the `purge` operations skipped (Windows, median of 6 runs):

| | A | B | C | A again |
|---|---|---|---|---|
| `planner` | 9.2 ms | +1.5 % | -0.1 % | +0.2 % |
| `parser` | 9.8 ms | +3.2 % | -0.9 % | 0.0 % |
| `synthetic-realloc` | 93.1 ms | +0.3 % | -2.0 % | -0.1 % |

So C's gain on the traces comes from how it returns and takes back pages, not from the routing. That
can be studied apart.

These timings are of a prototype that never gave its table back. This change does (below), so they
are taken again on the final code, and on `orisnitsa`, which the prototype did not cover.

## Design

**`PageSet`** (`Rust/src/pages.rs`, `Zig/src/pages.zig`), the same in both ports: an exact set of
page addresses. The key is the address divided by 65,536, and 0 marks an empty slot. Open addressing
with linear probing, a multiplicative hash in 64-bit arithmetic, deletion by shifting entries back,
at most half full. The first mapping is 64 KiB: room for 4,096 pages, which is 256 MiB of small
allocations. Then it doubles.

**The bucket path:**
- `system_alloc` makes room in the table, maps the page, then adds it. If the table cannot grow, the
  allocation fails as it does when a page cannot be mapped.
- `system_free` removes the page. `purge` gives the table back when no bucket page is left, so that
  nothing stays mapped after everything is freed and purged, as today.
- Dropping the allocator (`deinit` in Zig) gives the table back, even if leaked pages stay mapped.
- `ptr_in_bucket` asks the table. It reads nothing in the page.
- The page keeps its marker and its 32-byte header: that is HPHA's layout, and it fixes how many
  slots a page has. The marker now serves only the check of debug builds, which compares the table's
  answer with the page lists.

**Trace-visible:** no. The 20 records must come out unchanged. The table is not counted in
`allocated()` and has no event: HPHA has no such table, and counting it would change every record.

**The oracle** gets `Cpp/oracle/errata/E6.patch`: `ptr_in_bucket` searches every bucket's list of
pages, without reading the page. That is HPHA's own debug check, made the answer.

**Versioning:** a deliberate departure from HPHA, as E11 is, so it ships with a minor version.

## Commits

1. `docs(errata): plan the exact routing`: this file.
2. `feat(rust): a set of page addresses`.
3. `feat(zig): a set of page addresses`.
4. `fix: route pointers by the table of bucket pages (E6, E12)`: both ports, the oracle's patch and
   the text of the Lean model's routing together, as the cross-port invariant asks.
5. `docs: E6 and E12 fixed`.
6. `chore: consistency pass`: a fresh reviewer, given the 2007 source, both ports and the
   conventions.

## Risks, measured before the code

- (a) The oracle's patch may not apply with `E11.patch`, or a record may change.
- (b) Giving the table back at each `purge` may cost more than the prototype did.
- (c) `orisnitsa`'s cost is unknown.

## Verification

- `PageSet` against a plain set on random operations, with keys that collide and two doublings; one
  fixed sequence with the same slots expected in both ports.
- A 200,000-byte block that holds a real page's marker where HPHA reads it, through `size`,
  `resize`, `realloc`, `realloc_aligned` and `free`. The same block uninitialised, under Miri.
- The table's first mapping refused, its doubling refused, and the page refused after it.
- Nothing mapped after `purge` and after drop.
- Each test of E6 and E12 must fail on the old routing, and a broken deletion must fail `PageSet`'s.
- Every gate of `Rust/CLAUDE.md`, `Zig/CLAUDE.md` and `Lean/CLAUDE.md`; the corpus on both ports, on
  the Lean model and on the rebuilt oracle.

## Not in this change

Timings on macOS; option C's page return; a cache of the last page looked up; the Lean model of the
bucket path, and a proof of the table.
