# Lean proofs about `orisnik`

Oris is a memory allocator: the code behind `malloc` and `free`. It ports HPHA, Dimitar Lazarov's
C++ allocator of 2007, to Rust (`orisnik`) and to Zig (`orisnitsa`). This directory holds proofs,
checked by the [Lean 4](https://lean-lang.org/) proof assistant, about the Rust port.

**The main result.** Take any sequence of calls to the part of `orisnik` that serves large requests
(`Rust/src/tree.rs`: allocations, frees, reallocations, resizes and purges), in any order, mixed
with the program's own writes. If the program respects the contract of each call, then:

- no call gets stuck (it always completes, if only to say that memory ran out), and the state of
  this part of the allocator stays valid;
- two live allocations never overlap;
- everything the program wrote in an allocation still live is there, wherever reallocations have
  moved it, except what a shrink cut off;
- nothing leaks: after a purge, every region still mapped holds a live allocation, and once
  everything is freed, a purge gives all the memory back to the operating system.

These are `run_good`, `Good.apart`, `Good.purge` and `Good.purge_all`, in
[`Oris/Mem/Run.lean`](Oris/Mem/Run.lean). What each call returns (the size, the alignment, when it
can fail) has its own theorem, and so do the free blocks' red-black tree and the size arithmetic.
[`docs/theorems.md`](docs/theorems.md) lists them all.

## What is proven, assumed, and not covered

| | |
|---|---|
| **Proven** | The result above, about a model of the code written by hand in Lean, for runs of any length. |
| **Assumed of the program** | One thread. It frees, reallocates and resizes live pointers only, and writes inside live allocations only, by whole 8-byte words. Nothing else writes in the mapped regions or in the allocator's own state. No alignment is 0 (and results are proven aligned for powers of two). |
| **Assumed of the system** | 64-bit addresses. Each region it maps is aligned to 64 KiB, not at address 0, overlaps no other one, and ends below `2^63`. It may refuse to map, and unmapping succeeds. |
| **Trusted** | Lean's kernel, its three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and that the model does what the Rust does. The next table says what supports that last point. |
| **Not covered** | Requests of up to 256 bytes, which another part of the code serves (`bucket.rs`). The public functions that choose between the two parts (`orisnik.rs`), but for one side of `realloc_aligned`, with `calloc`'s zeroing, the C interface and `GlobalAlloc`. Threads, what happens when the allocator itself is dropped, its optional debug mode, and undefined behaviour in Rust's sense, which Miri tests. The Zig port is not modelled: both ports must reproduce the same records of the C++. |

## What ties the model to the code

Lean proves facts about the model. That the model and the Rust agree is checked by reading, and by
tests in CI:

| Part | Check |
|---|---|
| The red-black tree (`rbtree.rs`) | The Rust and the model run the same 20,000 operations. After each, the two trees are compared: keys, colours, parent links, groups of equal keys and the number of rotations. |
| The large-request path (`tree.rs`, `block.rs`, `list.rs`) | The model replays the 20 traces of [`../examples/traces/`](../examples/traces/GRAMMAR.md), 22,110 operations, and must reproduce every split, merge, insertion and mapping of this path as the 2007 C++ recorded them, and the same results. 7,489 operations have such steps. Most others are small requests: there the model is given the recorded answer, so nothing is compared. Another CI job requires the same records of the Rust. |
| The size arithmetic | Lean's 64-bit words and Rust's operators, compared by reading. The replay above runs it too. |

The C++ that wrote the records is the 2007 code with the recording added and one bug fixed
([erratum E11](../docs/errata/E11-aligned-bucket-realloc.md)).

## Check it yourself

Install [elan](https://github.com/leanprover/elan) (it fetches the pinned Lean toolchain by
itself), then from this directory, in bash (on Windows, Git Bash):

| Command | What it does | It must end with |
|---|---|---|
| `lake build --wfail` | Compiles every proof, without a warning | `Build completed successfully` |
| `lake exe audit` | Checks that every theorem rests on the three standard axioms alone, and that no source uses a banned construct | `clean` |
| `lake env leanchecker --fresh Oris` | Checks every declaration again in the kernel, from scratch (about a minute) | no output, exit code 0 |

The replay of the traces (about 15 seconds) must end with
`20 records, 22110 operations, 7489 with tree lines, 0 mismatches`:

```
lake exe memreplay ../examples/traces/handwritten/*.record ../examples/traces/generated/*.record
```

The comparison with the running Rust code needs a Rust toolchain (`pipefail` makes a failure
anywhere in the pipe fail the command). It must report `20000 operations compared, 0 mismatches`:

```
set -o pipefail
cargo test --manifest-path ../Rust/Cargo.toml --lib \
  rbtree::tests::print_lean_model_cross_check_trace -- --ignored --nocapture \
  | grep '^XC' | lake exe xcheck
```

CI runs all five (`../.github/workflows/lean-ci.yml`).

## Glossary

- **Arena**: a region obtained from the operating system, cut into blocks. **Fence**: the marker at
  each of its two ends.
- **Block**: a 16-byte header, then the payload the program receives.
- **Bucket**: the pages that serve one small size, up to 256 bytes.
- **Cached block**: the free block made last, by a free or a split, kept aside from the others.
- **Coalescing**: joining a free block with its free neighbours.
- **Cross-port invariant**: the same calls make both ports go through the same internal steps.
- **Erratum E1, E11**: entries of [`../docs/errata/`](../docs/errata/README.md), the defects
  found in HPHA.
- **Fuel**: a bound on the number of steps of a loop, which Lean needs to accept the definition. The
  theorems say how much is enough.
- **Laws**: reading a word after a write returns what was written there, and elsewhere what was
  there before. The theorems hold for any representation of memory that obeys them.
- **Purge**: giving unused arenas back to the operating system.
- **Record**: the list of internal steps that a run makes, written by the C++, the **oracle**.
- **Sentinel**: a fixed node that stands for the end of a list or a tree.
- **Zipper**: a subtree together with the path from it to the root.

## Layout

| Path | Contents |
|---|---|
| `RBTree/`, `RBTree.lean` | A verified functional red-black tree library, vendored verbatim (`RBTree/NOTICE.md`) |
| `Oris/Arith.lean` | Size arithmetic: `round_up`, `normalize_size`, `MAX_ALLOCATION`, `Tree::grow`, `alloc_aligned`'s guard, the bucket size classes, the tree path's block arithmetic (the memory layer's step 1) |
| `Oris/RB/Fixup.lean` | `rbtree.rs`'s `insert_fixup`, `insert_counted`, `erase_fixup` and `erase_counted` (its `Node` branch), on zippers |
| `Oris/RB/Heap.lean`, `Oris/RB/Heap/` | The same functions as pointer code on a model heap, one write per Rust write (`Heap/Model.lean`); the abstraction relation to zippers (`Heap/Rep.lean`), and refinement proofs for `rotate`, `attach_to`, `substitute_with`, `switch_with` (`Heap/Structural.lean`), `insert_fixup` (`Heap/InsertFixup.lean`) and `erase_fixup` (`Heap/EraseFixup.lean`), the agreement of `erase_fixup`'s two root readings (`Heap/CachedRoot.lean`), the counted operations' descents and `Node` branches (`Heap/Counted.lean`), what the tree's pointer code leaves alone (`Heap/Footprint.lean`), the equal-key chains, every branch of the counted operations (`Heap/Chains.lean`), and the transfer theorems, `insert_spec` and `eraseAt_spec` for the pointer code, and order and validity across a `Promote` (`Heap/Spec.lean`), the multi-tree as one relation, with what the counted operations write (`Heap/Multi.lean`), and what the searches return (`Heap/Search.lean`); `Heap.lean` gives the overview (the plan: `docs/heap-layer.md`) |
| `Oris/Mem.lean`, `Oris/Mem/` | The memory layer's model (`docs/memory-layer.md`, steps 2a and 2b): one word memory, generic over its representation, with `block.rs` and `list.rs` (`Mem/Block.lean`), the tree as a view of it with the write-back's obligations (`Mem/View.lean`), `tree.rs` with its events (`Mem/Tree.lean`), kernel-checked runs against corpus records (`Mem/Smoke.lean`), a hash-map memory for the replay (`Mem/HashMem.lean`), and `orisnik.rs`'s routing (`Mem/Route.lean`); its proofs (step 3a on): reading after writes (`Mem/Rd.lean`), the list ring (`Mem/Ring.lean`), the tiling of an arena (`Mem/Tiled.lean`), the layout over every arena (`Mem/Layout.lean`), the write-back (`Mem/WriteBack.lean`), the free tree (`Mem/FreeTree.lean`), the three stores of free blocks (`Mem/Stores.lean`), `coalesce_block` (`Mem/Coalesce.lean`), the layout edits on the whole invariant (`Mem/Edit.lean`), the best-fit searches (`Mem/Search.lean`), `alloc`, `alloc_aligned` and `free` (`Mem/Ops.lean`), `realloc`, `realloc_aligned` and `resize` (`Mem/Realloc.lean`), `purge` (`Mem/Purge.lean`), every run of them (`Mem/Run.lean`), and the router's `realloc_aligned` (`Mem/Router.lean`) |
| `Oris.lean` | Imports every proof module (what the kernel replay checks) |
| `Tools/Audit.lean` | `lake exe audit`: the axiom audit, the import and namespace checks, and the lint, run outside the build |
| `Tools/XCheck.lean` | `lake exe xcheck`: replays `rbtree.rs`'s cross-check trace through both models |
| `Tools/MemReplay.lean` | `lake exe memreplay`: replays the trace corpus through the memory layer's model |
| `docs/heap-layer.md` | The design note for the pointer layer: the model, the theorems, the plan (every step done) |
| `docs/memory-layer.md` | The design note for the memory layer (`tree.rs`): the model, the invariant, the theorems, the plan (every step done) |
| `docs/theorems.md` | Every theorem, layer by layer, and how the models are compared with the Rust |
| `docs/evidence/` | Measurements that the design notes cite |
| `docs/audits/` | Audit records: the findings, verdicts and scratch files of each full audit |
| `CONVENTIONS.md`, `CLAUDE.md` | How proofs here are written, and the pre-commit checks |

## What is not (yet) proven, and the trust base

This section is for readers of the proofs. It uses the terms of
[`docs/theorems.md`](docs/theorems.md) and of the two design notes.

- **The pointer layer's hypotheses.** The tree's pointer code is proven, every step of the design
  note (`docs/heap-layer.md`). What the transfer theorems take is what a reader would ask of the
  tree: a heap representing an ordered, valid red-black tree, and, at an erase, a located node that
  is not chained, or groups that keep the keys. Each branch returns what the next call takes (the
  tree: the transfer theorems, with `Tree.located_of_mem` to locate the node an erase is handed; the
  groups and keys: step 4b's theorems, the keys for a transitive comparison), so from the empty tree
  they hold over any sequence of calls that meets the operations' contracts. That the allocator
  meets them (a fresh node at an insert, a stored node at an erase) is `tree.rs`'s side: `run_good`
  is the induction, for the calls that its operations make. `eraseCounted_promote`'s `head ≠ null`
  says that the sentinel is a real address, as the Rust's is: it lives inside the tree object
  (`rbtree.rs`, "Sentinel design").
- **Memory management** (`tree.rs`): every step of the design note is proven, on a model of the
  code. That the model agrees with the records of the trace corpus is a test, not a theorem
  (`lake exe memreplay`, and for three short runs, kernel-checked in `Mem/Smoke.lean`). Not covered:
  `tree.rs`'s `Drop` (`release_idle_on_drop`), and the small-request path (`bucket.rs`), whose
  answers the model takes as an input.
- **What Lean does not cover at all:** undefined behaviour, provenance and aliasing (Tree
  Borrows), the lazy sentinel's no-move contract, `Drop`. Miri remains the gate for those.
- **`orisnitsa`.** The theorems are about `orisnik`; they carry over to `orisnitsa` to the extent
  the cross-port invariant holds, which the trace gate checks and nothing proves.

The trust base is Lean's kernel, the three standard axioms, and the faithfulness of the Lean
transcriptions to the Rust: the heap model (`Oris/RB/Heap/Model.lean`, one write per Rust write),
reviewable side by side and cross-checked against the running code; the memory model
(`Oris/Mem/Block.lean`, `Oris/Mem/View.lean`, `Oris/Mem/Tree.lean`), reviewable side by side and
replayed against the trace corpus; and `Oris/Arith.lean`'s size arithmetic, reviewable side by side.
The zipper model the theorems of `Fixup.lean` are about is proven against the heap model (the heap
layer), no longer trusted on its own. The theorems also assume that the Rust's comparison (`T::cmp`,
for `TestNode` and `FreeNode`) is a lawful total order (`docs/heap-layer.md`, §8).

## Rigour rules

In brief (the full rules, with the reasons, are in [`CONVENTIONS.md`](CONVENTIONS.md)):

1. **Kernel-checked only.** No `sorry`, `native_decide`, `bv_decide` or `axiom`. The audit
   enforces it on every declaration of every Oris and RBTree module (private and auxiliary ones
   included, whatever their names), and lints the proof sources against metaprogramming and
   debug options (and them and the Markdown under `Lean/` for line width); the kernel replay
   re-checks every declaration. Both run in CI on every pull
   request; the cases they were checked to reject, and which check rejects each, are tabled in
   [`CONVENTIONS.md`, § What the checks reject](CONVENTIONS.md#what-the-checks-reject).
2. **Transcribe, don't re-derive.** Each definition names the Rust it models, follows its
   operations in order and sets every colour the Rust sets; every deliberate departure is listed.
3. **Statements say what the docs say.** A fact a doc claims is proven is a theorem.
4. **Vendored code stays verbatim**, its provenance and any change recorded in its `NOTICE.md`.
5. Every source file begins with `-- SPDX-License-Identifier: MIT OR Apache-2.0` (vendored files
   keep their original headers).
