-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Block
import Oris.Mem.View
import Oris.Mem.Tree
import Oris.Mem.Smoke
import Oris.Mem.HashMem
import Oris.Mem.Route

/-!
# The memory layer: `tree.rs` on one word memory

The model of `Lean/docs/memory-layer.md`, written at step 2a (§5, §9) and cross-checked at step
2b (§10): an executable transcription of `tree.rs` and the `block.rs` and `list.rs` code it
calls, over one memory of 64-bit words that holds block headers, list links, tree nodes and
payloads alike (§2, decision 2), with `orisnik.rs`'s routing in front of it. Nothing is proven
about the model yet beyond the runs below (the two memories' laws are proven); the replay of the
trace corpus (`Tools/MemReplay.lean`) reproduces every record's tree lines; steps 3 to 7 prove
its invariant and theorems.

- `Mem/Block.lean`: the memory, generic over its representation (`WordMem`, its laws
  `LawfulWordMem`, the function memory `Mem`); `block.rs`'s header accessors and `list.rs`'s
  list, one write per Rust write.
- `Mem/View.lean`: the tree as a view of memory (`nodes`), the heap layer's counted operations
  and searches run on it, the write-back over a ghost list of indexed nodes, and §2's two
  obligations, stated for step 4 (`InsertWritesWithin`, `EraseWritesWithin`,
  `WriteBackReadsBack`).
- `Mem/Tree.lean`: the events, the state, and every `tree.rs` function of §1, one write per Rust
  write and one event per `chronicle!`.
- `Mem/Smoke.lean`: runs against records of the trace corpus, checked by the kernel
  (`allocAligned_record0`, `allocAligned_record1`, `treeCoalesce_log`, `treeCoalesce_ptrs`,
  `treeCoalesce_end`).
- `Mem/HashMem.lean`: a memory over `Std.HashMap`, its laws proven, which the replay runs on.
- `Mem/Route.lean`: `orisnik.rs`'s public functions in the default build, the bucket path an
  input (`Buckets`).

What remains: steps 3 to 7 prove the invariant (§3) and theorems 2 to 9 (§4).
-/
