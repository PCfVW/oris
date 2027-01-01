-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Block
import Oris.Mem.Rd
import Oris.Mem.Ring
import Oris.Mem.Tiled
import Oris.Mem.Layout
import Oris.Mem.View
import Oris.Mem.WriteBack
import Oris.Mem.FreeTree
import Oris.Mem.Stores
import Oris.Mem.Coalesce
import Oris.Mem.Edit
import Oris.Mem.Search
import Oris.Mem.Ops
import Oris.Mem.Purge
import Oris.Mem.Realloc
import Oris.Mem.Run
import Oris.Mem.Tree
import Oris.Mem.Smoke
import Oris.Mem.HashMem
import Oris.Mem.Route
import Oris.Mem.Router

/-!
# The memory layer: `tree.rs` on one word memory

The model of `Lean/docs/memory-layer.md`, written at step 2a (§5, §9) and cross-checked at step
2b (§10): an executable transcription of `tree.rs` and the `block.rs` and `list.rs` code it
calls, over one memory of 64-bit words that holds block headers, list links, tree nodes and
payloads alike (§2, decision 2), with `orisnik.rs`'s routing in front of it. The replay of the
trace corpus (`Tools/MemReplay.lean`) reproduces every record's tree lines. Proven: the
two memories' laws, the runs below, theorem 3, the list ring (step 3a, §11), and theorem 2, the
block primitives and the layout over every arena (step 3b, §12 and §13), the free tree kept by its
insert and erase (step 4a, §14), the whole invariant, kept by `attach`, `detach` and
`coalesce_block` (theorems 4 and 5, step 4b, §15), the best-fit searches (theorem 6, step 5, §16),
what every other operation returns and the induction over every run (theorems 7 and 8, step 6, §17
and §18), with `orisnik.rs`'s routing of `realloc_aligned`, and `purge` (theorem 9, step 7, §19).

- `Mem/Block.lean`: the memory, generic over its representation (`WordMem`, its laws
  `LawfulWordMem`, the function memory `Mem`); `block.rs`'s header accessors and `list.rs`'s
  list, one write per Rust write.
- `Mem/View.lean`: the tree as a view of memory (`nodes`), the heap layer's counted operations
  and searches run on it, the write-back over a ghost list of indexed nodes, and §2's two
  obligations, stated (`InsertWritesWithin`, `EraseWritesWithin`,
  `WriteBackReadsBack`).
- `Mem/WriteBack.lean`: obligation 2, the write-back reads back (`writeBack_readsBack`).
- `Mem/FreeTree.lean`: the free tree in memory (`FreeTree`), its frame, obligation 1
  (`insertWritesWithin`, `eraseWritesWithin`), and `insert_counted` and `erase_counted` keeping it
  (`treeInsert_spec`, `treeErase_spec`), with their `_needs_` theorems.
- `Mem/Stores.lean`: the separation of payloads and headers, the invariant with its three stores
  of free blocks (`Inv`), and theorem 4, `attach` and `detach` keep it (`attach_spec`,
  `detach_spec`).
- `Mem/Coalesce.lean`: theorem 5, `coalesce_block` returns the maximal free run
  (`coalesceBlock_spec`), and the `_needs_` theorems of both files.
- `Mem/Edit.lean`: `split`, `shift`, `set_used`, `set_unused`, `grow` and the program's writes keep
  the whole invariant (`split_inv`, `shift_inv`, `setUsed_inv`, `setUnused_inv`, `grow_inv`,
  `write_inv`), and so does a copy of words into a used block (`copyWords_inv`); what a step does to
  the used blocks (`Evolves`); with the `_needs_` theorems.
- `Mem/Search.lean`: the tree's searches on the free tree, and theorem 6, `extract` and
  `extract_aligned` return a block of the smallest fitting size (`extract_spec`,
  `extractAligned_spec`), with their `_needs_` theorems.
- `Mem/Ops.lean`: theorem 7 for `alloc`, `alloc_aligned` and `free` (`alloc_spec`,
  `allocAligned_spec`, `free_spec`), and live payloads (`Payload`).
- `Mem/Realloc.lean`: theorem 7 for `realloc`, `realloc_aligned` and `resize` (`realloc_spec`,
  `reallocAligned_spec`, `resize_spec`): the data survives.
- `Mem/Purge.lean`: theorem 9, `purge` unmaps the arenas that are one free block and no other
  (`purge_spec`), whatever becomes of their words (`purgeWith_spec`).
- `Mem/Run.lean`: theorem 8, for every operation and for the program's writes: from an empty tree,
  every run that meets the contracts keeps the invariant and the program's data (`run_good`),
  nothing leaks (`Good.no_leak`), and after `purge` each region still mapped holds a live allocation
  (`Good.purge`).
- `Mem/Tree.lean`: the events, the state, and every `tree.rs` function of §1, one write per Rust
  write and one event per `chronicle!`.
- `Mem/Smoke.lean`: runs against records of the trace corpus, checked by the kernel
  (`allocAligned_record0`, `allocAligned_record1`, `treeCoalesce_log`, `treeCoalesce_ptrs`,
  `treeCoalesce_end`).
- `Mem/HashMem.lean`: a memory over `Std.HashMap`, its laws proven, which the replay runs on.
- `Mem/Route.lean`: `orisnik.rs`'s public functions in the default build, the bucket path an
  input (`Buckets`).
- `Mem/Router.lean`: the router calls `Tree::realloc_aligned` only with an aligned pointer
  (`reallocAligned_only`), and its own move between two tree blocks keeps every byte
  (`Orisnik.reallocAligned_spec`).
- `Mem/Rd.lean`: reading after writes, over any memory with the laws: the `simp` lemmas every
  proof about the model starts from.
- `Mem/Ring.lean`: theorem 3, `push_back` and `unlink_node` keep the list a ring
  (`pushBack_spec`, `unlinkNode_spec`), with their frames and `_needs_` theorems.
- `Mem/Tiled.lean`: the tiling of an arena by block headers (`Tiled`), the list of its real
  blocks determined by the memory (`Tiled.unique`); theorem 2 for `split_block`, `shift_block`,
  `unlink`, `link_after`, the flag writes and `add_block` (`splitBlock_tiled`,
  `shiftBlock_tiled`, `unlink_tiled`, `addBlock_spec`), with their `_needs_` theorems.
- `Mem/Layout.lean`: the layout over every arena (`Layout`) and the byte counter (`Counted`);
  theorem 2 lifted to it (`split_layout`, `shift_layout`, `merge_layout`, `setUsed_layout`,
  `setUnused_layout`), and `grow`, which adds an arena (`grow_spec`), with their `_needs_`
  theorems.
-/
