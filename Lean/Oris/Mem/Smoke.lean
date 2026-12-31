-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Tree

/-!
# The memory layer's model: kernel-checked runs

Step 2a of the memory layer (`Lean/docs/memory-layer.md`, §9). A few runs of the model
(`Mem/Tree.lean`) against records of the trace corpus, which the HPHA oracle wrote
(`examples/traces/`, `docs/traces.md`). Each theorem states the run's results and its events,
in order, and the kernel checks it by evaluation (`decide +kernel`, which skips the
elaborator's slower evaluation; still the kernel alone). They catch a transcription slip at
`lake build`; the corpus replay (`Tools/MemReplay.lean`, step 2b) runs every record, compiled.

A record names an address as a mapping id plus an offset (`m0+0x430`); here the one mapping is
at `m0 = 65536`, the first page-aligned address above the sentinels, and `m0 + 0x430` is that
address. The fuel is 50 throughout, far more than these runs' trees need.

The runs are `noncomputable`: only the kernel evaluates them. Compiled, they would be evaluated
when a program importing `Oris` starts (`lake exe xcheck`), and the compiled memory, a chain of
closures one per write, makes that evaluation take far longer than the kernel's.
-/

namespace Oris.Mem

/-- The base the model's OS answers with for the runs' one mapping, the record's `m0`. -/
def m0 : Nat := 65536

/-- `examples/traces/handwritten/alloc-aligned.trace`'s first operation,
`alloc_aligned h0 1000 64`, from an empty `Tree`. -/
noncomputable def allocAlignedRun0 : Option (Option Nat × State Mem) :=
  (allocAligned 50 (some m0) 1000 64).run State.empty

/-- `alloc-aligned.record`'s record #0: the payload `m0+0x40`; a fresh arena (`map t`), whose
real block's payload at `m0 + 0x20` is 32 bytes short of the alignment, so the block shifts by
32 into the front fence (`shift m0+0x10 32`); the remainder split off and cached. -/
theorem allocAligned_record0 :
    (allocAlignedRun0.map fun (r, s) => (r, s.log)) =
      some (some (m0 + 0x40),
        [.map m0 65536, .shift (m0 + 0x10) 32, .split (m0 + 0x30) 1008,
         .mr (some (m0 + 0x430))]) := by
  decide +kernel

/-- The trace's second operation, `alloc_aligned h1 1000 4096`, on the state the first left,
with its log emptied, and no mapping. -/
noncomputable def allocAlignedRun1 : Option (Option Nat × State Mem) :=
  allocAlignedRun0.bind fun (_, s) => (allocAligned 50 none 1000 4096).run { s with log := [] }

/-- `alloc-aligned.record`'s record #1: the payload `m0+0x1000`; the cached block taken
(`mr -`), its alignment padding split off and attached (`mr m0+0x430`), the remainder split
off, the padding moved into the tree by the next `attach` (`tree+ ... node rot=0`), and the
remainder cached. The ghost list then holds the padding's node. -/
theorem allocAligned_record1 :
    (allocAlignedRun1.map fun (r, s) => (r, s.log, s.indexed)) =
      some (some (m0 + 0x1000),
        [.mr none, .split (m0 + 0x430) 2992, .mr (some (m0 + 0x430)),
         .split (m0 + 0xff0) 1008, .treeInsert (m0 + 0x430) 2992 .node 0,
         .mr (some (m0 + 0x13f0))], [m0 + 0x440]) := by
  decide +kernel

/-- `examples/traces/handwritten/tree-coalesce.trace`, whole: five allocations, then frees that
coalesce with the next block, the previous one and both, then `purge`. -/
noncomputable def treeCoalesceRun : M Mem (List (Option Nat)) := do
  let h0 ← alloc 50 (some m0) 1000
  let h1 ← alloc 50 none 1000
  let h2 ← alloc 50 none 1000
  let h3 ← alloc 50 none 1000
  let h4 ← alloc 50 none 1000
  free 50 (h1.getD 0)
  free 50 (h3.getD 0)
  free 50 (h2.getD 0)
  free 50 (h0.getD 0)
  free 50 (h4.getD 0)
  purge 50
  return [h0, h1, h2, h3, h4]

/-- The run from an empty `Tree`. -/
noncomputable def treeCoalesceOut : Option (List (Option Nat) × State Mem) :=
  treeCoalesceRun.run State.empty

/-- `tree-coalesce.record`'s events, records #0 to #10, in order. -/
noncomputable def treeCoalesceLog : List Event :=
  [.map m0 65536, .split (m0 + 0x10) 1008, .mr (some (m0 + 0x410)),
   .mr none, .split (m0 + 0x410) 1008, .mr (some (m0 + 0x810)),
   .mr none, .split (m0 + 0x810) 1008, .mr (some (m0 + 0xc10)),
   .mr none, .split (m0 + 0xc10) 1008, .mr (some (m0 + 0x1010)),
   .mr none, .split (m0 + 0x1010) 1008, .mr (some (m0 + 0x1410)),
   .treeInsert (m0 + 0x1410) 60368 .node 0, .mr (some (m0 + 0x410)),
   .treeInsert (m0 + 0x410) 1008 .node 0, .mr (some (m0 + 0xc10)),
   .mr none, .merge (m0 + 0xc10), .treeErase (m0 + 0x410) 1008 .node 0,
   .merge (m0 + 0x810), .mr (some (m0 + 0x410)),
   .mr none, .merge (m0 + 0x410), .mr (some (m0 + 0x10)),
   .treeErase (m0 + 0x1410) 60368 .node 0, .merge (m0 + 0x1410),
   .mr none, .merge (m0 + 0x1010), .mr (some (m0 + 0x10)),
   .treeInsert (m0 + 0x10) 65488 .node 0, .mr none,
   .treeErase (m0 + 0x10) 65488 .node 0, .unmap m0 65536, .mr none]

/-- The run emits `tree-coalesce.record`'s events, in order: `coalesce_block`'s next-then-prev
merges, the tree's inserts and erases, and `purge`'s flush, erase and unmap. -/
theorem treeCoalesce_log :
    (treeCoalesceOut.map fun x => x.2.log) = some treeCoalesceLog := by
  decide +kernel

/-- The run returns `tree-coalesce.record`'s five payloads. -/
theorem treeCoalesce_ptrs :
    (treeCoalesceOut.map fun x => x.1) =
      some [some (m0 + 0x20), some (m0 + 0x420), some (m0 + 0x820), some (m0 + 0xc20),
        some (m0 + 0x1020)] := by
  decide +kernel

/-- After the run nothing is mapped (`allocated_bytes` 0, the record's `a=0`), nothing is
indexed and nothing cached. -/
theorem treeCoalesce_end :
    (treeCoalesceOut.map fun x => (x.2.allocated.toNat, x.2.indexed, x.2.mr)) =
      some (0, [], none) := by
  decide +kernel

end Oris.Mem
