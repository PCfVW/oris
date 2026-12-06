# Evidence — each hypothesis of `eraseFixup_cached_eq` is needed (2026-12-06)

Step 3d of the heap layer (`../../heap-layer.md`, §4 theorem 5 and §6) proves
`eraseFixup_cached_eq` (`../../../Oris/RB/Heap/CachedRoot.lean`): `erase_fixup` reading the root
once, as `rbtree.rs` does, and re-reading it, as HPHA does, return the same heap and the same
rotation count, given a located subtree, the hole invariant, `DelFixClean` and a black root. This
folder holds the search that tested whether each of the last three hypotheses is needed.

## Method

`search.lean` runs the model's own `eraseFixup` and `eraseFixupHpha` on every tree of up to 6
nodes: every shape and every colouring, addresses from 2 in order, the sentinel at 1. For each
position of `cur` (every node and every empty hole) in a tree with a black root, it lays the tree
out as a heap, the sentinel's scratch naming the hole's slot, and compares the two readings (fuel
60: the rotation count and every record in use). At a hole where `DelFixClean` holds, it also
tries every wrong scratch value: a parent among the null address, the sentinel and the tree's
nodes, on either side. `dfc` is `DelFixClean` as a `Bool`, by the same recursion as the
predicate. It then prints a smallest counterexample for `DelFixClean` and for the hole invariant.

Run from `Lean/`, after `lake build`:
`lake env lean docs/evidence/2026-12-06-cached-root/search.lean` (about 4 minutes on the
development machine). It is not built by `lake build`, not maintained,
and was last run as of commit `b4145b1`.

## Results

| Inputs | Count | The two readings differ |
|---|---:|---:|
| A black root, the scratch naming the hole, `DelFixClean` | 33,625 | 0 |
| A black root, the scratch naming the hole, not `DelFixClean` | 34,884 | 816 |
| A black root, `DelFixClean`, a hole with a wrong scratch value | 133,837 | 3,525 |

The smallest counterexamples (the sentinel at 1):

- **`DelFixClean`**: the tree `((· 2R ·) 3B ((· 4B ·) 5B ·))`, `cur` the hole left of 4 (whose
  sibling is empty), the scratch naming it. Node 2 ends red in the Rust's reading, black in
  HPHA's; three rotations in each.
- **The hole invariant**: the tree `(· 2B (· 3B (· 4R ·)))`, `cur` the hole left of 2, the
  scratch naming the sentinel's right side. Node 4 ends red in the Rust's reading, black in
  HPHA's; two rotations in each.

The black root's counterexample predates this search: the audit of 2026-11-21
(`../../audits/2026-11-21-fresh-eyes/scratch/redroot.lean`).

## What became theorems

These three counterexamples are kernel-checked theorems in `CachedRoot.lean`, with fuel the
tree's depth plus one: `eraseFixup_cached_eq_needs_delFixClean`, `_needs_hole` and
`_needs_blackRoot`. Each states that a concrete heap meets every other hypothesis and that the two
readings return different results. The counts above are this search's alone.
