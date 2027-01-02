# Oris Lean Conventions (Grit-ORIS, proof dialect)

This document describes the conventions for the Lean 4 proofs under `Lean/`. They follow the
spirit of the [Amphigraphic](https://github.com/PCfVW/Amphigraphic-Strict) `Grit` discipline that
[`Rust/CONVENTIONS.md`](../Rust/CONVENTIONS.md) and [`Zig/CONVENTIONS.md`](../Zig/CONVENTIONS.md)
apply to the ports, adapted to what proofs are for.

**What is inverted here.** The ports' conventions make code safe to run; these make a theorem
safe to *believe*. A Lean proof that compiles can still mislead in three ways: it rests on
something other than the kernel (an axiom, `sorry`, compiled code); it proves something about a
model that is not what the Rust does; or its statement is weaker than its doc claims. Each rule
below closes one of those three gaps. Mechanical checks enforce the first; the second is held by
transcription discipline plus a running cross-check against the Rust; the third is held by doc
discipline.

The proofs are about `orisnik` (the Rust port). The two ports run the same algorithm transition
for transition ([the cross-port invariant](../ROADMAP.md)), so a theorem about the algorithm
carries over to `orisnitsa` to the extent that invariant holds; the trace gate checks it, nothing
proves it, and the cross-check runs against the Rust.

## Trigger Checklist

**Before writing any line, check which triggers apply.**

| You are about to... | Check these rules |
|---|---|
| Create a `.lean` file | [File layout](#file-layout), [the audit covers it](#the-audit-covers-every-module) |
| Write a `def` that models Rust code | [Transcription](#transcription-rules), [departures](#departures-are-listed) |
| Write a theorem | [Kernel-only](#kernel-only-proofs), [statement honesty](#statements-say-what-the-doc-says), [naming](#naming), [proof robustness](#proof-robustness) |
| Give a theorem a hypothesis about the state it starts from | [Every hypothesis is needed](#statements-say-what-the-doc-says) |
| Write a recursive `def` or theorem | [Termination](#termination) |
| Prove that heap code performs a zipper step | [Heap-layer proof patterns](#heap-layer-proof-patterns) |
| Write a `def` that is not a model of Rust code | [Proof devices](#proof-devices) |
| Try something out, quote a figure in a doc, or audit the proofs | [Scratch work, evidence and audits](#scratch-work-evidence-and-audits) |
| Finish a step of a design note's plan | [Finishing a step](#finishing-a-step) |
| Change `Tools/Audit.lean` | [What the checks reject](#what-the-checks-reject) |
| Reach for `native_decide`, `bv_decide`, `sorry`, `axiom`, `admit` | [Kernel-only](#kernel-only-proofs) — don't |
| Model a `usize` computation or a pointer offset | [Machine arithmetic](#machine-arithmetic) |
| Write a causal claim in a design note, `README.md` or the changelog | [Statements say what the doc says](#statements-say-what-the-doc-says) |
| Write a `-- ...` or `/-- ... -/` comment, or Markdown under `Lean/` | [Doc comments](#doc-comments) |
| Touch `RBTree/` | [Vendored code](#vendored-code) |
| Change `rbtree.rs`, `tree.rs`, `bucket.rs` or `align.rs` | [Keeping the model in step](#keeping-the-model-in-step-with-the-rust) |
| Bump `lean-toolchain` or the Batteries pin | [Toolchain](#toolchain) |

---

## Kernel-only proofs

Every theorem must be checked by Lean's kernel and depend on nothing beyond the three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`). Concretely, never commit:

| Construct | Why it is banned |
|---|---|
| `sorry`, `admit` | elaborates to the axiom `sorryAx`: the theorem is unproven |
| `axiom` | an assumption, not a proof |
| `native_decide` | trusts compiled code: each use adds an auxiliary axiom (`<thm>._native.native_decide.ax_…`) asserting what the code computed |
| `bv_decide` | trusts a compiled SAT-certificate checker, through the same kind of auxiliary axiom |
| `implemented_by`, `@[extern]` on a definition a theorem unfolds | the theorem is about the reference definition, the run is about other code |
| metaprogramming (`elab`, `macro`, `syntax`, `run_cmd`, `run_meta`, `initialize`, any `Lean.` name) | code that runs during elaboration can add a declaration without the kernel check, or change how later commands, the tools' included, behave |
| `set_option` other than `maxHeartbeats` and `maxRecDepth` | `debug.skipKernelTC`, for one, switches the kernel check off |

`decide`, `omega`, `simp`, `rfl` and every other kernel-checked tactic are fine. A `decide` that
is too slow for the kernel is a sign to restate the lemma (prove it for a symbolic `k`, as
`and_not_two_pow_sub_one` does), not to switch to `native_decide`.

A definition that only the kernel evaluates (a run the model is checked against by
`decide +kernel`, as in `Mem/Smoke.lean`) is `noncomputable`. Compiled, a closed definition is
evaluated when any program importing `Oris` starts, and `Tools/XCheck.lean` imports all of it:
the smoke runs, compiled, made `lake exe xcheck` hang at startup (PR #42).

**Enforced by** two checks, both run by `lean-ci.yml` on every pull request:

- **The audit**, `lake exe audit` (`Tools/Audit.lean`). It runs after the build, as a separate
  executable that imports no proof module and loads their compiled environment without running
  any of their code, so a proof module cannot intercept it (a command run inside the build
  could be redefined by a module it imports). It checks every declaration *defined in* an Oris
  or RBTree module, whatever its name, `private` declarations and Lean's auxiliary ones
  included, against the three standard axioms; and it lints the source of every proof module,
  comments and strings removed, for the banned constructs above.
- **The kernel replay**, `lake env leanchecker --fresh Oris`, which re-checks every declaration
  from scratch: the axiom audit alone cannot see a declaration that was added with the kernel
  check switched off.

### What the checks reject

Each case below was added to a module of a scratch copy of the project and rejected. If you change
`Tools/Audit.lean`, re-run them all on a scratch copy (last re-run: 2026-12-06).

| Case | Rejected by |
|---|---|
| a `sorry` | the audit's axiom check (`sorryAx`) |
| a `native_decide` | the audit's axiom check (an auxiliary `..._native.native_decide.ax_...` axiom) |
| a hand-written `axiom`, inside or outside the `Oris` namespace | the audit's axiom check |
| a theorem added with `set_option debug.skipKernelTC true` | the audit's lint (`set_option`), and the kernel replay (checked 2026-11-15) |
| an `#eval!` (added 2026-11-21) | the audit's lint (any `#` command) |
| a `_root_.Lean...` name (added 2026-11-21) | the audit's lint (any `Lean` name component) |
| a line over 100 characters (added 2026-11-21) | the audit's lint |
| a Markdown line over 100 characters, outside a table and with a space in it (added 2026-12-06) | the audit's lint (a table row, and a line with no space, such as a long URL, pass) |
| a module redefining the audit's command | nothing can: the audit runs outside the build and imports no proof module (the old in-build gate could be fooled this way) |

A `bv_decide` whose preprocessing closes the goal leaves an ordinary kernel proof, which the audit
rightly accepts.

### The audit covers every module

The audit imports every `.lean` file under `Oris/` and `RBTree/`, found on disk. The kernel
replay (`lake env leanchecker --fresh Oris`) checks what `Oris.lean` imports, so the audit also
fails if `Oris.lean` does not import a module under `Oris/` (read with Lean's own header parser).
(`lake build` builds every module under `Oris/` whatever `Oris.lean` imports: the lakefile's
`Oris.*` glob takes them all.) Every declaration of an Oris module must live
under the `Oris` namespace (Lean's internal auxiliary names, and the equation lemmas it generates
about constants defined elsewhere, excepted); the audit checks that too.

---

## Transcription rules

A `def` that models Rust code is a **transcription**, not a re-derivation:

1. **Name the Rust.** Its doc comment opens with the Rust item it models, in backticks
   (`` `rbtree.rs` `insert_fixup` ``, `` `NodeBase::rotate` ``, `` `tree.rs` `normalize_size` ``).
2. **Follow the operations in order**, case for case, rotation for rotation. Each case of a
   pattern match says which Rust case it is (which side, which branch of the Rust's `if`), in a
   comment on the arm or in the definition's doc, and the doc quotes the Rust statements it
   performs.
3. **Set every colour (or field) the Rust sets**, even where it changes nothing (the final
   `make_black(root)` on a root already black), and without looking at what it overwrites when
   the Rust does not look (`insFix` matches the grandparent's colour as `_` and paints it red).
   The model then agrees with the Rust on *every* input of the shapes it matches, not only on
   valid ones, and the cross-check can compare whole states.
4. **Keep Rust's structure where Lean allows.** A Rust helper (`rotate`, `set_colour`,
   `make_black(w.child(o))`) becomes a Lean function used the same way (`rotate`, `paint`,
   `mapChild`), not an inlined result. Where a step must be written out (a path after a
   rotation), add an `rfl` lemma that it *is* that step (`delFix_case1_fill_left`).
5. **Model the tree of keys at the zipper level.** Rust's parent pointers are `RBTree`'s
   `Path`; a node with its chain of parents is a `(subtree, Path)` pair. Pointer identity, the
   equal-key chains and the sentinel's scratch fields belong to the heap layer, not here.

### Departures are listed

Where a model deliberately does not follow the Rust (only ever on states the theorems prove
unreachable, unless stated otherwise), say so in **two** places: the definition's doc, and the
module doc's complete list of departures (`Fixup.lean`'s and `Heap/Model.lean`'s module docs
hold them). A theorem about the heap code takes, as a hypothesis, what rules out the zipper
model's departures on its input (`rootColour path ≠ some .red` for `insFix`'s red-root shape,
`DelFixClean` for `delFix`'s nil sibling), and the spec theorems derive it from a valid tree.

A departure that is *not* about a state proven unreachable must be called out as such, with what
settles it. The current ones (update this table with the module docs):

| Where | Departure | Settled by |
|---|---|---|
| `Fixup.lean` | `erase_fixup`'s root: the model re-reads it, as HPHA does; the Rust reads it once | `eraseFixup_cached_eq` (step 3d): the two readings return the same heap on a tree with a black root (on a red root they can differ); at `erase_counted`'s call, the Rust's reading is proven correct from any ordered, valid tree (`eraseCounted_spec`, step 4c) |
| `Fixup.lean` | `paint`, `setBlack`, `setRed` leave `nil` alone where the Rust's `make_black` writes the sentinel's colour bit | harmless: reachable only when an erase empties the tree, black over black |
| `Heap/Model.lean` | the loops' fuel: `none` when it runs out | `insertFixup_refines_depth`; `eraseFixupHpha_refines_depth` and `eraseFixup_refines_depth` (`erase_fixup`, both readings); `insertDescent_refines` and `successorDescent_refines` (the descents); `insertCounted_refines` and `eraseCounted_refines` (`insert_counted`, and `erase_counted`'s `Node` branch); `eraseCounted_link` and `eraseCounted_promote` (the `Link` and `Promote` branches, which run no loop: any fuel); `insertCounted_spec` and `eraseCounted_spec` (from an ordered, valid tree, with the same bounds); `lowerBound_spec`, `upperBound_spec` and `succ_spec` (the searches), `minOrMax_spec` (to the left; to the right it has none); `predOrSucc` to the left, which nothing here calls, has none, and from the only element of some tree no fuel suffices (`pred_of_smallest_diverges`) |
| `Heap/Model.lean` | `eraseFixupHpha` reads the root before testing `cur`'s colour, where HPHA's `&&` short-circuits | harmless: a read |
| `Mem/Block.lean` | addresses are `Nat`, and `ofAddr` keeps a pointer's low 64 bits | equal to the Rust's wherever no sum wraps: `Arith.lean`'s theorems, from the address bound; for the block primitives on a tiled arena, below `2^63`, step 3b's theorems (`Mem/Tiled.lean`; for `add_block`, `addBlock_spec`) |
| `Mem/Block.lean` | `set_next`'s and `init_next`'s subtraction truncates at 0 | the Rust's `debug_assert!` rules the case out; step 3b's theorems (`Mem/Tiled.lean`) take conditions under which each call's target is at or after the payload; the proofs of step 6 meet them from the invariant, for every operation that calls it (no theorem states it on its own); `purge` never does |
| `Mem/Block.lean` | `headerOf`'s subtraction truncates at 0 | the Rust's contract (a live payload) rules the case out; the invariant ties every free block's payload to a block of a tiled arena (`Inv`, step 4b), and the induction every live one (`GoodAt.live`, `run_good`, step 6) |
| `Mem/View.lean` | the write-back writes every word of its list's records, changed or not | the words it rewrites unchanged keep their values: `insertWritesWithin`, `eraseWritesWithin` (`Mem/FreeTree.lean`) and `writeBack_readsBack`, `writeBack_keeps` (`Mem/WriteBack.lean`), step 4a |
| `Mem/Tree.lean` | the loops' fuel (with the searches') | `attach_spec`, `detach_spec`, `coalesceBlock_spec`, `extract_spec` and `extractAligned_spec`: one more than the number of indexed nodes is enough for each (`extractAlignedLoop_spec` for the walk); `purge_spec`: two more |
| `Mem/Tree.lean` | the copies are word copies in ascending order | sizes are multiples of 16, and the overlapping copy moves data down: `copyWords_rd` (`Mem/Edit.lean`), met by `realloc_spec` and `reallocAligned_spec` (step 6b) |
| `Mem/Tree.lean` | the OS's zeroing is an effect of the model; `os::unmap`'s is not modelled | the OS is an input (§2); what is proven holds whatever unmapped words become, inside `purge` (`purgeWith_spec`) and between two operations (`run_good`, with `Op.outside`) |
| `Mem/Route.lean` | the bucket path and `ptr_in_bucket` are inputs | the bucket path's tier models them |
| `Mem/Route.lean` | `orisnik`'s copies from or to a bucket and `calloc`'s zeroing are not modelled | no tree line depends on them; in a tree block, each writes inside the payload just allocated, as `run_good` allows the program to |
| `Mem/Route.lean` | a copy of bytes is a copy of words, the last one merged, in little-endian order (`copyBytes`) | `copyBytes_rd` (`Mem/Router.lean`): every byte arrives; every target of the CI is little-endian |
| `Mem/Route.lean` | the default build only (no guard bytes, no debug hooks) | the `debug-allocator` build is out of the layer |

Lean's unused-variable linter does not see instance arguments: check by hand, by deleting it in
a scratch copy, that every `[Std.TransCmp cmp]` a theorem takes is needed.

---

## Statements say what the doc says

- A doc that says a proof "derives" or "proves" a fact needs a theorem whose statement is that
  fact. If the fact is only used inside a proof, either state it as its own theorem (as the
  `hpha_*` theorems state HPHA's `erase_fixup` assertions) or word the doc as "relies on".
  The same holds for the prose around the proofs (a design note, `README.md`, the changelog): a
  causal claim ("the two fit tests, not the alignment, are what put the new payload below the
  old one") names the theorem that states it (`prevMove_below`) or says "relies on" until one
  does.
- Every hypothesis must be needed. If Lean's unused-variable linter flags a hypothesis of a
  theorem, drop it (the theorem becomes stronger) rather than silencing the linter.
- **The linter is not enough.** It sees only a hypothesis the proof never uses; a hypothesis the
  proof uses can still be one the statement does not need. So a headline theorem (one a design
  note plans or the README cites) shows that each hypothesis about the state it starts from is
  needed (the black root, the hole invariant, `DelFixClean`; not those that only say what the
  input is, such as a located subtree): a counterexample that meets every other hypothesis and
  falsifies the conclusion. Prefer a kernel-checked theorem on concrete data, named
  `<theorem>_needs_<hypothesis>` (`eraseFixup_cached_eq_needs_delFixClean`, proven by `decide`
  on a concrete heap); otherwise record the counterexample in the theorem's doc, with the
  evidence behind it ([Scratch work, evidence and audits](#scratch-work-evidence-and-audits)).
  The data is a `private def` next to its theorem, whose doc names the theorem (`cexHeapClean`);
  it is never defined in `Heap/Model.lean`.
- **Scope each hypothesis to the conclusions that need it.** When one conjunct of a theorem needs
  a hypothesis and the others do not, split the theorem, so that each part takes only what it
  needs, and put the `_needs_` theorem on the part that needs it. A counterexample that refutes
  one conjunct says nothing about the others (`alignmentOffs_spec`, the offset's properties at
  any address, and `alignUp_spec`, `align_up`'s address not wrapping for an address below
  `2^63`, with `alignUp_needs_addrBound`). Before writing a `_needs_` theorem, check which
  conjuncts the counterexample falsifies.
- Give the result its strongest honest form: prefer an equation with an independent reference
  (`insert_spec`: the same `toList` as the library's verified `RBNode.insert`) over a property
  checked in isolation.
- Specification theorems (`*_spec`) take only hypotheses the Rust's callers guarantee (a valid
  tree with a black root, a request at or below `MAX_ALLOCATION`); their docs say what those are.

---

## Proof robustness

A proof that compiles today should still compile after a toolchain or library bump, and after a
small change to a definition, or fail where the change is. These rules came out of the audit of
2026-11-21 (`docs/audits/2026-11-21-fresh-eyes/`, robustness findings R1–R10):

- **No `simp [*]`.** Name the facts `simp` may use.
- **A plain `simp` or `simp_all` only to close a goal.** In the middle of a proof, use
  `simp only [...]` with its lemmas (`simp?` prints the list). When a case split must follow, split
  first and close each case with a terminal `simp`.
- **No `rfl` that unfolds a recursive definition.** Rewrite with its equations (`rw [insFix]`,
  `simp only [insFix, ...]`). A well-founded definition such as `delFix` does not unfold by
  `rfl` at all: give it per-arm equation lemmas next to its definition.
- **A loop's definition is unfolded in one place**: one lemma per branch
  (`insertFixupLoop_red_uncle`, `_black_uncle_outer`, `_black_uncle_inner`), which the proofs
  about the loop use.
- **No positional projections into a long conjunction** (`.2.2.2.1`). Return a structure with
  named fields (`Rep.NodeView`, `NodupNode`), or destructure with `obtain ⟨name, ...⟩` right where
  the conjunction is stated.
- **Core's list normal forms are unpacked in one place each**: `List.nodup_append`'s in
  `nodup_node`, `nodup_node_intro` and `nodup_withList`.
- **No generated names.** No `fun_induction ... with | case1 ...`; no `rename_i` binding the
  fields of a match after `split` (case on the scrutinee, or `cases h : e with`). One `rename_i`
  naming the single condition that `split` on an `if` brings in is fine.
- **An argument made more than twice becomes a lemma** (`Rep.ne_root`, the sentinel-or-member
  argument; `rotateAt_sentinel`, the sentinel's fields under a rotation).

---

## Heap-layer proof patterns

How the refinement proofs of `Oris/RB/Heap/` are built; follow the same shapes for new ones.

- **Two descriptions of every write.** Address by address: an `if` chain under the distinctness
  the callers guarantee (`rotateAt_apply`, `switchWith_apply`) and the addresses it leaves alone
  (`_frame`). On a located subtree: what the write does to the zipper state (`Located.paint` for
  a colour, `rotateAt_refines_left`/`_right` for a rotation, `attachTo_refines`, ...). Proofs
  combine the second kind; the first kind proves the second.
- **Moving along the path.** `Located.up_left`/`_right` climb from a child to its parent's
  subtree, `down_left`/`_right` descend. After a write, a climb needs the slot node's `parent`
  word in the *new* heap: rewrite the indices first, with `setColour_slot` after a colour write
  and `rotateAt_slot_left`/`_right` after a rotation. `Located.up_graft` and `down_graft` climb
  and descend a whole `graft`ed path at once, such as `leftmost`'s (`leftmost_snd_graft`).
- **Distinctness.** `Rep.ne_root`: an address that is neither the sentinel nor in a subtree is not
  that subtree's first address. Membership in `toList` (`fun e => hxt (by simp [e])`) for the
  rest; `Rep.addr_eq` when two heaps represent the same subtree.
- **Colours read back** through `Rep.red_eq` (the sentinel reads black), and **the root test**
  through `Located.eq_root_iff` (`cur` is the root exactly when the path is empty).
- **Loops.** One step lemma per branch of an iteration, each for either side, stated with the
  loop's own reads (`insertFixupLoop_red_uncle`, `eraseFixupLoop_case1_finish`); the refinement
  theorem by induction on fuel, following the zipper function's arms through its equation lemmas
  (`delFix_left_black_none`, ...); at an exit, `Located.fill` or `Tree.makeBlack_root`.
- **Mirror images.** Each case comes as `_left` and `_right`, written out; a side-generic lemma is
  preferred wherever the statement does not depend on the side (`rotateAt_sentinel`, the step
  lemmas).
- **State a lemma in the form its users rewrite with.** `rw` finds its pattern by its head
  symbol, so it does not see through an `abbrev` or a definition: a lemma about the loop's exit
  says `rootOf head false root₀ H`, as the step lemmas leave it, not the address it unfolds to,
  and opens its proof with `show` to the unfolded form (`finish_exit_eq`).
- **Expose a witness without changing a statement.** When a later step needs what a theorem
  builds and then hides (behind `∃`, or by concluding something weaker), split out a core theorem
  that returns it (`finish_left_located`, which names the located subtree the finish leaves) and
  prove the original from the core, its statement unchanged (`finish_left`), so that its users do
  not change.

### Proof devices

A proof module may define something that is not a model of Rust code, to name a segment of a
transcription that several proofs use (`case1Heap`, `case1Sibling`, `finishHeap` in
`Heap/EraseFixup.lean`: the writes of `erase_fixup`'s first case, and of its third and fourth).
Such a **proof device** is allowed when:

1. its doc says it is a proof device and names the transcription and the statements it covers;
2. a step lemma proves that the transcription performs exactly it (`eraseFixupLoop_finish`,
   ...), so it adds nothing a reader must trust;
3. it is never defined in `Heap/Model.lean`, which holds only transcriptions.

**Ghost state** also models nothing in the Rust: a record of what the Rust does not keep, which a
theorem quantifies over, and the definitions about it (`allocated_map`'s list of mapped regions,
with `ArenaDisjoint` and `totalSize` in `Arith.lean`, for the `allocated_bytes` counters; the
memory layer's list of arenas, `Arena`, with `Layout` and `Counted`, in `Mem/Layout.lean`, and the
list's elements and the free blocks in hand, with `held` and `Inv`, in `Mem/Stores.lean`). The
docs say what it stands for and that the Rust does not keep it. Its hypotheses that nothing proves
are what a reader must trust (`allocated_map`'s disjoint regions ending at or below `2^63`, and
`grow_spec`'s page-aligned answer disjoint from every arena, which the operating system guarantees
and the Rust does not check); the others are discharged by the invariant (`allocated_map`'s
counter equal to the total: `Counted`, which `grow_spec` keeps). Like a proof device, it is never
defined in `Heap/Model.lean`.

Counterexample data (`cexHeapClean`; see
[Statements say what the doc says](#statements-say-what-the-doc-says)) is not a proof device: it
names no transcription, and the theorem that uses it states all a reader must trust.

---

## Finishing a step

A step of a design note's plan (`docs/heap-layer.md`, `docs/memory-layer.md`, §5) is finished
in its own pull request, together with every place that records what is proven, so that none of
them falls behind (the `Heap.lean` overview's opening line still named steps 1 to 3b two weeks
after step 3c merged). In the same pull request:

1. **The design note**: the status line; in §4, the theorem's ✅ and its "As built" paragraph; in
   §5, the row's ✅ and date; any section that sketched the step (§6 for step 3d).
2. **The layer's overview module** (`Oris/RB/Heap.lean` for the heap layer), or, for a step that
   lands in an existing module (the memory layer's step 1, in `Arith.lean`), that module's doc:
   the step's bullet or paragraph, what remains (`Arith.lean`'s "not modelled yet" list), and,
   for a new file, the file list.
3. **The module docs that pointed forward to the step** ("... is step 3d") now name what proves
   it, and so do the departures it settles: the module docs' lists and the table of
   [Departures are listed](#departures-are-listed).
4. **`docs/theorems.md`**: what is proven. **`README.md`**: its first page if the step changes what
   is proven, assumed or not covered, what is not (yet) proven, and the layout row of a new file.
5. **This file's [File layout](#file-layout)**, for a new file.
6. **`../CHANGELOG.md`**: a bullet under `[Unreleased]` naming the theorems a reader would cite.
7. **`../ROADMAP.md`**: the layer's status.

Then search the tree for the step's name and for the words a plan uses ("expected", "to be
proven", "evidence so far", "not yet", "remain"): each hit is either still true or updated.

---

## Scratch work, evidence and audits

- **Scratch files** go outside `Oris/` (a `Scratch.lean` next to `Oris.lean`, or outside the
  repository), are checked with `lake env lean <file>`, which reads the built project without
  changing it, and are never committed. Before committing, delete them; `lake build` does not see
  them, but they confuse a reader of `git status`.
- **Evidence.** A figure or a counterexample that a doc quotes and no theorem states (the counts
  of a search, a timing) comes from a script kept in `docs/evidence/<date>-<name>/`, which the doc
  cites: the script (with the SPDX header, the commit it last ran against and how to run it; not
  built, not maintained) and a `README.md` (what it tests, the method, the results, and what
  became theorems). An exploration that no doc quotes stays scratch.
- **Audits.** A full audit keeps its record in `docs/audits/<date>-<name>/`: `findings.json`
  (every finding with its verdict, and the corrected fix where a verifier changed it), the scratch
  files behind the findings in `scratch/` (each with the SPDX header, not built, not maintained),
  and a `README.md` (the method, the results, the decisions, the follow-up). Local paths are made
  relative before committing.

---

## Machine arithmetic

Rust's `usize` is `BitVec 64` (the crate is 64-bit only), and expressions are transcribed with
the Rust's operators (`&&& ~~~(a - 1)` for `& !(a - 1)`, `>>>` for `>>`). Rust's `+`/`-` panic
on overflow in debug builds and wrap in release builds, while `BitVec` wraps, so theorems about
a computation that adds or subtracts come in two halves: **the operation does not overflow**
(stated on `toNat`), and **the mathematical value is what the caller needs**. Layout constants
(`size_of::<BlockHeader>()`, ...) are the values of the Rust's compile-time assertions or
constants; the module doc names them.

**Addresses**, in `Arith.lean`, are words too (the memory layer's models use `Addr := Nat`,
`docs/memory-layer.md` §2, where the same sums must be shown not to wrap). A pointer offset
(`byte_add`, `byte_sub`) is an addition or subtraction on the address, and its theorem shows that it
does not overflow: unlike `+` on `usize`, an offset that overflows is undefined behaviour in every
build, not a wrap. No overflow is necessary for the transcription to be faithful, not sufficient for
the offset to be defined: staying inside the allocation is the memory layer's concern. The
hypotheses that rule overflow out follow from the address bound (`docs/memory-layer.md`, decision 6:
every arena lies below `2^63`); they are usually stated as "the block ends below `2^64`", which
every block inside such an arena meets. Where an address is summed as a `usize` (`round_up` in
`align_up`) and a value is right even when the sum wraps (`alignmentOffs_spec`), say so, and say
that a debug build panics there.

---

## Termination

Prefer structural recursion (Lean checks it with no annotation). When a `def` needs
well-founded recursion, give `termination_by` a measure the Rust's own loop obviously decreases
(the zipper path, which shrinks as the loop climbs), and prove `decreasing_by` with `simp_wf;
omega`, not `decreasing_tactic` magic you cannot read. A theorem about such a `def` that does
case analysis on its argument may recurse on an explicit size bound instead
(`delFix_balanced_aux`), which keeps the size relation visible after `cases`.

---

## Naming

| Kind | Form | Examples |
|---|---|---|
| Model of a Rust function | short camel case after the Rust name | `insFix` (`insert_fixup`), `delFix`, `eraseAt`, `normalizeSize` |
| Heap-level model whose zipper-level model has the same name | the same, suffixed `At` (it acts at an address) | `childAt` (`NodeBase::child`), `rotateAt` (`NodeBase::rotate`) |
| A heap operation's result, address by address | `<op>_apply` | `rotateAt_apply`, `switchWith_apply` |
| The addresses a heap operation leaves unchanged | `<op>_frame` | `rotateAt_frame`, `attachTo_frame` |
| A heap operation performs its zipper step | `<op>_refines` | `attachTo_refines`, `insertFixup_refines` |
| A lemma about a relation or structure `R` | `R.<lemma>` | `Rep.frame`, `Located.up_left`, `Heap.modify_red` |
| An inversion (what a constructor's premises say, read back) | `_inv` | `Rep.node_inv`, `RepPath.left_inv` |
| One iteration of a loop, one branch | `<loop>_<branch>` | `insertFixupLoop_red_uncle`, `eraseFixupLoop_case1_finish` |
| What one case's writes do to a located subtree | `case<N>_left` / `_right`, `finish_left` / `_right` | `case1_left`, `finish_right` |
| A zipper function's arm, as an equation | `<def>_<arm>` | `delFix_root`, `delFix_left_red_none` |
| Mirror-image definitions | suffix `L` / `R` (the side `cur` is on) | `stage2L`, `stage2R` |
| Lemma about a definition | `<def>_<property>` | `insFix_toList`, `delFix_rotations`, `stage2L_balanced` |
| Mirror-image standalone theorems | suffix `_left` / `_right` | `hpha_sibling_not_sentinel_left` |
| Correctness theorem of an operation | `<def>_spec` | `insert_spec`, `erase_spec`, `normalizeSize_spec` |
| A hypothesis of a theorem is needed (a counterexample without it) | `<theorem>_needs_<hypothesis>` | `eraseFixup_cached_eq_needs_delFixClean`, `_needs_blackRoot` |
| A fact HPHA asserts | `hpha_<fact>` | `hpha_far_child_red_left` |
| A fact about HPHA's own code | `hpha_<function>_...`, or `<def>_<property>` for a model of HPHA's code | `hpha_normalize_SIZE_MAX`; `hphaMask_eq` (about the model `hphaMask`) |

Properties use the same words everywhere: `_toList` (the element list the operation leaves: the
same list for `rotate`, `paint` and the fix-ups, the erased element dropped for `eraseAt`),
`_rotations` (rotation bound), `_balanced` (red-black invariant), `_spec` (the operation's full
contract).

---

## Doc comments

- Every file begins with `-- SPDX-License-Identifier: MIT OR Apache-2.0`, then its `import`s,
  then a `/-! ... -/` module doc (Lean requires imports first).
- The module doc says what the file models, where its definitions come from, and lists its
  departures from the Rust.
- Every `def` and every theorem that a reader outside the file would cite has a `/-- ... -/` doc.
  Lemmas that only serve one proof may go without.
- Backtick Rust and Lean identifiers. Name Rust functions as the Rust spells them, and say which
  file they are in the first time.
- Lines stay within 100 columns, as in the ports: in `.lean` files and in the Markdown under
  `Lean/` alike, but for Markdown table rows and lines with no space in them (a long URL). The
  audit checks both, counting characters, not bytes; the vendored files keep their own.

## File layout

| Path | Contents |
|---|---|
| `Oris/Arith.lean` | Size arithmetic |
| `Oris/RB/Fixup.lean` | The red-black tree at the zipper level, and the path facts the heap layer uses |
| `Oris/RB/Heap.lean` | The pointer level's overview: imports its parts, says what is proven, file by file |
| `Oris/RB/Heap/Model.lean` | The pointer level's definitions: the model heap and the transcriptions, with their departures |
| `Oris/RB/Heap/Rep.lean` | The abstraction relation (`Rep`, `RepPath`, `Located`, `Tree`) and its lemmas |
| `Oris/RB/Heap/Apply.lean` | Each structural operation address by address (`_apply`, `_frame`), the colour writes |
| `Oris/RB/Heap/Structural.lean` | `rotate`, `attach_to`, `substitute_with`, `switch_with` perform their zipper steps |
| `Oris/RB/Heap/InsertFixup.lean` | `insert_fixup` performs `insFix` |
| `Oris/RB/Heap/EraseFixup.lean` | `erase_fixup`, HPHA's reading, performs `delFix` |
| `Oris/RB/Heap/CachedRoot.lean` | `erase_fixup`'s two root readings agree; step 3c's theorems for the Rust's reading |
| `Oris/RB/Heap/Counted.lean` | The descents, `insert_counted`, and `erase_counted`'s `Node` branch perform their zipper operations |
| `Oris/RB/Heap/Footprint.lean` | What the tree's pointer code leaves alone (`Footprint`, `LinksClosed`) |
| `Oris/RB/Heap/Chains.lean` | The equal-key chains (`Groups`, `Stored`, `Keyed`): every branch of the counted operations, with the chains |
| `Oris/RB/Heap/Multi.lean` | The multi-tree as one relation (`MultiTree`), kept by every branch of the counted operations, and what they write |
| `Oris/RB/Heap/Search.lean` | What the searches return: `lower_bound`, `upper_bound`, `succ`, `next` and `min_or_max` on a multi-tree; `pred_or_succ` before the smallest element (E14) |
| `Oris/RB/Heap/Spec.lean` | The transfer theorems: `insert_spec` and `eraseAt_spec` for the pointer code, and order and validity across a `Promote`; `Tree.located_of_mem` |
| `Oris/Mem.lean` | The memory layer's overview: imports its parts, says what each holds |
| `Oris/Mem/Block.lean` | The word memory; `block.rs`'s header accessors and `list.rs`'s list, with their departures |
| `Oris/Mem/View.lean` | The tree as a view of memory, the write-back, and §2's obligations, stated |
| `Oris/Mem/Tree.lean` | `tree.rs`: the events, the state and every function of `docs/memory-layer.md` §1, with their departures |
| `Oris/Mem/Smoke.lean` | Kernel-checked runs of the model against corpus records |
| `Oris/Mem/HashMem.lean` | A hash-map memory with its laws, for the corpus replay |
| `Oris/Mem/Route.lean` | `orisnik.rs`'s routing, the bucket path an input, with its departures |
| `Oris/Mem/Rd.lean` | Reading after writes, over any memory with the laws: the `simp` lemmas the memory layer's proofs start from, a link's and a header's, and the block primitives' write sets |
| `Oris/Mem/Ring.lean` | Theorem 3: `push_back` and `unlink_node` keep the list a ring (`ListRing`) |
| `Oris/Mem/Tiled.lean` | The tiling of an arena (`Tiled`); theorem 2 for every block primitive |
| `Oris/Mem/WriteBack.lean` | The write-back reads back (`writeBack_readsBack`, §2's obligation 2) |
| `Oris/Mem/FreeTree.lean` | The free tree in memory (`FreeTree`); §2's obligation 1; `insert_counted` and `erase_counted` keep it |
| `Oris/Mem/Stores.lean` | Payloads and headers do not overlap; the invariant with its three stores of free blocks (`Inv`); theorem 4: `attach` and `detach` keep it |
| `Oris/Mem/Coalesce.lean` | Theorem 5: `coalesce_block` returns the maximal free run; the `_needs_` theorems of step 4b |
| `Oris/Mem/Edit.lean` | `split`, `shift`, `set_used`, `set_unused`, `grow` and the program's writes keep the whole invariant; what a step does to the used blocks (`Evolves`) |
| `Oris/Mem/Ops.lean` | Theorem 7 for `alloc`, `alloc_aligned` and `free` |
| `Oris/Mem/Realloc.lean` | Theorem 7 for `realloc`, `realloc_aligned` and `resize` |
| `Oris/Mem/Purge.lean` | Theorem 9: `purge` unmaps the arenas that are one free block, and no other, whatever becomes of their words |
| `Oris/Mem/Run.lean` | Theorem 8 for every operation and for the program's writes: the induction over every run (`run_good`), no leak, and what `purge` leaves mapped |
| `Oris/Mem/Router.lean` | The routing lemma of `realloc_aligned` (decision 1), and the router's move between two tree blocks, byte by byte |
| `Oris/Mem/Search.lean` | The tree's searches on the free tree; theorem 6: `extract` and `extract_aligned` return a block of the smallest fitting size |
| `Oris/Mem/Layout.lean` | The layout over every arena (`Layout`) and the byte counter (`Counted`); the block primitives and `grow` keep them |
| `Tools/` | Executables, run after the build (`Audit.lean`, the axiom audit and lint; `XCheck.lean`, the cross-check consumer; `MemReplay.lean`, the trace corpus through the memory layer's model) |
| `docs/` | Design notes (`heap-layer.md`, `memory-layer.md`), agreed before the proofs they plan; audit records (`audits/`), each with its findings and the scratch files behind them; evidence (`evidence/`), the scripts behind figures the docs quote; none of it built |
| `RBTree/` | Vendored, verbatim |

---

## Vendored code

`RBTree/` is copied verbatim from `leanprover-community/batteries-recycling`. Do not edit it in
place casually: any change is recorded in `RBTree/NOTICE.md`, file by file, with its reason, the
way `docs/errata/README.md` records departures from HPHA. New lemmas about the library go in
`Oris/`, under the `Oris` namespace, not into `RBTree/`.

---

## Keeping the model in step with the Rust

The cross-check holds the model to the running code: `rbtree.rs`'s ignored test
`print_lean_model_cross_check_trace` prints, for 20,000 operations, each rotation count and the
whole tree's shape and colours; `lake exe xcheck` replays the operations through the model and
fails on any difference (the `xcheck` job of `lean-ci.yml`).

- A change to `rbtree.rs`'s tree logic that changes shapes or rotation counts changes the
  cross-port transition records too (see the root `CLAUDE.md`), and must update
  `Oris/RB/Fixup.lean` in the same commit so the cross-check passes.
- A change to `rbtree.rs`'s pointer code (any read or write of a `NodeBase` field, or their
  order) must update `Oris/RB/Heap/Model.lean` in the same commit: the heap model transcribes it
  write by write, and the cross-check runs it.
- A change to `tree.rs`'s, `bucket.rs`'s or `align.rs`'s size arithmetic must update
  `Oris/Arith.lean` in the same commit.
- A change to `tree.rs`'s, `block.rs`'s or `list.rs`'s memory code (any read or write of a
  header, a list link or a payload word, any `chronicle!`, or their order), or to a constant
  `Mem/` copies (`bucket.rs`'s `MAX_SMALL_ALLOCATION`), must update `Oris/Mem/Tree.lean` or
  `Oris/Mem/Block.lean` in the same commit. A change to a tree node's layout (`NodeBase`'s fields,
  `tag.rs`'s bits) or to `rbtree.rs`'s `head_ptr` must update `Oris/Mem/View.lean`. Either way
  `Oris/Mem/Smoke.lean` must still build, and the corpus replay (`lake exe memreplay`) must pass.
- A change to `orisnik.rs`'s routing (which public function sends which call to the tree, its
  tests or their order), or to a constant `Route.lean` copies (`DEFAULT_ALIGNMENT`,
  `MIN_ALLOCATION`), must update `Oris/Mem/Route.lean` in the same commit, and the corpus replay
  must pass.
- A regenerated record that `Oris/Mem/Smoke.lean` copies (`alloc-aligned.record`,
  `tree-coalesce.record`) must update Smoke's expected events and results in the same commit;
  any regenerated record must still replay (`lake exe memreplay`).
- A change to the trace format must change both the Rust producer and `Tools/XCheck.lean`.

## Toolchain

`lean-toolchain` and the Batteries pin in `lakefile.toml` move together, to a Batteries release
tag named after the toolchain. After a bump, the vendored library must still build unchanged (or
its patch is recorded in `RBTree/NOTICE.md`), and every check of `CLAUDE.md` must pass. No
Mathlib: the project needs only Batteries, and a heavy dependency would slow every CI run for
nothing.
