-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.Ops

/-!
# The memory layer: `purge`

Step 7 of the memory layer (`Lean/docs/memory-layer.md`, theorem 9 of §4, §19), over any memory with
the two laws: `purge` gives back to the OS exactly the arenas that are one free block.

- **`whole_arena`** (`wholeArena_eq`): on a real block, it answers with the arena's base and length
  if the block is the arena's only one, and with `None` otherwise.
- **An arena leaves** (`Inv.unmap`): once its one block is in hand, the invariant holds on the other
  arenas, whatever the words of that one become.
- **`purge`** (`purge_spec`, theorem 9): it succeeds, unmaps idle arenas only, each once, and
  keeps every allocation with its data; and, where every arena's first block is near its base, as
  in every run, it leaves no idle arena (`Purged`).
- **Unmapped memory** (`purgeWith_spec`): all of it holds if each arena's words change in any way
  the moment it is unmapped, and `purge` writes none of them afterwards. That it reads none is not
  stated: what is shown is that nothing depends on them.
- **What they need**: the invariant (`purge_spec_needs_inv`), the first blocks near their bases for
  `Purged.complete` (`purge_spec_needs_fronts`), and words that change in the region
  unmapped only (`purgeWith_spec_needs_scrubs`).
-/

namespace Oris.Mem

open Oris.Arith (Usize BLOCK_HEADER ArenaDisjoint allocated_unmap minPurgeable minPurgeable_toNat)
open Oris.RB.Heap
open RBTree (RBNode)

variable {σ : Type} [WordMem σ]

/-! ## The arena that is one free block -/

/-- **An idle arena**: its one real block is free. -/
def Idle (m : σ) (a : Arena) : Prop := ∃ b, a.blocks = [b] ∧ used m b = false

/-- **`whole_arena` on a real block**: the base and the length of its arena if the block is the
arena's only one, `None` otherwise. -/
theorem wholeArena_eq {m : σ} {as : List Arena} (h : Layout m as) {a : Arena} (ha : a ∈ as)
    {b : Addr} (hb : b ∈ a.blocks) :
    (a.blocks = [b] ∧ ∃ sz : Usize, sz.toNat = a.len ∧ wholeArena m b = some (a.base, sz)) ∨
      (a.blocks ≠ [b] ∧ wholeArena m b = none) := by
  obtain ⟨base, len, zs⟩ := a
  have ht : Tiled m base len zs := h.tiled _ ha
  have hpl : 65536 ≤ base := (h.placed _ ha).1
  obtain ⟨l, r, rfl⟩ := List.append_of_mem (show b ∈ zs from hb)
  obtain ⟨⟨A, hA⟩, -, -, B, hB⟩ := ht.around
  have hnb := next_eq m b
  have hend := ht.extent.2
  have hbd := ht.bounds
  by_cases hl : l = []
  · by_cases hr : r = []
    · subst hl hr
      left
      have hp : prev m b = base := by
        have := congrArg List.getLast? hA
        simpa using this.symm
      have hn : next m b = endFence base len := by
        have := congrArg List.head? hB
        simpa using this.symm
      have h1 := ht.front.1
      have h2 := ht.back.2
      have hz := (ht.real b (by simp)).1
      have hb2 := hbd b (by simp)
      refine ⟨rfl, ofAddr (mem b + (size m b).toNat + BLOCK_HEADER.toNat) - ofAddr base, ?_, ?_⟩
      · have e : mem b + (size m b).toNat + BLOCK_HEADER.toNat = base + len := by
          have h16 : BLOCK_HEADER.toNat = 16 := rfl
          rw [mem_eq, h16]; unfold endFence at hn; dsimp only [Addr] at *; omega
        have t1 : (ofAddr (base + len)).toNat = base + len := toAddr_ofAddr (by
          dsimp only [Addr] at *; omega)
        have t2 : (ofAddr base).toNat = base := toAddr_ofAddr (by dsimp only [Addr] at *; omega)
        rw [e, BitVec.toNat_sub_of_le (BitVec.le_def.2 (by
          rw [t1, t2]; exact Nat.le_add_right _ _)), t1, t2]
        exact Nat.add_sub_cancel_left _ _
      · unfold wholeArena
        simp only [hp, hn, h1, h2]
        rfl
    · right
      refine ⟨fun e => hr (by simpa [hl] using e), ?_⟩
      obtain ⟨q, r', rfl⟩ := List.exists_cons_of_ne_nil hr
      have hq : next m b = q := (List.cons.inj hB).1.symm
      have hz := (ht.real q (by simp)).1
      have : (size m (next m b) == 0) = false := by
        rw [hq, beq_eq_false_iff_ne]; intro e; rw [e] at hz; exact absurd hz (by decide)
      unfold wholeArena
      simp only [this, Bool.and_false, Bool.not_false, ite_true]
  · right
    refine ⟨fun e => hl ?_, ?_⟩
    · cases l with
      | nil => rfl
      | cons x l => simp at e
    have hm : prev m b ∈ l := by
      obtain ⟨l', x, rfl⟩ := exists_concat_of_ne_nil hl
      have := congrArg List.getLast? hA
      rw [← List.cons_append] at this
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.some.injEq] at this
      rw [← this]; simp
    have hpp := (ht.prev_bound (x := prev m b) (by simp [hm])).1
    have : (prev m (prev m b) == null) = false := by
      rw [beq_eq_false_iff_ne]; unfold null; dsimp only [Addr] at *; omega
    unfold wholeArena
    simp only [this, Bool.false_and, Bool.not_false, ite_true]

/-! ## An arena leaves -/

/-- The other arenas of a layout are apart from one of them. -/
theorem Layout.apart_mid {m : σ} {L R : List Arena} {a : Arena} (h : Layout m (L ++ a :: R))
    {a' : Arena} (ha' : a' ∈ L ++ R) : ArenaDisjoint a.span a'.span := by
  have hd := List.pairwise_append.1 (List.pairwise_map.1 h.disjoint)
  rcases List.mem_append.1 ha' with h' | h'
  · exact arenaDisjoint_symm (hd.2.2 _ h' _ List.mem_cons_self)
  · exact (List.pairwise_cons.1 hd.2.1).1 _ h'

/-- **An arena whose one block is in hand can leave**, whatever its words become: the invariant
holds on the other arenas, with the counter less its length, and the walk of the tree is the same.
-/
theorem Inv.unmap {s : State σ} {m' : σ} {L R : List Arena} {a : Arena} {b : Addr}
    {xs hand : List Addr} {sz : Usize} (h : Inv s (L ++ a :: R) xs (b :: hand))
    (hb : a.blocks = [b]) (hsz : sz.toNat = a.len)
    (hm : ∀ w, w < a.base ∨ a.base + a.len ≤ w → rd m' w = rd s.m w) :
    Inv { s with m := m', allocated := s.allocated - sz, log := s.log ++ [.unmap a.base sz] }
        (L ++ R) xs hand ∧
      (∀ t g, FreeTree s.m t g s.indexed → FreeTree m' t g s.indexed) ∧
      Evolves s (L ++ a :: R)
        { s with m := m', allocated := s.allocated - sz, log := s.log ++ [.unmap a.base sz] }
        (L ++ R) none none := by
  have hL := h.layout
  have haM : a ∈ L ++ a :: R := by simp
  have hsub : ∀ {a'}, a' ∈ L ++ R → a' ∈ L ++ a :: R := fun h' => by
    rcases List.mem_append.1 h' with h' | h' <;> simp [h']
  have hpg := (hL.placed a haM).1
  have hbb := (hL.tiled a haM).bounds b (by simp [hb])
  have hbr : Real (L ++ a :: R) b := ⟨a, haM, by simp [hb]⟩
  obtain ⟨-, hbu, hbs⟩ := (h.hand_iff b).1 List.mem_cons_self
  -- a header of another arena is outside the one that leaves
  have hout : ∀ {c}, Header (L ++ R) c → c + 16 ≤ a.base ∨ a.base + a.len ≤ c := by
    rintro c ⟨a', ha', hc⟩
    have h1 := (hL.tiled a' (hsub ha')).bounds c hc
    have h2 := hL.apart_mid ha'
    unfold ArenaDisjoint Arena.span at h2
    dsimp only [Addr] at *; omega
  have hre : ∀ c, Real (L ++ R) c ↔ Real (L ++ a :: R) c ∧ c ≠ b := fun c => by
    constructor
    · intro hc
      have := hout hc.header
      obtain ⟨a', ha', hc⟩ := hc
      exact ⟨⟨a', hsub ha', hc⟩, fun e => by dsimp only [Addr] at *; omega⟩
    · rintro ⟨⟨a', ha', hc⟩, hne⟩
      rcases List.mem_append.1 ha' with h' | h'
      · exact ⟨a', by simp [h'], hc⟩
      · rcases List.mem_cons.1 h' with rfl | h'
        · rw [hb, List.mem_singleton] at hc; exact absurd hc hne
        · exact ⟨a', by simp [h'], hc⟩
  have hk : KeepsHeaders s.m m' (L ++ R) := fun c hc => by
    have := hout hc
    refine ⟨hm c ?_, hm (c + 8) ?_⟩ <;> (dsimp only [Addr] at *; omega)
  have hpay : ∀ c, Real (L ++ R) c → ∀ w, c ≤ w → w < c + 16 + (size s.m c).toNat →
      rd m' w = rd s.m w := by
    rintro c ⟨a', ha', hc⟩ w h1 h2
    have h3 := (hL.tiled a' (hsub ha')).next_bound hc
    have h4 := (hL.tiled a' (hsub ha')).bounds c (by simp [hc])
    have h5 := hL.apart_mid ha'
    rw [next_eq] at h3
    unfold ArenaDisjoint Arena.span at h5
    exact hm w (by dsimp only [Addr] at *; omega)
  have hL0 : Layout s.m (L ++ R) := ⟨fun a' h' => hL.tiled a' (hsub h'),
    fun a' h' => hL.placed a' (hsub h'), hL.disjoint.sublist
      ((List.Sublist.refl L).append (List.sublist_cons_self a R) |>.map _)⟩
  have hL' := hL0.frame_headers hk
  have hst : ∀ c ∈ held s xs [], Real (L ++ R) c := fun c hc =>
    (hre c).2 ⟨(h.free_stored hc).1, fun e => hbs (e ▸ hc)⟩
  have h64 : ∀ w, w < 64 → rd m' w = rd s.m w := fun w hw =>
    hm w (.inl (by dsimp only [Addr] at *; omega))
  have hspan : (L ++ a :: R).map Arena.span = L.map Arena.span ++ a.span :: R.map Arena.span := by
    simp
  have herase : ((L ++ a :: R).map Arena.span).erase (a.base, sz.toNat) =
      (L ++ R).map Arena.span := by
    have e : (a.base, sz.toNat) = a.span := by rw [hsz]; rfl
    rw [hspan, e, List.erase_append_right _ fun hm => ?_, List.erase_cons_head, List.map_append]
    obtain ⟨a', h', e'⟩ := List.mem_map.1 hm
    have := hL.apart_mid (a' := a') (by simp [h'])
    rw [e'] at this
    unfold ArenaDisjoint Arena.span at this
    dsimp only [Addr] at *; omega
  refine ⟨h.relayout hL' ?_ rfl rfl h64 (fun c hc => ⟨hst c hc, fun w h1 h2 =>
      hpay c (hst c hc) w (by dsimp only [Addr] at *; omega) h2⟩) (fun c => ?_)
      (List.nodup_cons.1 (List.nodup_append.1 h.once).2.1).2 fun c hc h1 h2 => ?_,
    fun t g => h.tree_same h64 fun c hc w h1 h2 =>
      hpay c (hst c hc) w (by dsimp only [Addr] at *; omega) h2,
    fun c hc hu _ => ?_, fun c hc hu => .inr ?_, fun e => ?_, fun hf a' h' => hf a' (hsub h')⟩
  · show (s.allocated - sz).toNat = _
    rw [← herase, hsz]
    exact allocated_unmap _ _ _ _ (by rw [hspan]; simp [Arena.span]) h.counted hsz
  · have hbn := (List.nodup_cons.1 (List.nodup_append.1 h.once).2.1).1
    have h1 := h.hand_iff c
    rw [List.mem_cons] at h1
    show c ∈ hand ↔ _ ∧ used m' c = false ∧ _
    constructor
    · intro hc
      have hne : c ≠ b := fun e => hbn (e ▸ hc)
      obtain ⟨h2, h3, h4⟩ := h1.1 (.inr hc)
      have h5 := (hre c).2 ⟨h2, hne⟩
      exact ⟨h5, (hk.fields h5.header).used.trans h3, h4⟩
    · rintro ⟨h2, h3, h4⟩
      rw [(hk.fields h2.header).used] at h3
      obtain ⟨h5, hne⟩ := (hre c).1 h2
      exact (h1.2 ⟨h5, h3, h4⟩).resolve_left hne
  · change used m' c = false at h1
    change used m' (next m' c) = false at h2
    have hcr := (hre c).1 hc
    have f := hk.fields hc.header
    have hnx : Header (L ++ R) (next s.m c) := hL0.next_header hc
    rw [f.next, (hk.fields hnx).used] at h2
    rw [f.used] at h1
    have := h.coalesced c hcr.1 h1 h2
    have hnb : next s.m c ≠ b := fun e => by
      have := hout hnx; rw [e] at this; dsimp only [Addr] at *; omega
    show c ∈ hand ∨ next m' c ∈ hand
    rw [f.next]
    exact this.imp (fun h => (List.mem_cons.1 h).resolve_left hcr.2)
      fun h => (List.mem_cons.1 h).resolve_left hnb
  · have hc' := (hre c).2 ⟨hc, fun e => by rw [e, hbu] at hu; cases hu⟩
    have f := hk.fields hc'.header
    exact ⟨hc', f.used.trans hu, Nat.le_of_eq (congrArg BitVec.toNat f.size).symm,
      fun w h1 h2 => hpay c hc' w (by dsimp only [Addr] at *; omega) h2⟩
  · exact ⟨((hre c).1 hc).1, (hk.fields hc.header).used ▸ hu⟩
  · show _ = mapped (s.log ++ [.unmap a.base sz])
    rw [mapped_snoc, ← e]; exact herase.symm

/-! ## `purge`, with the unmapped words changed -/

/-- `purgeBlock`, where `scrub` then changes the arena's words: what becomes of them once the OS has
them back. A proof device (`purgeWith`). -/
def purgeBlockWith (scrub : σ → Addr → Usize → σ) (fuel : Nat) (bl : Addr) : M σ Unit := do
  let some (memStart, sz) := wholeArena (← getMem) bl | return ()
  detach fuel bl
  systemFree memStart sz
  withMem fun m => scrub m memStart sz

/-- `purgeLoop`, on `purgeBlockWith`. A proof device (`purgeWith`). -/
def purgeLoopWith (scrub : σ → Addr → Usize → σ) (fuel : Nat) : Nat → Option Addr → M σ Unit
  | 0, _ => liftOpt none
  | _ + 1, none => pure ()
  | n + 1, some cur => do
    let block := headerOf cur
    let (m, r) ← liftOpt (treeSucc fuel (← getMem) cur)
    setMem m
    purgeBlockWith scrub fuel block
    purgeLoopWith scrub fuel n r

/-- **`purge`, where each arena unmapped has its words changed by `scrub`.** A proof device: the
model's `systemFree` leaves them as they were, where the OS would fault or give others. What is
proven for every `scrub` does not depend on them. `purge` is the case where nothing changes
(`purgeWith_id`). -/
def purgeWith (scrub : σ → Addr → Usize → σ) (fuel : Nat) : M σ Unit := do
  attach fuel none
  let (m, node) ← liftOpt (treeLowerBound fuel (← getMem) minPurgeable)
  setMem m
  purgeLoopWith scrub fuel fuel node
  attach fuel none

/-- `scrub` changes nothing outside the region it is given. -/
def Scrubs (scrub : σ → Addr → Usize → σ) : Prop :=
  ∀ m base sz w, w < base ∨ base + sz.toNat ≤ w → rd (scrub m base sz) w = rd m w

/-- `purgeBlockWith` on a block that is not a whole arena. -/
theorem purgeBlockWith_none {scrub : σ → Addr → Usize → σ} {fuel : Nat} {b : Addr} {s : State σ}
    (h : wholeArena s.m b = none) : purgeBlockWith scrub fuel b s = some ((), s) := by
  unfold purgeBlockWith
  rw [bind_run (s₁ := s) (a := s.m) rfl, h]; rfl

/-- `purgeBlockWith` on a whole arena. -/
theorem purgeBlockWith_some {scrub : σ → Addr → Usize → σ} {fuel : Nat} {b base : Addr}
    {sz : Usize} {s s₁ : State σ} (h : wholeArena s.m b = some (base, sz))
    (hd : detach fuel b s = some ((), s₁)) :
    purgeBlockWith scrub fuel b s = some ((), { s₁ with
      m := scrub s₁.m base sz, allocated := s₁.allocated - sz,
      log := s₁.log ++ [.unmap base sz] }) := by
  unfold purgeBlockWith
  rw [bind_run (s₁ := s) (a := s.m) rfl, h]
  exact (bind_run hd).trans rfl

/-- `purgeLoopWith` on a node, once `succ` has read the next one. -/
theorem purgeLoopWith_cons {scrub : σ → Addr → Usize → σ} {fuel n : Nat} {x : Addr}
    {r : Option Addr} {m : σ} {s s₁ : State σ} (h : treeSucc fuel s.m x = some (m, r))
    (h1 : purgeBlockWith scrub fuel (headerOf x) { s with m := m } = some ((), s₁)) :
    purgeLoopWith scrub fuel (n + 1) (some x) s = purgeLoopWith scrub fuel n r s₁ := by
  show (getMem >>= fun m => _) s = _
  rw [bind_run (s₁ := s) (a := s.m) rfl, bind_run (s₁ := s) (a := (m, r)) (by
    unfold liftOpt; rw [h]; rfl)]
  show (setMem m >>= fun _ => _) s = _
  rw [bind_run (s₁ := { s with m := m }) (a := ()) rfl, bind_run h1]

/-- `purge` is `purgeWith`, no word changed. -/
theorem purgeWith_id (fuel : Nat) :
    purgeWith (fun m _ _ => m) fuel = (purge fuel : M σ Unit) := by
  have hb : ∀ b, purgeBlockWith (fun m _ _ => m) fuel b = (purgeBlock fuel b : M σ Unit) := by
    intro b
    unfold purgeBlockWith purgeBlock
    refine congrArg (getMem >>= ·) (funext fun m => ?_)
    cases wholeArena m b with
    | none => rfl
    | some p => rfl
  have hl : ∀ n r, purgeLoopWith (fun m _ _ => m) fuel n r = (purgeLoop fuel n r : M σ Unit) := by
    intro n
    induction n with
    | zero => intro r; rfl
    | succ n ih =>
      intro r
      cases r with
      | none => rfl
      | some x => simp only [purgeLoopWith, purgeLoop, hb, ih]
  unfold purgeWith purge
  simp only [hl]

/-! ## What `purge` did -/

/-- The events of `es` that are calls to the OS. -/
def osEvents (es : List Event) : List Event :=
  es.filter fun | .map _ _ => true | .unmap _ _ => true | _ => false

/-- **The calls to the OS** from `s` to `s'`, whose arenas are `as` and then `as'`: none maps, and
each region unmapped is an arena of `as` that is not in `as'`, every one of those once. -/
def Unmapped (s : State σ) (as : List Arena) (s' : State σ) (as' : List Arena) : Prop :=
  ∃ es, s'.log = s.log ++ es ∧ ∃ rs : List (Addr × Usize),
    osEvents es = rs.map (fun r => .unmap r.1 r.2) ∧
    (rs.map (fun r => (r.1, r.2.toNat)) ++ as'.map Arena.span).Perm (as.map Arena.span)

omit [WordMem σ] in
/-- Steps that do not call the OS. -/
theorem Unmapped.quiet {s s' : State σ} {as : List Arena} {es : List Event}
    (h : s'.log = s.log ++ es) (hq : osEvents es = []) : Unmapped s as s' as :=
  ⟨es, h, [], hq, List.Perm.refl _⟩

omit [WordMem σ] in
/-- Two steps in a row. -/
theorem Unmapped.trans {s₁ s₂ s₃ : State σ} {as₁ as₂ as₃ : List Arena}
    (h : Unmapped s₁ as₁ s₂ as₂) (h' : Unmapped s₂ as₂ s₃ as₃) : Unmapped s₁ as₁ s₃ as₃ := by
  obtain ⟨es, e, rs, hr, hp⟩ := h
  obtain ⟨es', e', rs', hr', hp'⟩ := h'
  refine ⟨es ++ es', by rw [e', e, List.append_assoc], rs ++ rs', ?_, ?_⟩
  · unfold osEvents at *; rw [List.filter_append, hr, hr', List.map_append]
  · rw [List.map_append, List.append_assoc]
    exact (hp'.append_left _).trans hp

/-- `attach` does not call the OS. -/
theorem Attached.osEvents {s : State σ} {es : List Event} (h : Attached s es) (bl : Option Addr) :
    osEvents (es ++ [.mr bl]) = [] := by cases h <;> rfl

/-- `detach` does not call the OS. -/
theorem Detached.osEvents {s : State σ} {b : Addr} {e : Event} (h : Detached s b e) :
    osEvents [e] = [] := by cases h <;> rfl

/-- `scrub` leaves the words of `f` in the region it is given. -/
def Fills (scrub : σ → Addr → Usize → σ) (f : Addr → Word) : Prop :=
  ∀ m base sz w, base ≤ w → w < base + sz.toNat → rd (scrub m base sz) w = f w

/-- **What `purge` did**, from `s` and its arenas `as` to `s'` and those left, `as'`, when `scrub`
changes the words of each arena it unmaps. -/
structure Purged (scrub : σ → Addr → Usize → σ) (s : State σ) (as : List Arena) (s' : State σ)
    (as' : List Arena) : Prop where
  /-- The arenas left are some of the old ones, in the same order. -/
  sublist : as'.Sublist as
  /-- The others were idle. -/
  idle : ∀ a ∈ as, a ∈ as' ∨ Idle s.m a
  /-- If every arena's first block is where `Near` says, none that is left is idle. -/
  complete : (∀ a ∈ as, a.Fronted) → ∀ a ∈ as', ¬ Idle s'.m a
  /-- It gave the OS those others, each once, and asked it for nothing. -/
  unmapped : Unmapped s as s' as'
  /-- Every allocation keeps its place, its size and its data. -/
  evolves : Evolves s as s' as' none none
  /-- It wrote nothing outside the arenas but in the sentinels. -/
  outside : KeepsOutside s.m s'.m as
  /-- It wrote nothing in an arena after unmapping it: what `scrub` put there still is. -/
  left : ∀ f, Fills scrub f → ∀ a ∈ as, a ∉ as' → ∀ w, a.base ≤ w → w < a.base + a.len →
    rd s'.m w = f w

/-! ## The walk -/

/-- The arena is one block, and its node is in `B`. -/
def visited (B : List Addr) (a : Arena) : Bool :=
  match a.blocks with
  | [b] => decide (mem b ∈ B)
  | _ => false

/-- An arena of one block is visited when its node is. -/
theorem visited_one {B : List Addr} {a : Arena} {b : Addr} (h : a.blocks = [b]) :
    visited B a = decide (mem b ∈ B) := by unfold visited; rw [h]

/-- Going past a block that is not alone in its arena visits nothing. -/
theorem visited_skip {B : List Addr} {a : Arena} {b : Addr} (h : a.blocks ≠ [b]) :
    visited (mem b :: B) a = visited B a := by
  unfold visited
  split
  next c e =>
    have : mem c ≠ mem b := fun e' => h (by
      rw [e]; rw [mem_eq, mem_eq] at e'; congr 1; dsimp only [Addr] at *; omega)
    simp [this]
  · rfl

variable [LawfulWordMem σ]

/-- **The walk of `purge`**, from the nodes `B` left to visit: it unmaps the arenas that are one
block whose node is among them, and no other, whatever becomes of their words, and writes in none of
them afterwards. The cache is empty, and stays so. The fuel is the number of indexed nodes for the
tree, and one more than the number of nodes left for the loop. -/
theorem purgeLoopWith_spec {scrub : σ → Addr → Usize → σ} (hscr : Scrubs scrub) {fuel : Nat} :
    ∀ (B : List Addr) {n : Nat} {s : State σ} {as : List Arena} {xs A : List Addr}
      {t : RBNode Addr} {g : Addr → List Addr}, Inv s as xs [] → s.mr = none →
      FreeTree s.m t g s.indexed → inOrder t g = A ++ B → s.indexed.length ≤ fuel → B.length < n →
      ∃ s' xs', purgeLoopWith scrub fuel n B.head? s = some ((), s') ∧
        Inv s' (as.filter fun a => !visited B a) xs' [] ∧ s'.mr = none ∧
        s'.indexed.length ≤ s.indexed.length ∧
        Evolves s as s' (as.filter fun a => !visited B a) none none ∧
        Unmapped s as s' (as.filter fun a => !visited B a) ∧ KeepsOutside s.m s'.m as ∧
        ∀ f, Fills scrub f → ∀ a ∈ as, a ∉ as.filter (fun a => !visited B a) →
          ∀ w, a.base ≤ w → w < a.base + a.len → rd s'.m w = f w
  | [], n, s, as, xs, A, t, g, h, hmr, _, _, _, hn => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by rw [List.length_nil] at hn; omega⟩
    have e : as.filter (fun a => !visited [] a) = as := List.filter_eq_self.2 fun a _ => by
      unfold visited; split <;> simp
    rw [e]
    exact ⟨s, xs, rfl, h, hmr, Nat.le_refl _,
      .of_keeps (ps := []) (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ _ _ _ _ => rfl) (by simp) rfl,
      .quiet (es := []) (List.append_nil _).symm rfl, fun _ _ _ => rfl,
      fun _ _ a ha hn => absurd ha hn⟩
  | x :: B, n, s, as, xs, A, t, g, h, hmr, hF, hio, hf, hn => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by rw [List.length_cons] at hn; omega⟩
    have hxi : x ∈ s.indexed := hF.mem_inOrder.1 (by rw [hio]; simp)
    obtain ⟨hmh, hbs⟩ := h.indexed_block hxi
    obtain ⟨⟨a, ha, hba⟩, hbu⟩ := h.free_stored hbs
    have hsucc := treeSucc_spec hF hio hf
    obtain ⟨hI, hk, hp⟩ := h.touch
    have hT0 : ∀ w : Addr, 64 ≤ w → rd (treeHeadPtr s.m) w = rd s.m w := fun w h64 =>
      hF.touch.2 w (.inr h64)
    have E0 : Evolves s as { s with m := treeHeadPtr s.m } as none none :=
      .of_keeps hk hp (by simp) rfl
    have hnB : B.length < n := by rw [List.length_cons] at hn; omega
    rcases wholeArena_eq hI.layout ha hba with ⟨hb1, sz, hsz, hw⟩ | ⟨hb1, hw⟩
    · obtain ⟨s₁, xs₁, e₁, hd, hI₁, hmr₁, hlen, hk₁, hp₁, hD, hlog, hwalk, hko⟩ :=
        detach_spec hI hbs hf
      obtain ⟨t', g', hF', hio'⟩ := hwalk t g hF.touched
      have hnd := hF.inOrder_nodup
      rw [hio] at hnd
      have hxA : x ∉ A := fun hm => (List.nodup_append.1 hnd).2.2 x hm x List.mem_cons_self rfl
      have hxB : x ∉ B := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
      rw [hmh, hio, List.erase_append_right _ hxA, List.erase_cons_head] at hio'
      obtain ⟨L, R, rfl⟩ := List.append_of_mem ha
      obtain ⟨hI₂, hT, E2⟩ := hI₁.unmap (m' := scrub s₁.m a.base sz) hb1 hsz fun w hw =>
        hscr _ _ _ _ (by rw [hsz]; exact hw)
      have E1 : Evolves { s with m := treeHeadPtr s.m } (L ++ a :: R) s₁ (L ++ a :: R) none none :=
        .of_keeps hk₁ hp₁ (fun c hc => (hI.free_stored hc).2)
          (by rw [hlog, mapped_snoc, hD.quiet])
      have hmr₂ : s₁.mr = none := by
        cases e : s₁.mr with
        | none => rfl
        | some c => have := ((hmr₁ c).1 e).1; rw [show s.mr = none from hmr] at this; cases this
      obtain ⟨s', xs', run, hI', hmr', hlen', E3, U3, O3, V3⟩ := purgeLoopWith_spec hscr B
        (n := n) hI₂ hmr₂ (hT t' g' hF') hio' (Nat.le_trans hlen hf) hnB
      have hfil : (L ++ a :: R).filter (fun a => !visited (x :: B) a) =
          (L ++ R).filter fun a => !visited B a := by
        have hva : visited (x :: B) a = true := by rw [visited_one hb1, hmh]; simp
        have hne : ∀ a' ∈ L ++ R, visited (x :: B) a' = visited B a' := fun a' h' => by
          rw [← hmh]
          refine visited_skip fun e => ?_
          have h1 := hI.layout.apart_mid h'
          have hm' : a' ∈ L ++ a :: R := by
            rcases List.mem_append.1 h' with h' | h' <;> simp [h']
          have h2 := (hI.layout.tiled a' hm').bounds (headerOf x) (by simp [e])
          have h3 := (hI.layout.tiled a (by simp)).bounds (headerOf x) (by simp [hb1])
          unfold ArenaDisjoint Arena.span at h1
          dsimp only [Addr] at *; omega
        rw [List.filter_append, List.filter_cons, hva]
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        rw [← List.filter_append]
        exact List.filter_congr fun a' h' => by rw [hne a' h']
      have U : Unmapped s (L ++ a :: R) { s₁ with
          m := scrub s₁.m a.base sz, allocated := s₁.allocated - sz,
          log := s₁.log ++ [.unmap a.base sz] } (L ++ R) := by
        refine (Unmapped.quiet (s' := s₁) hlog hD.osEvents).trans
          ⟨[.unmap a.base sz], rfl, [(a.base, sz)], rfl, ?_⟩
        have e : (a.base, sz.toNat) = a.span := by rw [hsz]; rfl
        simp only [List.map_cons, List.map_nil, List.map_append, List.singleton_append, e]
        exact List.perm_middle.symm
      rw [hfil]
      refine ⟨s', xs', (purgeLoopWith_cons hsucc (purgeBlockWith_some hw hd)).trans run, hI', hmr',
        Nat.le_trans hlen' hlen, ((E0.trans E1).trans E2).trans E3, U.trans U3,
        fun w h64 ho => ?_, fun f hfi a' h' hn' w h1 h2 => ?_⟩
      · rw [O3 w h64 fun a' h' => ho a' (by
          rcases List.mem_append.1 h' with h' | h' <;> simp [h'])]
        show rd (scrub s₁.m a.base sz) w = _
        rw [hscr _ _ _ _ (by rw [hsz]; exact ho a (by simp)), hko w h64 ho]
        exact hT0 w h64
      · by_cases e : a' ∈ L ++ R
        · exact V3 f hfi a' e hn' w h1 h2
        · obtain rfl : a' = a := by
            rcases List.mem_append.1 h' with h' | h'
            · exact absurd (List.mem_append_left _ h') e
            · exact (List.mem_cons.1 h').resolve_right fun h' => e (List.mem_append_right _ h')
          have hpg := (hI.layout.placed a' (by simp)).1
          rw [O3 w (by dsimp only [Addr] at *; omega) fun a₂ h₂ => by
            have := hI.layout.apart_mid h₂
            unfold ArenaDisjoint Arena.span at this
            dsimp only [Addr] at *; omega]
          exact hfi _ _ _ w h1 (by rw [hsz]; exact h2)
    · obtain ⟨s', xs', run, hI', hmr', hlen', E3, U3, O3, V3⟩ := purgeLoopWith_spec hscr B
        (n := n) (A := A ++ [x]) hI hmr hF.touched (by rw [hio]; simp) hf hnB
      have hfil : as.filter (fun a => !visited (x :: B) a) = as.filter fun a => !visited B a := by
        refine List.filter_congr fun a' h' => ?_
        rw [← hmh, visited_skip fun e => hb1 ?_]
        rw [← hI.layout.block_unique h' ha (x := headerOf x) (by simp [e]) hba]; exact e
      rw [hfil]
      exact ⟨s', xs', (purgeLoopWith_cons hsucc (purgeBlockWith_none hw)).trans run, hI', hmr',
        hlen', E0.trans E3, U3, fun w h64 ho => (O3 w h64 ho).trans (hT0 w h64), V3⟩

/-! ## Theorem 9 -/

omit [LawfulWordMem σ] in
/-- A block alone in its arena is large enough for `purge`'s walk, when it starts where an arena's
first block may. `min_purgeable` asks for 65,448 bytes only (`minPurgeable_toNat`). -/
theorem large_of_alone {m : σ} {as : List Arena} (h : Layout m as) {a : Arena} (ha : a ∈ as)
    {b : Addr} (hb : a.blocks = [b]) (hf : a.Fronted) : 65456 ≤ (size m b).toNat := by
  have ht := h.tiled a ha
  obtain ⟨-, -, hl⟩ := h.placed a ha
  have hnb := next_eq m b
  have hbd := ht.bounds b (by simp [hb])
  obtain ⟨c, hc, hn⟩ := hf
  rw [hb] at hc
  obtain rfl : b = c := Option.some.inj hc
  have hN : next m b = endFence a.base a.len := by
    have ht' : Tiled m a.base a.len ([] ++ b :: []) := by rw [← hb]; exact ht
    obtain ⟨-, -, -, B, hB⟩ := ht'.around
    exact (List.cons.inj hB).1.symm
  unfold Near at hn
  unfold endFence at hN
  dsimp only [Addr] at *; omega

/-- **Theorem 9, `purge`.** From the invariant with nothing in hand, it succeeds, and the invariant
holds on the arenas left, with an empty cache. It gives the OS arenas that are idle, each once, and
nothing else; every allocation keeps its place, its size and its data; and if every arena's first
block is where `Near` says, which holds in every run (`GoodAt.fronts`), no idle arena is left
(`Purged`). All of it whatever becomes of the words of an arena once it is unmapped (`scrub`), and
it writes none of them. The fuel is two more than the number of indexed nodes: the flush may index
one. `purge_spec_needs_inv`, `purge_spec_needs_fronts` and `purgeWith_spec_needs_scrubs` show that
each condition is needed. -/
theorem purgeWith_spec {scrub : σ → Addr → Usize → σ} (hscr : Scrubs scrub) {s : State σ}
    {as : List Arena} {xs : List Addr} {fuel : Nat} (h : Inv s as xs [])
    (hf : s.indexed.length + 2 ≤ fuel) :
    ∃ s' as' xs', purgeWith scrub fuel s = some ((), s') ∧ Inv s' as' xs' [] ∧ s'.mr = none ∧
      s'.indexed.length ≤ s.indexed.length + 1 ∧ Purged scrub s as s' as' := by
  obtain ⟨s₁, xs₁, run1, hI1, hmr1, hl1, hk1, hp1, O1, es, hes, hlog1⟩ :=
    attach_spec (bl := none) (hand := []) (fuel := fuel) h h.coalesced (by omega)
  have E1 : Evolves s as s₁ as none none := .of_keeps hk1 hp1
    (fun c hc => (h.free_stored hc).2) (by rw [hlog1]; exact mapped_attached hes.quiet)
  obtain ⟨t, g, hF⟩ := hI1.tree
  obtain ⟨r, hlb, hr⟩ := treeLowerBound_spec (fuel := fuel) hF minPurgeable (by omega)
  obtain ⟨hI2, hk2, hp2⟩ := hI1.touch
  have E2 : Evolves s₁ as { s₁ with m := treeHeadPtr s₁.m } as none none :=
    .of_keeps hk2 hp2 (by simp) rfl
  obtain ⟨A, B, hio, hrB, hA⟩ : ∃ A B, inOrder t g = A ++ B ∧ r = B.head? ∧
      ∀ x ∈ A, ¬ minPurgeable ≤ size s₁.m (headerOf x) := by
    cases hr with
    | @found A B a e _ hA => exact ⟨A, a :: B, e, rfl, hA⟩
    | none hA => exact ⟨inOrder t g, [], by simp, rfl, hA⟩
  have hBl : B.length ≤ s₁.indexed.length := by
    have := hF.inOrder_nodup.length_le_of_subset fun x hx => hF.mem_inOrder.1 hx
    rw [hio, List.length_append] at this; omega
  obtain ⟨s₃, xs₃, run3, hI3, hmr3, hl3, E3, U3, O3, V3⟩ := purgeLoopWith_spec hscr B (n := fuel)
    (fuel := fuel) hI2 hmr1 hF.touched hio (by show s₁.indexed.length ≤ _; omega) (by omega)
  have hl3' : s₃.indexed.length ≤ s₁.indexed.length := hl3
  obtain ⟨s₄, xs₄, run4, hI4, hmr4, hl4, hk4, hp4, -, es4, hes4, hlog4⟩ :=
    attach_spec (bl := none) (hand := []) (fuel := fuel) hI3 hI3.coalesced (by omega)
  have E4 : Evolves s₃ _ s₄ _ none none := .of_keeps hk4 hp4
    (fun c hc => (hI3.free_stored hc).2) (by rw [hlog4]; exact mapped_attached hes4.quiet)
  have h34 := (Prod.mk.inj (Option.some.inj ((attach_none fuel none hmr3).symm.trans run4))).2
  have hl4' : s₄.indexed.length = s₃.indexed.length := by rw [← h34]
  have hm4 : s₄.m = s₃.m := by rw [← h34]
  refine ⟨s₄, as.filter (fun a => !visited B a), xs₄, ?_, hI4, hmr4, by omega,
    List.filter_sublist, fun a ha => ?_, fun hfr a ha' => ?_,
    ((Unmapped.quiet (by rw [hlog1, List.append_assoc]) (hes.osEvents none)).trans U3).trans
      (.quiet (by rw [hlog4, List.append_assoc]) (hes4.osEvents none)),
    ((E1.trans E2).trans E3).trans E4, fun w h64 ho => ?_, fun f hfi a ha hn w h1 h2 => ?_⟩
  · unfold purgeWith
    rw [bind_run run1, bind_run (s₁ := s₁) (a := s₁.m) rfl,
      bind_run (s₁ := s₁) (a := (treeHeadPtr s₁.m, r)) (by unfold liftOpt; rw [hlb]; rfl)]
    show (setMem (treeHeadPtr s₁.m) >>= fun _ => _) s₁ = _
    rw [bind_run (s₁ := { s₁ with m := treeHeadPtr s₁.m }) (a := ()) rfl, hrB, bind_run run3]
    exact run4
  · cases hv : visited B a with
    | false => exact .inl (List.mem_filter.2 ⟨ha, by rw [hv]; rfl⟩)
    | true =>
      right
      unfold visited at hv
      split at hv
      next b e =>
        have hm := hF.mem_inOrder.1 (by
          rw [hio]; exact List.mem_append_right A (of_decide_eq_true hv))
        have h1 := (hI1.free_stored (hI1.indexed_block hm).2)
        rw [headerOf_mem] at h1
        exact ⟨b, e, (hk1.fields h1.1.header).used ▸ h1.2⟩
      · cases hv
  · rintro ⟨b, e, hu⟩
    obtain ⟨ha, hv⟩ := List.mem_filter.1 ha'
    have hbr4 : Real (as.filter fun a => !visited B a) b := ⟨a, ha', by simp [e]⟩
    have hbr : Real as b := ⟨a, ha, by simp [e]⟩
    rw [(hk4.fields hbr4.header).used] at hu
    have hu1 : used s₁.m b = false := by
      cases h1 : used s₁.m b with
      | false => rfl
      | true =>
        have := ((E2.trans E3).kept b hbr h1 (by simp)).2.1
        rw [hu] at this; cases this
    have hz : minPurgeable ≤ size s₁.m b := BitVec.le_def.2 (by
      have := large_of_alone hI1.layout ha e (hfr a ha)
      rw [minPurgeable_toNat]; omega)
    have hst := (hI1.stored b).2 ⟨hbr, hu1⟩
    have hbi : mem b ∈ s₁.indexed := by
      simp only [held, hmr1, Option.toList_none, List.nil_append, List.append_nil,
        List.mem_append] at hst
      rcases hst with hst | hst
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hst
        rwa [(hI1.indexed_block hn).1]
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hst
        have := BitVec.le_trans hz (hI1.small y hy)
        exact absurd this (by decide)
    have hbB : mem b ∈ B := by
      have := hF.mem_inOrder.2 hbi
      rw [hio] at this
      refine (List.mem_append.1 this).resolve_left fun hm => hA _ hm ?_
      rw [headerOf_mem]; exact hz
    rw [visited_one e, decide_eq_true hbB] at hv
    cases hv
  · rw [hm4, O3 w h64 ho]
    exact (hF.touch.2 w (.inr h64)).trans (O1 w h64 ho)
  · rw [hm4]; exact V3 f hfi a ha hn w h1 h2

/-- **Theorem 9, for `purge` itself** (`purgeWith_spec`). -/
theorem purge_spec {s : State σ} {as : List Arena} {xs : List Addr} {fuel : Nat}
    (h : Inv s as xs []) (hf : s.indexed.length + 2 ≤ fuel) :
    ∃ s' as' xs', purge fuel s = some ((), s') ∧ Inv s' as' xs' [] ∧ s'.mr = none ∧
      s'.indexed.length ≤ s.indexed.length + 1 ∧ Purged (fun m _ _ => m) s as s' as' := by
  have := purgeWith_spec (scrub := fun m _ _ => m) (fun _ _ _ _ _ => rfl) h hf
  rwa [purgeWith_id] at this

/-! ## Each condition is needed -/

/-- A `purge` that does not run out of fuel, with its result as a term, so that only the kernel
computes it. -/
private theorem purgeWith_isSome {scrub : Mem → Addr → Usize → Mem} {fuel : Nat} {s : State Mem}
    (h : (purgeWith scrub fuel s).isSome = true) :
    purgeWith scrub fuel s = some ((), ((purgeWith scrub fuel s).getD ((), State.empty)).2) := by
  obtain ⟨⟨⟨⟩, s'⟩, e⟩ := Option.isSome_iff_exists.1 h
  rw [e]; rfl

/-- `purge_spec_needs_inv`'s state: one arena of one page, whose one block, 65552, is cached and
used, as when a program writes through a freed pointer. -/
private noncomputable def cexReused : State Mem := { cexCut [] [65552] with mr := some 65552 }

/-- **`purge_spec` needs the invariant.** The cached block is used: `purge` unmaps its arena, and
what the block holds is lost. -/
theorem purge_spec_needs_inv :
    (¬ ∃ xs, Inv cexReused [⟨65536, 65536, [65552]⟩] xs []) ∧ cexReused.indexed.length + 2 ≤ 3 ∧
    ∃ s', purge 3 cexReused = some ((), s') ∧
      ¬ ∃ as', Evolves cexReused [⟨65536, 65536, [65552]⟩] s' as' none none := by
  rw [← purgeWith_id]
  refine ⟨fun ⟨xs, h⟩ => ?_, by decide +kernel, _, purgeWith_isSome (by decide +kernel),
    fun ⟨as', h⟩ => ?_⟩
  · exact absurd (h.free (b := 65552) (by simp [held, cexReused])).2 (by decide +kernel)
  · obtain ⟨⟨a, ha, -⟩, -⟩ := h.kept 65552 (real_iff.2 (by decide)) (by decide +kernel) (by simp)
    have := (h.arenas (by decide +kernel)).trans (b := _) (c := []) (by decide +kernel)
    rw [List.map_eq_nil_iff.1 this] at ha
    cases ha

/-- `purge_spec_needs_fronts`'s state: one arena of one page, whose one block, free and cached, is
64 bytes after the base: a shift by 48 bytes, which `alignBlock_spec` rules out. -/
private noncomputable def cexSkipped : State Mem :=
  match shift 65552 48 (cexCut [] []) with
  | some (b, s) => { s with mr := some b }
  | none => State.empty

/-- **`Purged.complete` needs the arenas' first blocks near their bases.** The
block has 65,440 bytes, less than the 65,448 of `min_purgeable`: `purge` leaves its idle arena
mapped. -/
theorem purge_spec_needs_fronts :
    Inv cexSkipped [⟨65536, 65536, [65600]⟩] [] [] ∧ cexSkipped.indexed.length + 2 ≤ 3 ∧
    (¬ ∀ a ∈ [(⟨65536, 65536, [65600]⟩ : Arena)], a.Fronted) ∧
    ∃ s', purge 3 cexSkipped = some ((), s') ∧
      ¬ ∃ as' xs', Inv s' as' xs' [] ∧ (∀ a ∈ as', ¬ Idle s'.m a) ∧
        Evolves cexSkipped [⟨65536, 65536, [65600]⟩] s' as' none none := by
  rw [← purgeWith_id]
  refine ⟨Checks.inv (by decide +kernel), by decide +kernel, fun h => ?_, _,
    purgeWith_isSome (by decide +kernel), fun ⟨as', xs', hI, hid, h⟩ => ?_⟩
  · obtain ⟨b, hb, hn⟩ := h _ (List.mem_singleton.2 rfl)
    rw [← Option.some.inj hb] at hn
    exact absurd hn (by unfold Near; decide)
  · have := (h.arenas (by decide +kernel)).trans (b := _) (c := [(65536, 65536)])
      (by decide +kernel)
    obtain ⟨a, as₂, rfl, ha, -⟩ := List.map_eq_cons_iff.1 this
    obtain ⟨base, len, bs⟩ := a
    cases ha
    have e := Tiled.unique (base := 65536) (len := 65536) (ys := [65600])
      (hI.layout.tiled _ List.mem_cons_self) (by decide +kernel)
    exact hid _ List.mem_cons_self ⟨65600, e, by decide +kernel⟩

/-- `purgeWith_spec_needs_scrubs`'s state: two arenas of one page, the one at 65536 a used block,
the one at 131072 a free one, cached. -/
private noncomputable def cexTwoArenas : State Mem :=
  match grow 0 (some 131072) 256 (cexCut [] [65552]) with
  | some (b, s) => { s with mr := b }
  | none => State.empty

/-- **`purgeWith_spec` needs `scrub` to stay in the region unmapped.** Here it clears the size word
of a block of the other arena: the block is no longer used. -/
theorem purgeWith_spec_needs_scrubs :
    let scrub : Mem → Addr → Usize → Mem := fun m _ _ => wr m 65560 0
    let as : List Arena := [⟨131072, 65536, [131088]⟩, ⟨65536, 65536, [65552]⟩]
    ¬ Scrubs scrub ∧ Inv cexTwoArenas as [] [] ∧ cexTwoArenas.indexed.length + 2 ≤ 3 ∧
    ∃ s', purgeWith scrub 3 cexTwoArenas = some ((), s') ∧
      ¬ ∃ as', Evolves cexTwoArenas as s' as' none none := by
  refine ⟨fun h => ?_, Checks.inv (by decide +kernel), by decide +kernel, _,
    purgeWith_isSome (by decide +kernel), fun ⟨as', h⟩ => ?_⟩
  · exact absurd (h cexTwoArenas.m 131072 65536 65560 (.inl (by decide))) (by decide +kernel)
  · exact absurd (h.kept 65552 (real_iff.2 (by decide)) (by decide +kernel) (by simp)).2.1
      (by decide +kernel)

end Oris.Mem
