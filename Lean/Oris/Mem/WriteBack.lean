-- SPDX-License-Identifier: MIT OR Apache-2.0
import Oris.Mem.View
import Oris.Mem.Rd

/-!
# The memory layer: the write-back reads back

Step 4a of the memory layer (`Lean/docs/memory-layer.md`, §14), §2's obligation 2. A tree
operation runs on the view `nodes m` and writes its records back (`Mem/View.lean`). When the
written records share no word and each can be encoded (`Encodable`), the view of the written
memory is the written heap on the list, and no word outside those records changes
(`writeBack_readsBack`); a record rewritten as it was keeps its
five words (`writeBack_keeps`). Every record read from memory can be encoded (`encodable_readRec`).
-/

namespace Oris.Mem
open Oris.Arith (Usize and_not_two_pow_sub_one)
open Oris.RB (Side)
open Oris.RB.Heap (Addr null NodeRec Heap)

/-- **The tag word keeps its three fields apart**: the pointer, the colour and the side read back
as written, for a pointer below `2^64` that is a multiple of 4. -/
theorem tagWord_fields {p : Addr} (c : Bool) (s : Side) (hp : p < 2^64) (h4 : p % 4 = 0) :
    tagPtr (tagWord p c s) = p ∧ tagRed (tagWord p c s) = c ∧ tagSide (tagWord p c s) = s := by
  have hp : (ofAddr p).toNat = p := toAddr_ofAddr hp
  have h0 : ofAddr p &&& 3 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, hp]
    exact (Nat.and_two_pow_sub_one_eq_mod p 2).trans h4
  have h1 : ofAddr p &&& 1 = 0 := by
    have : ofAddr p &&& 1 = ofAddr p &&& 3 &&& 1 := by rw [BitVec.and_assoc]; rfl
    rw [this, h0]; rfl
  have h2 : ofAddr p &&& 2 = 0 := by
    have : ofAddr p &&& 2 = ofAddr p &&& 3 &&& 2 := by rw [BitVec.and_assoc]; rfl
    rw [this, h0]; rfl
  have h3 : toAddr (ofAddr p &&& ~~~3) = p := by
    have := and_not_two_pow_sub_one (ofAddr p) 2 (by decide)
    rw [hp] at this
    exact this.trans (by dsimp only [Addr] at *; omega)
  have hz : ∀ k : Word, k &&& ~~~3 = 0 → toAddr ((ofAddr p ||| k) &&& ~~~3) = p := by
    intro k hk; rw [BitVec.and_or_distrib_right, hk]
    exact (congrArg toAddr BitVec.or_zero).trans h3
  unfold tagPtr tagRed tagSide tagWord
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.or_assoc]; exact hz _ (by cases c <;> cases s <;> rfl)
  · simp only [BitVec.or_assoc, BitVec.and_or_distrib_right, h1]
    cases c <;> cases s <;> rfl
  · simp only [BitVec.or_assoc, BitVec.and_or_distrib_right, h2]
    cases c <;> cases s <;> rfl

/-- Every record read from memory can be encoded: its words are below `2^64`, and `tagPtr` clears
the two tag bits. -/
theorem encodable_readRec {σ : Type} [WordMem σ] (m : σ) (a : Addr) : Encodable (readRec m a) := by
  refine ⟨BitVec.isLt _, BitVec.isLt _, BitVec.isLt _, BitVec.isLt _, BitVec.isLt _, ?_⟩
  have : tagPtr (rd m (parentAddr a)) = (rd m (parentAddr a)).toNat / 4 * 4 :=
    and_not_two_pow_sub_one (rd m (parentAddr a)) 2 (by decide)
  show tagPtr _ % 4 = 0
  rw [this]; exact Nat.mul_mod_left _ _

variable {σ : Type} [WordMem σ]

/-- A record depends on its 40 bytes alone. -/
theorem readRec_congr {m m' : σ} {a : Addr}
    (h : ∀ x, a ≤ x → x < a + 40 → rd m' x = rd m x) : readRec m' a = readRec m a := by
  have k : ∀ d : Nat, d < 40 → rd m' (a + d) = rd m (a + d) := fun d hd =>
    h _ (by dsimp only [Addr] at *; omega) (by dsimp only [Addr] at *; omega)
  have k0 : rd m' a = rd m a := k 0 (by decide)
  simp only [readRec, childAddr, neighbourAddr, parentAddr, k0, k 8 (by decide), k 16 (by decide),
    k 24 (by decide), k 32 (by decide)]

/-- **The tag word is determined by its three fields.** -/
theorem tagWord_self (w : Word) : tagWord (tagPtr w) (tagRed w) (tagSide w) = w := by
  have hp : ofAddr (tagPtr w) = w &&& ~~~3 := by
    unfold ofAddr tagPtr toAddr; exact BitVec.eq_of_toNat_eq (by simp)
  have h1 : w &&& 1 = w &&& 3 &&& 1 := by rw [BitVec.and_assoc]; rfl
  have h2 : w &&& 2 = w &&& 3 &&& 2 := by rw [BitVec.and_assoc]; rfl
  have hw : (w &&& ~~~3) ||| (w &&& 3) = w := by
    rw [← BitVec.and_or_distrib_left]; exact BitVec.and_allOnes
  have hk : (w &&& 3).toNat < 4 := by
    rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hc : w &&& 3 = 0 ∨ w &&& 3 = 1 ∨ w &&& 3 = 2 ∨ w &&& 3 = 3 := by
    have e : ∀ n : Nat, n < 2 ^ 64 → (w &&& 3).toNat = n → w &&& 3 = BitVec.ofNat 64 n :=
      fun n hn h => BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn])
    have : (w &&& 3).toNat = 0 ∨ (w &&& 3).toNat = 1 ∨ (w &&& 3).toNat = 2 ∨
      (w &&& 3).toNat = 3 := by omega
    exact this.imp (e 0 (by decide)) (.imp (e 1 (by decide)) (.imp (e 2 (by decide))
      (e 3 (by decide))))
  unfold tagWord tagRed tagSide
  rw [hp, h1, h2, BitVec.or_assoc]
  refine Eq.trans (congrArg ((w &&& ~~~3) ||| ·) ?_) hw
  rcases hc with h | h | h | h <;> rw [h] <;> rfl

/-- **A record determines its five words**: two memories with the same record at an address have
the same words there. -/
theorem rd_of_readRec_eq {m m' : σ} {a : Addr} (h : readRec m' a = readRec m a) (s : Side) :
    rd m' (childAddr a s) = rd m (childAddr a s) ∧
      rd m' (neighbourAddr a s) = rd m (neighbourAddr a s) ∧
      rd m' (parentAddr a) = rd m (parentAddr a) := by
  have hl : rd m' (childAddr a .left) = _ := BitVec.eq_of_toNat_eq (congrArg NodeRec.left h)
  have hr : rd m' (childAddr a .right) = _ := BitVec.eq_of_toNat_eq (congrArg NodeRec.right h)
  have hv : rd m' (neighbourAddr a .left) = _ := BitVec.eq_of_toNat_eq (congrArg NodeRec.prev h)
  have hn : rd m' (neighbourAddr a .right) = _ := BitVec.eq_of_toNat_eq (congrArg NodeRec.next h)
  have hp : rd m' (parentAddr a) = rd m (parentAddr a) := by
    have e1 : tagPtr (rd m' (parentAddr a)) = tagPtr (rd m (parentAddr a)) :=
      congrArg NodeRec.parent h
    have e2 : tagRed (rd m' (parentAddr a)) = tagRed (rd m (parentAddr a)) :=
      congrArg NodeRec.red h
    have e3 : tagSide (rd m' (parentAddr a)) = tagSide (rd m (parentAddr a)) :=
      congrArg NodeRec.side h
    rw [← tagWord_self (rd m' (parentAddr a)), e1, e2, e3, tagWord_self]
  cases s
  · exact ⟨hl, hv, hp⟩
  · exact ⟨hr, hn, hp⟩

variable [LawfulWordMem σ]

/-- **One record reads back as written**, when it can be encoded. -/
theorem readRec_writeRec (m : σ) (a : Addr) {r : NodeRec} (hr : Encodable r) :
    readRec (writeRec m a r) a = r := by
  obtain ⟨t1, t2, t3⟩ := tagWord_fields r.red r.side hr.parent.1 hr.parent.2
  have e8 : a + 8 ≠ a := by dsimp only [Addr] at *; omega
  unfold readRec writeRec
  simp (disch := (dsimp only [Addr] at *; omega)) only [childAddr, neighbourAddr, parentAddr,
    rd_wr_of_ne, LawfulWordMem.rd_wr_self, toAddr_ofAddr hr.left, toAddr_ofAddr hr.right,
    toAddr_ofAddr hr.prev, toAddr_ofAddr hr.next, t1, t2, t3]

/-- Writing a record changes no word outside its 40 bytes. -/
theorem writeRec_frame (m : σ) {a x : Addr} (r : NodeRec) (hx : x < a ∨ a + 40 ≤ x) :
    rd (writeRec m a r) x = rd m x := by
  unfold writeRec
  simp (disch := (dsimp only [Addr] at *; omega)) only [childAddr, neighbourAddr, parentAddr,
    rd_wr_of_ne]

/-- **The write-back changes no word outside its records.** -/
theorem writeBack_frame : ∀ (L : List Addr) (m : σ) (h : Heap) {x : Addr},
    (∀ a ∈ L, x < a ∨ a + 40 ≤ x) → rd (writeBack m L h) x = rd m x
  | [], _, _, _, _ => rfl
  | a :: L, m, h, x, hx => by
    show rd (writeBack (writeRec m a (h a)) L h) x = _
    rw [writeBack_frame L _ h fun b hb => hx b (List.mem_cons_of_mem _ hb)]
    exact writeRec_frame m _ (hx a List.mem_cons_self)

/-- **The write-back reads back**: on a list of records that share no word, the view of the
written memory is the written heap. -/
theorem nodes_writeBack : ∀ (L : List Addr) (m : σ) (h : Heap), L.Pairwise RecordsApart →
    (∀ a ∈ L, Encodable (h a)) → ∀ a ∈ L, nodes (writeBack m L h) a = h a
  | [], _, _, _, _, _, ha => by simp at ha
  | b :: L, m, h, hp, he, a, ha => by
    rw [List.pairwise_cons] at hp
    show nodes (writeBack (writeRec m b (h b)) L h) a = _
    rcases List.mem_cons.1 ha with e | ha
    · rw [e]
      refine (readRec_congr fun x h1 h2 => writeBack_frame L _ h fun c hc => ?_).trans
        (readRec_writeRec m b (he b List.mem_cons_self))
      have := hp.1 c hc
      unfold RecordsApart at this; dsimp only [Addr] at *; omega
    · exact nodes_writeBack L _ h hp.2 (fun c hc => he c (List.mem_cons_of_mem _ hc)) a ha

/-- **§2's obligation 2** (`WriteBackReadsBack`), for every memory with the laws. -/
theorem writeBack_readsBack (L : List Addr) : WriteBackReadsBack σ L := fun m h hp he =>
  ⟨nodes_writeBack L m h hp he, fun x hx => writeBack_frame L m h fun a ha => by
    have := hx a ha
    dsimp only [Addr] at *; omega⟩

/-- **What the write-back rewrites unchanged keeps its words**: a record of the list that the
written heap leaves as the memory holds it has the same five words afterwards. -/
theorem writeBack_keeps {L : List Addr} {m : σ} {h : Heap} (hp : L.Pairwise RecordsApart)
    (he : ∀ a ∈ L, Encodable (h a)) {a : Addr} (ha : a ∈ L) (hs : h a = nodes m a) (s : Side) :
    rd (writeBack m L h) (childAddr a s) = rd m (childAddr a s) ∧
      rd (writeBack m L h) (neighbourAddr a s) = rd m (neighbourAddr a s) ∧
      rd (writeBack m L h) (parentAddr a) = rd m (parentAddr a) :=
  rd_of_readRec_eq ((nodes_writeBack L m h hp he a ha).trans hs) s

/-! ## Each hypothesis is needed -/

/-- **`writeBack_readsBack` needs the records apart**: with two records 8 bytes apart, the second
written covers words of the first, which does not read back. -/
theorem writeBack_readsBack_needs_apart :
    ∃ h : Heap, (¬ [65536, 65544].Pairwise RecordsApart) ∧
      (∀ a ∈ [65536, 65544], Encodable (h a)) ∧
      ¬ ∀ a ∈ [65536, 65544], nodes (writeBack (WordMem.empty : Mem) [65536, 65544] h) a = h a := by
  refine ⟨fun a => { right := a }, by unfold RecordsApart; decide, fun a ha => ?_, fun h => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;>
      exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  · have := congrArg NodeRec.right (h 65536 (by decide))
    exact absurd this (by decide +kernel)

/-- **`writeBack_readsBack` needs the records encodable**: a `parent` of 2 reads back as 0, its bit
taken for the side's. -/
theorem writeBack_readsBack_needs_encodable :
    ∃ h : Heap, [65536].Pairwise RecordsApart ∧ ¬ Encodable (h 65536) ∧
      ¬ ∀ a ∈ [65536], nodes (writeBack (WordMem.empty : Mem) [65536] h) a = h a := by
  refine ⟨fun _ => { parent := 2 }, List.pairwise_singleton _ _,
    fun h => absurd h.parent.2 (by decide), fun h => ?_⟩
  have := congrArg NodeRec.parent (h 65536 (by decide))
  exact absurd this (by decide +kernel)

end Oris.Mem
