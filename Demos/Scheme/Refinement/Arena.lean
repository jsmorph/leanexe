module

public import Demos.Scheme.Machine.Run
public import LeanExe.Dialect.ArrayLemmas
public import LeanExe.Dialect.Lemmas

@[expose] public section

/-! The arena of the executable interpreter as the refinement proof reads it: the words of
references and of kinds, the shape invariant of the machine record, the effect of each helper that
allocates or writes a slot, and the runs of the machine.

A slot is named by its index, a natural number, and `ref i` is the word that refers to it.  Every
lemma about a helper states the record after the helper as an update of the record before it, or
the read of a slot after it, so that the proofs of the parts unfold one helper at a time.  `Reach`
counts the steps of `step` from a machine whose outcome is not decided and whose phase is not
`DONE`, which are the steps that `runWith` takes until its first collection. -/

namespace Demos.Scheme.Refinement

open Demos.Scheme.Machine

/-! ## Words -/

/-- The word that refers to slot `i`. -/
def ref (i : Nat) : UInt64 := mkRef (UInt64.ofNat i)

theorem ref_toNat {i : Nat} (hi : i < 2 ^ 61) : (ref i).toNat = 8 * i + 1 := by
  unfold ref mkRef
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega),
    show (3 : UInt64).toNat % 64 = 3 from rfl, show (1 : UInt64).toNat = 1 from rfl,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have := Nat.shiftLeft_add_eq_or_of_lt (i := 3) (b := 1) (by omega) i
  rw [Nat.shiftLeft_eq] at this
  omega

theorem refIdx_ref {i : Nat} (hi : i < 2 ^ 61) : ((ref i) >>> 3).toNat = i := by
  rw [UInt64.toNat_shiftRight, ref_toNat hi, show (3 : UInt64).toNat % 64 = 3 from rfl,
    Nat.shiftRight_eq_div_pow]
  omega

theorem ref_inj {i j : Nat} (hi : i < 2 ^ 61) (hj : j < 2 ^ 61) : ref i = ref j ↔ i = j := by
  constructor
  · intro h
    have := congrArg UInt64.toNat h
    rw [ref_toNat hi, ref_toNat hj] at this
    omega
  · rintro rfl; rfl

theorem tag_ref {i : Nat} (hi : i < 2 ^ 61) : (ref i) &&& 7 = 1 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, ref_toNat hi, show (7 : UInt64).toNat = 2 ^ 3 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  show (8 * i + 1) % 8 = 1
  omega

theorem isRef_ref {i : Nat} (hi : i < 2 ^ 61) : isRef (ref i) = true := by
  unfold isRef; rw [tag_ref hi]; rfl

theorem slotAt_ref (h : Array Slot) {i : Nat} (hi : i < 2 ^ 61) : slotAt h (ref i) = h[i]! := by
  unfold slotAt; rw [refIdx_ref hi]

theorem mkRef_eq_ref {t : UInt64} (_ht : t.toNat < 2 ^ 61) : mkRef t = ref t.toNat := by
  unfold ref; rw [UInt64.ofNat_toNat]

/-- A word whose tag is not 1 refers to no slot. -/
theorem ne_ref_of_tag {w : UInt64} (hw : w &&& 7 ≠ 1) {i : Nat} (hi : i < 2 ^ 61) : w ≠ ref i := by
  rintro rfl; exact hw (tag_ref hi)

/-! ## Kind words -/

theorem lor_mul_add {a b i : Nat} (hb : b < 2 ^ i) : a * 2 ^ i ||| b = a * 2 ^ i + b := by
  have := Nat.shiftLeft_add_eq_or_of_lt (a := a) hb
  rw [Nat.shiftLeft_eq] at this
  exact this.symm

/-- The number of a kind word: a count of `2^32` or more loses its high bits. -/
theorem mkKind_toNat_mod (k s n : UInt64) (hk : k < 65536) (hs : s < 65536) :
    (mkKind k s n).toNat = k.toNat + s.toNat * 65536 + n.toNat % 4294967296 * 4294967296 := by
  unfold mkKind
  have hk' : k.toNat < 65536 := hk
  have hs' : s.toNat < 65536 := hs
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, show (16 : UInt64).toNat = 16 from rfl,
    show (32 : UInt64).toNat = 32 from rfl, Nat.shiftLeft_eq]
  have hn : n.toNat * 2 ^ 32 % 2 ^ 64 = n.toNat % 2 ^ 32 * 2 ^ 32 := by omega
  rw [Nat.mod_eq_of_lt (by omega : 16 < 64), Nat.mod_eq_of_lt (by omega : 32 < 64),
    Nat.mod_eq_of_lt (by omega : s.toNat * 2 ^ 16 < 2 ^ 64), hn, Nat.or_comm k.toNat,
    lor_mul_add (by omega : k.toNat < 2 ^ 16), Nat.or_comm,
    lor_mul_add (by omega : s.toNat * 2 ^ 16 + k.toNat < 2 ^ 32)]
  omega

theorem mkKind_toNat (k s n : UInt64) (hk : k < 65536) (hs : s < 65536) (hn : n < 4294967296) :
    (mkKind k s n).toNat = k.toNat + s.toNat * 65536 + n.toNat * 4294967296 := by
  have hn' : n.toNat < 4294967296 := hn
  rw [mkKind_toNat_mod k s n hk hs, Nat.mod_eq_of_lt hn']

theorem countOf_mkKind {k s n : UInt64} (hk : k < 65536) (hs : s < 65536) (hn : n < 4294967296) :
    countOf (mkKind k s n) = n := by
  apply UInt64.toNat_inj.mp
  unfold countOf
  rw [UInt64.toNat_shiftRight, mkKind_toNat k s n hk hs hn,
    show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]
  have : k.toNat < 65536 := hk
  have : s.toNat < 65536 := hs
  omega

theorem subOf_mkKind {k s n : UInt64} (hk : k < 65536) (hs : s < 256) :
    subOf (mkKind k s n) = s := by
  apply UInt64.toNat_inj.mp
  have hs' : s.toNat < 256 := hs
  unfold subOf
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, mkKind_toNat_mod k s n hk (by
    show s.toNat < 65536; omega), show (16 : UInt64).toNat % 64 = 16 from rfl,
    show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]
  have : k.toNat < 65536 := hk
  omega

theorem kindByte_mkKind {k s n : UInt64} (hk : k < 256) (hs : s < 65536) :
    kindByte (mkKind k s n) = k := by
  apply UInt64.toNat_inj.mp
  have hk' : k.toNat < 256 := hk
  unfold kindByte
  rw [UInt64.toNat_and, mkKind_toNat_mod k s n (by show k.toNat < 65536; omega) hs,
    show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- The mutability flag leaves the kind byte. -/
theorem kindByte_or_mutable (x : UInt64) : kindByte (x ||| MUTABLE) = kindByte x := by
  apply UInt64.toNat_inj.mp
  unfold kindByte
  rw [UInt64.toNat_and, UInt64.toNat_and, UInt64.toNat_or]
  show (x.toNat ||| 2 ^ 8) &&& 255 = x.toNat &&& 255
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hj : 8 = j
  · subst hj
    have : Nat.testBit 255 8 = false := by decide
    simp [this]
  · simp [hj]

theorem or_mutable_and (x : UInt64) : (x ||| MUTABLE) &&& MUTABLE = MUTABLE := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_or]
  show (x.toNat ||| 2 ^ 8) &&& 2 ^ 8 = 2 ^ 8
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hj : 8 = j
  · simp [hj]
  · simp [hj]

/-- A kind word whose kind is below 256 carries no mutability flag. -/
theorem mkKind_and_mutable {k s n : UInt64} (hk : k < 256) (hs : s < 65536) :
    mkKind k s n &&& MUTABLE = 0 := by
  apply UInt64.toNat_inj.mp
  have hk' : k.toNat < 256 := hk
  rw [UInt64.toNat_and, mkKind_toNat_mod k s n (by show k.toNat < 65536; omega) hs]
  show (k.toNat + s.toNat * 65536 + n.toNat % 4294967296 * 4294967296) &&& 2 ^ 8 = 0
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hj : 8 = j
  · subst hj
    simp only [decide_true, Bool.and_true, Nat.zero_testBit]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_false_iff_not]
    omega
  · simp [hj]

/-! ## The shape of the machine record -/

/-- The shape that every machine of a run keeps before its first collection: the arena holds `cap`
slots, at most `2^24`, the allocation index `top` lies from 1 to `cap` (or is 1 when `cap` is 0),
the output buffer holds `outCap` bytes, at least `outLen`, before the mark stack's `cap` words, and
the free list is empty, with the count 0.  Part G5 of the plan restates the invariant with the free
list. -/
structure Inv (m : Machine) : Prop where
  size : m.heap.size = m.cap.toNat
  cap_le : m.cap.toNat ≤ 2 ^ 24
  top_pos : 1 ≤ m.top.toNat
  top_le : m.top.toNat ≤ max m.cap.toNat 1
  out_size : m.out.size = m.outCap.toNat + m.cap.toNat
  len_le : m.outLen.toNat ≤ m.outCap.toNat
  outCap_le : m.outCap.toNat ≤ 2 ^ 24
  free : m.free = NONE
  nfree : m.nfree = 0

theorem Inv.top_lt {m : Machine} (hm : Inv m) : m.top.toNat < 2 ^ 24 + 1 := by
  have := hm.top_le; have := hm.cap_le; omega

/-- Every field of the record other than the arena, the allocation index, and the value
register. -/
def SameRegs (m m' : Machine) : Prop :=
  m' = { m with heap := m'.heap, top := m'.top, val := m'.val }

/-! ## Allocation and writes -/

theorem allocSlot_ok {m : Machine} (hf : m.free = NONE) (h : m.top < m.cap)
    (kind a b c d : UInt64) :
    allocSlot m kind a b c d =
      { m with heap := m.heap.set! m.top.toNat ⟨kind, a, b, c, d⟩, val := mkRef m.top,
               top := m.top + 1 } := by
  unfold allocSlot; rw [if_neg (by rw [hf]; decide), ite_eq_left h]

theorem allocSlot_full {m : Machine} (hf : m.free = NONE) (h : ¬ m.top < m.cap)
    (kind a b c d : UInt64) :
    allocSlot m kind a b c d = fail m S_SPACE 0 := by
  unfold allocSlot; rw [if_neg (by rw [hf]; decide), ite_eq_right h]

/-- An allocation from an empty free list leaves the list empty. -/
theorem allocSlot_free {m : Machine} (hf : m.free = NONE) (kind a b c d : UInt64) :
    (allocSlot m kind a b c d).free = NONE := by
  by_cases h : m.top < m.cap
  · rw [allocSlot_ok hf h]; exact hf
  · rw [allocSlot_full hf h]; unfold fail; split <;> exact hf

theorem fail_of_status {m : Machine} (h : m.status ≠ 0) (st d : UInt64) : fail m st d = m := by
  unfold fail; simp [h]

theorem fail_of_zero {m : Machine} (h : m.status = 0) (st d : UInt64) :
    fail m st d = { m with status := st, detail := d, mode := DONE } := by
  unfold fail; simp [h]

theorem top_succ_toNat {m : Machine} (hm : Inv m) (h : m.top < m.cap) :
    (m.top + 1).toNat = m.top.toNat + 1 := by
  have : m.top.toNat < m.cap.toNat := h
  have := hm.cap_le
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

theorem allocSlot_inv {m : Machine} (hm : Inv m) (kind a b c d : UInt64) :
    Inv (allocSlot m kind a b c d) := by
  by_cases h : m.top < m.cap
  · rw [allocSlot_ok hm.free h]
    have hlt : m.top.toNat < m.cap.toNat := h
    refine ⟨?_, hm.cap_le, ?_, ?_, hm.out_size, hm.len_le, hm.outCap_le, hm.free, hm.nfree⟩
    · simp [hm.size]
    · show 1 ≤ (m.top + 1).toNat
      rw [top_succ_toNat hm h]; omega
    · show (m.top + 1).toNat ≤ max m.cap.toNat 1
      rw [top_succ_toNat hm h]; omega
  · rw [allocSlot_full hm.free h]
    unfold fail; split
    · exact ⟨hm.size, hm.cap_le, hm.top_pos, hm.top_le, hm.out_size, hm.len_le, hm.outCap_le,
        hm.free, hm.nfree⟩
    · exact hm

/-- The slots of the arena after a successful allocation. -/
theorem allocSlot_get {m : Machine} (hm : Inv m) (h : m.top < m.cap) (kind a b c d : UInt64)
    (j : Nat) : (allocSlot m kind a b c d).heap[j]! =
      if j = m.top.toNat then ⟨kind, a, b, c, d⟩ else m.heap[j]! := by
  rw [allocSlot_ok hm.free h]
  exact LeanExe.Dialect.get_set _ _ _ _ (by rw [hm.size]; exact h)

theorem allocSlot_get_lt {m : Machine} (hm : Inv m) (kind a b c d : UInt64) {j : Nat}
    (hj : j < m.top.toNat) : (allocSlot m kind a b c d).heap[j]! = m.heap[j]! := by
  by_cases h : m.top < m.cap
  · rw [allocSlot_get hm h]; simp [Nat.ne_of_lt hj]
  · rw [allocSlot_full hm.free h]; unfold fail; split <;> rfl

theorem allocSlot_val {m : Machine} (hm : Inv m) (h : m.top < m.cap) (kind a b c d : UInt64) :
    (allocSlot m kind a b c d).val = ref m.top.toNat := by
  rw [allocSlot_ok hm.free h]; exact mkRef_eq_ref (by have := hm.top_lt; omega)

theorem allocSlot_top {m : Machine} (hm : Inv m) (h : m.top < m.cap) (kind a b c d : UInt64) :
    (allocSlot m kind a b c d).top.toNat = m.top.toNat + 1 := by
  rw [allocSlot_ok hm.free h]; exact top_succ_toNat hm h

/-- A write of slot `i` with the slot `s'`, as `setA` to `setD` and `setCount` perform it. -/
theorem set_get {h : Array Slot} {i : Nat} (hi : i < h.size) (s' : Slot) (j : Nat) :
    (h.set! i s')[j]! = if j = i then s' else h[j]! := LeanExe.Dialect.get_set _ _ _ _ hi

theorem set_get_out {h : Array Slot} {i : Nat} (hi : ¬ i < h.size) (s' : Slot) :
    h.set! i s' = h := by
  simp only [Array.set!_eq_setIfInBounds]
  exact Array.setIfInBounds_eq_of_size_le (by omega)

theorem setA_eq (m : Machine) {i : Nat} (hi : i < 2 ^ 61) (w : UInt64) :
    setA m (ref i) w =
      { m with heap := m.heap.set! i ⟨(m.heap[i]!).kind, w, (m.heap[i]!).b, (m.heap[i]!).c,
                                     (m.heap[i]!).d⟩ } := by
  unfold setA; rw [slotAt_ref _ hi, refIdx_ref hi]

theorem setB_eq (m : Machine) {i : Nat} (hi : i < 2 ^ 61) (w : UInt64) :
    setB m (ref i) w =
      { m with heap := m.heap.set! i ⟨(m.heap[i]!).kind, (m.heap[i]!).a, w, (m.heap[i]!).c,
                                     (m.heap[i]!).d⟩ } := by
  unfold setB; rw [slotAt_ref _ hi, refIdx_ref hi]

theorem setC_eq (m : Machine) {i : Nat} (hi : i < 2 ^ 61) (w : UInt64) :
    setC m (ref i) w =
      { m with heap := m.heap.set! i ⟨(m.heap[i]!).kind, (m.heap[i]!).a, (m.heap[i]!).b, w,
                                     (m.heap[i]!).d⟩ } := by
  unfold setC; rw [slotAt_ref _ hi, refIdx_ref hi]

theorem setD_eq (m : Machine) {i : Nat} (hi : i < 2 ^ 61) (w : UInt64) :
    setD m (ref i) w =
      { m with heap := m.heap.set! i ⟨(m.heap[i]!).kind, (m.heap[i]!).a, (m.heap[i]!).b,
                                     (m.heap[i]!).c, w⟩ } := by
  unfold setD; rw [slotAt_ref _ hi, refIdx_ref hi]

theorem setCount_eq (m : Machine) {i : Nat} (hi : i < 2 ^ 61) (sub n : UInt64) :
    setCount m (ref i) sub n =
      { m with heap := m.heap.set! i ⟨mkKind K_FRAME sub n, (m.heap[i]!).a, (m.heap[i]!).b,
                                     (m.heap[i]!).c, (m.heap[i]!).d⟩ } := by
  unfold setCount; rw [slotAt_ref _ hi, refIdx_ref hi]

/-- A write of one slot keeps the shape. -/
theorem inv_set {m : Machine} (hm : Inv m) (i : Nat) (s' : Slot) :
    Inv { m with heap := m.heap.set! i s' } :=
  ⟨by simp [hm.size], hm.cap_le, hm.top_pos, hm.top_le, hm.out_size, hm.len_le, hm.outCap_le,
    hm.free, hm.nfree⟩

theorem pushFrame_eq (m : Machine) (sub b c d : UInt64) :
    pushFrame m sub b c d =
      let m' := allocSlot m (mkKind K_FRAME sub 0) m.k b c d
      { m' with k := m'.val } := rfl

theorem pushFrame_ok {m : Machine} (hm : Inv m) (h : m.top < m.cap) (sub b c d : UInt64) :
    pushFrame m sub b c d =
      { m with heap := m.heap.set! m.top.toNat ⟨mkKind K_FRAME sub 0, m.k, b, c, d⟩,
               val := ref m.top.toNat, top := m.top + 1, k := ref m.top.toNat } := by
  unfold pushFrame; rw [allocSlot_ok hm.free h, mkRef_eq_ref (by have := hm.top_lt; omega)]

theorem pushFrameN_ok {m : Machine} (hm : Inv m) (h : m.top < m.cap) (sub n b c d : UInt64) :
    pushFrameN m sub n b c d =
      { m with heap := m.heap.set! m.top.toNat ⟨mkKind K_FRAME sub n, m.k, b, c, d⟩,
               val := ref m.top.toNat, top := m.top + 1, k := ref m.top.toNat } := by
  unfold pushFrameN; rw [allocSlot_ok hm.free h, mkRef_eq_ref (by have := hm.top_lt; omega)]

theorem pushFrame_full {m : Machine} (hf : m.free = NONE) (h : ¬ m.top < m.cap)
    (sub b c d : UInt64) : (pushFrame m sub b c d).status = (fail m S_SPACE 0).status := by
  unfold pushFrame; rw [allocSlot_full hf h]

theorem pushFrameN_full {m : Machine} (hf : m.free = NONE) (h : ¬ m.top < m.cap)
    (sub n b c d : UInt64) : (pushFrameN m sub n b c d).status = (fail m S_SPACE 0).status := by
  unfold pushFrameN; rw [allocSlot_full hf h]

/-! ## Runs -/

/-- `Reach names src n m m'`: `n` steps of the run lead from `m` to `m'`, each taken from a
machine whose outcome is not decided and whose phase is not `DONE`. -/
inductive Reach (names : Array UInt64) (src : LeanExe.Bytes) : Nat → Machine → Machine → Prop
  | refl (m : Machine) : Reach names src 0 m m
  | next {n : Nat} {m m' : Machine} : m.status = 0 → m.mode ≠ DONE →
      Reach names src n (Demos.Scheme.Machine.step names src m) m' → Reach names src (n + 1) m m'

namespace Reach

variable {names : Array UInt64} {src : LeanExe.Bytes}

theorem trans {a b : Nat} {m₁ m₂ m₃ : Machine} (h₁ : Reach names src a m₁ m₂)
    (h₂ : Reach names src b m₂ m₃) : Reach names src (a + b) m₁ m₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | next hs hd _ ih =>
    rw [Nat.add_right_comm]
    exact .next hs hd (ih h₂)

theorem one {m : Machine} (hs : m.status = 0) (hd : m.mode ≠ DONE) :
    Reach names src 1 m (step names src m) := .next hs hd (.refl _)

end Reach

/-- The run of `step` from `m` for `fuel` steps: the loop of `runWith` with `step` in place of
`runStep`, which is the loop of `runWith` while no collection runs.  Part G6 of the plan relates the
loop of `runStep` to `Reach`. -/
def runFrom (names : Array UInt64) (src : LeanExe.Bytes) (fuel : Nat) (m : Machine) : Machine :=
  LeanExe.repeatWhile.go (fun m => m.status == 0 && m.mode != DONE)
    (fun m => step names src m) fuel m

/-- `n` steps that end at a stopped machine are the run's steps for any fuel of at least `n`. -/
theorem runFrom_of_reach {names : Array UInt64} {src : LeanExe.Bytes} {n : Nat} {m m' : Machine}
    (hr : Reach names src n m m') (hstop : ¬ (m'.status = 0 ∧ m'.mode ≠ DONE)) {fuel : Nat}
    (hf : n ≤ fuel) : runFrom names src fuel m = m' := by
  induction hr generalizing fuel with
  | refl m =>
    cases fuel with
    | zero => rfl
    | succ f =>
      unfold runFrom; rw [LeanExe.repeatWhile.go]
      have : (m.status == 0 && m.mode != DONE) = false := by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
        by_cases h : m.status = 0
        · exact Or.inr (Classical.byContradiction fun hd => hstop ⟨h, hd⟩)
        · exact Or.inl h
      rw [this]; rfl
  | @next k m₁ m₂ hs hd _ ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      unfold runFrom; rw [LeanExe.repeatWhile.go]
      have : (m₁.status == 0 && m₁.mode != DONE) = true := by simp [hs, hd]
      rw [this]; exact ih hstop (by omega)

end Demos.Scheme.Refinement
