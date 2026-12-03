module

public import LeanExe.RV32.Proof.Slots
public import LeanExe.RV32.Proof.Div
public import LeanExe.ProofKit.Signed64

@[expose] public section

/-!
The registers that the register code of each `i64` operation of `LeanExe/RV32/Gen.lean` leaves,
after `LeanExe/M7/Proof/Pair.lean` and the word lemmas of `LeanExe/M7/Proof/Ops.lean`.  The code
takes the operands' words in x3:x4 and x5:x6, low words first.  `regs_simp` reads a register of the
state that `slotRun` gives: it rewrites each step of a register form with an equation that holds by
`rfl` and reads each register at the outermost write first.  Each `*_slot` lemma states that the
words that a sequence leaves are those of Talos's result, as `SlotRel` relates them, and each
`regs_*` lemma combines the two for the sequence of `Gen.lean`.

An addition takes its carry from `SLTU` of the low sum and an addend, and a subtraction its borrow
from `SLTU` of the low words.  A comparison computes `SLTU` or `SLT` of the high words and, as
`sub_lt_flag` states, the equality of the high words with the low words' `SLTU` through the
difference of the high words below that 0 or 1.  The signed order of two `UInt64`s is the order of
the signed high words, then of the unsigned low words (`slt_words`).

A shift selects with the mask of bit 5 of the amount (`maskOf_eq`) the words that a shift by 32
gives and then shifts the pair by the amount's low 5 bits `n`, with the cross term as a shift by 1
and by `31 - n` (`toNat_cross`).  `shl_core` and `shr_core` give the number of the shifted pair,
from `shl_pair_low` and `shr_pair_low` of the Cortex-M7's proofs.  The arithmetic shift agrees with
the logical one for a nonnegative operand, and for a negative one it is the complement of the
logical shift of the complement, which `not_cross` and `sra_neg` state of its words.
-/

namespace LeanExe.RV32

open Wasm LeanExe.ProofKit

variable {P : Platform} {σ : Nat → UInt32}

/-! ## Steps of register forms -/

theorem slotStep_add (d a b : Fin 8) (s : State) :
    slotStep P σ (.add d a b) s = { s.setX d (s.x a + s.x b) with pc := s.pc + 4 } := rfl

theorem slotStep_sub (d a b : Fin 8) (s : State) :
    slotStep P σ (.sub d a b) s = { s.setX d (s.x a - s.x b) with pc := s.pc + 4 } := rfl

theorem slotStep_and (d a b : Fin 8) (s : State) :
    slotStep P σ (.and d a b) s = { s.setX d (s.x a &&& s.x b) with pc := s.pc + 4 } := rfl

theorem slotStep_or (d a b : Fin 8) (s : State) :
    slotStep P σ (.or d a b) s = { s.setX d (s.x a ||| s.x b) with pc := s.pc + 4 } := rfl

theorem slotStep_xor (d a b : Fin 8) (s : State) :
    slotStep P σ (.xor d a b) s = { s.setX d (s.x a ^^^ s.x b) with pc := s.pc + 4 } := rfl

theorem slotStep_sll (d a b : Fin 8) (s : State) :
    slotStep P σ (.sll d a b) s = { s.setX d (s.x a <<< (s.x b % 32)) with pc := s.pc + 4 } := rfl

theorem slotStep_srl (d a b : Fin 8) (s : State) :
    slotStep P σ (.srl d a b) s = { s.setX d (s.x a >>> (s.x b % 32)) with pc := s.pc + 4 } := rfl

theorem slotStep_sra (d a b : Fin 8) (s : State) :
    slotStep P σ (.sra d a b) s =
      { s.setX d (sra (s.x a) (s.x b % 32).toNat) with pc := s.pc + 4 } := rfl

theorem slotStep_slt (d a b : Fin 8) (s : State) :
    slotStep P σ (.slt d a b) s =
      { s.setX d (flag (decide (sint (s.x a) < sint (s.x b)))) with pc := s.pc + 4 } := rfl

theorem slotStep_sltu (d a b : Fin 8) (s : State) :
    slotStep P σ (.sltu d a b) s =
      { s.setX d (flag (decide (s.x a < s.x b))) with pc := s.pc + 4 } := rfl

theorem slotStep_mul (d a b : Fin 8) (s : State) :
    slotStep P σ (.mul d a b) s = { s.setX d (s.x a * s.x b) with pc := s.pc + 4 } := rfl

theorem slotStep_mulhu (d a b : Fin 8) (s : State) :
    slotStep P σ (.mulhu d a b) s =
      { s.setX d (UInt32.ofNat ((s.x a).toNat * (s.x b).toNat / 4294967296)) with
        pc := s.pc + 4 } := rfl

theorem slotStep_addi (d a : Fin 8) (imm : Fin 4096) (s : State) :
    slotStep P σ (.addi d a imm) s =
      { s.setX d (s.x a + sext 12 imm.val) with pc := s.pc + 4 } := rfl

theorem slotStep_xori (d a : Fin 8) (imm : Fin 4096) (s : State) :
    slotStep P σ (.xori d a imm) s =
      { s.setX d (s.x a ^^^ sext 12 imm.val) with pc := s.pc + 4 } := rfl

theorem slotStep_sltiu (d a : Fin 8) (imm : Fin 4096) (s : State) :
    slotStep P σ (.sltiu d a imm) s =
      { s.setX d (flag (decide (s.x a < sext 12 imm.val))) with pc := s.pc + 4 } := rfl

theorem slotStep_slli (d a : Fin 8) (k : Fin 32) (s : State) :
    slotStep P σ (.slli d a k) s =
      { s.setX d (s.x a <<< UInt32.ofNat k.val) with pc := s.pc + 4 } := rfl

theorem slotStep_srli (d a : Fin 8) (k : Fin 32) (s : State) :
    slotStep P σ (.srli d a k) s =
      { s.setX d (s.x a >>> UInt32.ofNat k.val) with pc := s.pc + 4 } := rfl

theorem slotStep_srai (d a : Fin 8) (k : Fin 32) (s : State) :
    slotStep P σ (.srai d a k) s = { s.setX d (sra (s.x a) k.val) with pc := s.pc + 4 } := rfl

/-- Reads the registers of the state that `slotRun` gives for register code: it unfolds `slotRun`
and each step, and reads each register at the outermost write first, deciding the registers'
numbers. -/
macro "regs_simp" : tactic =>
  `(tactic| simp (disch := decide) only [slotRun_cons, slotRun_nil, List.cons_append,
    List.nil_append, slotStep_add, slotStep_sub, slotStep_and, slotStep_or, slotStep_xor,
    slotStep_sll, slotStep_srl, slotStep_sra, slotStep_slt, slotStep_sltu, slotStep_mul,
    slotStep_mulhu, slotStep_addi, slotStep_xori, slotStep_sltiu, slotStep_slli, slotStep_srli,
    slotStep_srai, ↓State.x_withPc, ↓State.x_setX_same, ↓State.x_setX_ne, State.x_zero])

/-! ## Words -/

theorem flag_toNat (b : Bool) : (flag b).toNat = if b then 1 else 0 := by
  cases b <;> rfl

theorem sext_one : sext 12 (1 : Fin 4096).val = 1 := by decide

theorem sext_ones : sext 12 (imm12 (-1)).val = 0xFFFFFFFF := by decide

theorem sext_31 : sext 12 (imm12 31).val = 31 := by decide

theorem and_ones (x : UInt32) : x &&& 0xFFFFFFFF = x := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, show (0xFFFFFFFF : UInt32).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (toNat_lt32 x)]

theorem xor_cancel_left (x y : UInt32) : x ^^^ (x ^^^ y) = y := by
  rw [← UInt32.xor_assoc, UInt32.xor_self, UInt32.zero_xor]

theorem xor_cancel_right (x y : UInt32) : x ^^^ (y ^^^ x) = y := by
  rw [UInt32.xor_comm y x, xor_cancel_left]

theorem toNat_lo64 (a : UInt64) : a.toUInt32.toNat = a.toNat % 4294967296 := by
  simp only [UInt64.toNat_toUInt32, Nat.reducePow]

/-! ## Addition, subtraction, and multiplication -/

theorem add_slot (a b : UInt64) :
    SlotRel (.i64 (a + b)) (a.toUInt32 + b.toUInt32)
      ((a >>> 32).toUInt32 + (b >>> 32).toUInt32 +
        flag (decide (a.toUInt32 + b.toUInt32 < b.toUInt32))) := by
  apply Udiv.eq_of_pair
  have ha := Udiv.pair_toUInt32 a
  have hb := Udiv.pair_toUInt32 b
  have := toNat_lt32 a.toUInt32
  have := toNat_lt32 (a >>> 32).toUInt32
  have := toNat_lt32 b.toUInt32
  have := toNat_lt32 (b >>> 32).toUInt32
  unfold Udiv.pair at ha hb ⊢
  simp only [UInt64.toNat_add, UInt32.toNat_add, flag_toNat, decide_eq_true_eq,
    UInt32.lt_iff_toNat_lt, Nat.reducePow]
  rw [← ha, ← hb]
  clear ha hb
  split <;> omega

theorem sub_slot (a b : UInt64) :
    SlotRel (.i64 (a - b)) (a.toUInt32 - b.toUInt32)
      ((a >>> 32).toUInt32 - (b >>> 32).toUInt32 - flag (decide (a.toUInt32 < b.toUInt32))) := by
  apply Udiv.eq_of_pair
  have ha := Udiv.pair_toUInt32 a
  have hb := Udiv.pair_toUInt32 b
  have := toNat_lt32 a.toUInt32
  have := toNat_lt32 (a >>> 32).toUInt32
  have := toNat_lt32 b.toUInt32
  have := toNat_lt32 (b >>> 32).toUInt32
  unfold Udiv.pair at ha hb ⊢
  simp only [UInt64.toNat_sub, UInt32.toNat_sub, flag_toNat, decide_eq_true_eq,
    UInt32.lt_iff_toNat_lt, Nat.reducePow]
  rw [← ha, ← hb]
  clear ha hb
  split <;> omega

theorem mod_mul_self_eq {S r W : Nat} (hr : r < W) : (S * W + r) % (W * W) = S % W * W + r := by
  have hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  have h1 : S * W + r = (S % W * W + r) + W * W * (S / W) := by
    have hs := Nat.mod_add_div S W
    calc S * W + r = (S % W + W * (S / W)) * W + r := by rw [hs]
      _ = S % W * W + W * W * (S / W) + r := by rw [Nat.add_mul, Nat.mul_right_comm W]
      _ = _ := by rw [Nat.add_right_comm]
  rw [h1, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  have := Nat.mod_lt S hW
  calc S % W * W + r < S % W * W + W := by omega
    _ = (S % W + 1) * W := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ W * W := Nat.mul_le_mul_right _ this

/-- `MULHU` and `MUL` of the low words and the low words of the two cross products give the low
64 bits of the product. -/
theorem mul_slot (a b : UInt64) :
    SlotRel (.i64 (a * b)) (a.toUInt32 * b.toUInt32)
      ((a >>> 32).toUInt32 * b.toUInt32 + a.toUInt32 * (b >>> 32).toUInt32 +
        UInt32.ofNat (a.toUInt32.toNat * b.toUInt32.toNat / 4294967296)) := by
  apply Udiv.eq_of_pair
  have ha := Udiv.pair_toUInt32 a
  have hb := Udiv.pair_toUInt32 b
  unfold Udiv.pair at ha hb ⊢
  rw [UInt64.toNat_mul, ← ha, ← hb]
  simp only [UInt32.toNat_add, UInt32.toNat_mul, UInt32.toNat_ofNat']
  generalize a.toUInt32.toNat = A0 at *
  generalize (a >>> 32).toUInt32.toNat = A1 at *
  generalize b.toUInt32.toNat = B0 at *
  generalize (b >>> 32).toUInt32.toNat = B1 at *
  have expand : ∀ W : Nat, (A1 * W + A0) * (B1 * W + B0) =
      A1 * B1 * (W * W) + A1 * B0 * W + A0 * B1 * W + A0 * B0 := by
    intro W
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_mul_mul_comm, Nat.mul_right_comm A1 W B0,
      ← Nat.mul_assoc A0 B1 W]
    omega
  rw [expand 4294967296, show (2 : Nat) ^ 64 = 4294967296 * 4294967296 from rfl,
    show (2 : Nat) ^ 32 = 4294967296 from rfl]
  generalize A1 * B1 = P11
  generalize A1 * B0 = P10
  generalize A0 * B1 = P01
  generalize A0 * B0 = P00
  have hhi : ((P10 % 4294967296 + P01 % 4294967296) % 4294967296 +
      P00 / 4294967296 % 4294967296) % 4294967296 =
      (P10 + P01 + P00 / 4294967296) % 4294967296 := by omega
  have hX : ∀ W : Nat, P11 * (W * W) + P10 * W + P01 * W + P00 =
      ((P10 + P01 + P00 / W) * W + P00 % W) + W * W * P11 := by
    intro W
    rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc (P10 * W + P01 * W), Nat.div_add_mod',
      Nat.mul_comm P11 (W * W)]
    omega
  rw [hhi, hX 4294967296, Nat.add_mul_mod_self_left, mod_mul_self_eq (Nat.mod_lt _ (by decide))]

theorem and_slot (a b : UInt64) :
    SlotRel (.i64 (a &&& b)) (a.toUInt32 &&& b.toUInt32)
      ((a >>> 32).toUInt32 &&& (b >>> 32).toUInt32) :=
  ⟨(UInt64.toUInt32_and a b).symm, by rw [UInt64.shiftRight_and, UInt64.toUInt32_and]⟩

theorem or_slot (a b : UInt64) :
    SlotRel (.i64 (a ||| b)) (a.toUInt32 ||| b.toUInt32)
      ((a >>> 32).toUInt32 ||| (b >>> 32).toUInt32) :=
  ⟨(UInt64.toUInt32_or a b).symm, by rw [UInt64.shiftRight_or, UInt64.toUInt32_or]⟩

theorem xor_slot (a b : UInt64) :
    SlotRel (.i64 (a ^^^ b)) (a.toUInt32 ^^^ b.toUInt32)
      ((a >>> 32).toUInt32 ^^^ (b >>> 32).toUInt32) :=
  ⟨(UInt64.toUInt32_xor a b).symm, by rw [UInt64.shiftRight_xor, UInt64.toUInt32_xor]⟩

/-! ## Equality -/

theorem words_eq_zero (a b : UInt64) :
    (a.toUInt32 ^^^ b.toUInt32 ||| (a >>> 32).toUInt32 ^^^ (b >>> 32).toUInt32) = 0 ↔ a = b := by
  rw [UInt32.or_eq_zero_iff, UInt32.xor_eq_zero_iff, UInt32.xor_eq_zero_iff]
  constructor
  · rintro ⟨h0, h1⟩
    apply UInt64.toNat_inj.mp
    rw [← Udiv.pair_toUInt32 a, ← Udiv.pair_toUInt32 b, h0, h1]
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem lt_one_iff (x : UInt32) : x < 1 ↔ x = 0 := by
  rw [UInt32.lt_iff_toNat_lt, ← UInt32.toNat_inj, show (1 : UInt32).toNat = 1 from rfl,
    show (0 : UInt32).toNat = 0 from rfl]
  omega

theorem zero_lt_iff (x : UInt32) : 0 < x ↔ x ≠ 0 := by
  rw [UInt32.lt_iff_toNat_lt, Ne, ← UInt32.toNat_inj, show (0 : UInt32).toNat = 0 from rfl]
  omega

/-- `flag` of a decided proposition is the `if` of an equivalent one. -/
theorem flag_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    flag (decide p) = if q then 1 else 0 := by
  by_cases hq : q
  · rw [decide_eq_true (h.mpr hq), ite_eq_left hq]; rfl
  · rw [decide_eq_false (fun hp => hq (h.mp hp)), ite_eq_right hq]; rfl

theorem eq_slot (a b : UInt64) :
    SlotRel (.i32 (if a = b then 1 else 0))
      (flag (decide ((a.toUInt32 ^^^ b.toUInt32 ||| (a >>> 32).toUInt32 ^^^ (b >>> 32).toUInt32) <
        1))) 0 :=
  ⟨flag_iff ((lt_one_iff _).trans (words_eq_zero a b)), rfl⟩

theorem ne_slot (a b : UInt64) :
    SlotRel (.i32 (if a ≠ b then 1 else 0))
      (flag (decide ((0 : UInt32) < (a.toUInt32 ^^^ b.toUInt32 ||| (a >>> 32).toUInt32 ^^^
        (b >>> 32).toUInt32)))) 0 :=
  ⟨flag_iff ((zero_lt_iff _).trans (not_congr (words_eq_zero a b))), rfl⟩

theorem eqz_slot (a : UInt64) :
    SlotRel (.i32 (if a = 0 then 1 else 0))
      (flag (decide ((a.toUInt32 ||| (a >>> 32).toUInt32) < 1))) 0 := by
  have h := words_eq_zero a 0
  rw [show (0 : UInt64).toUInt32 = 0 from rfl, show ((0 : UInt64) >>> 32).toUInt32 = 0 from rfl,
    UInt32.xor_zero, UInt32.xor_zero] at h
  exact ⟨flag_iff ((lt_one_iff _).trans h), rfl⟩

/-! ## Order -/

theorem flag_or (p q : Bool) : flag p ||| flag q = flag (p || q) := by
  cases p <;> cases q <;> rfl

/-- The difference of two words lies below the 0 or 1 of `flag c` exactly when the words are
equal and `c` holds. -/
theorem sub_lt_flag (x y : UInt32) (c : Bool) : x - y < flag c ↔ x = y ∧ c = true := by
  have hx := toNat_lt32 x
  have hy := toNat_lt32 y
  cases c
  · rw [show flag false = 0 from rfl, UInt32.lt_iff_toNat_lt, show (0 : UInt32).toNat = 0 from rfl]
    simp only [Nat.not_lt_zero, Bool.false_eq_true, and_false, iff_self]
  · rw [show flag true = 1 from rfl, UInt32.lt_iff_toNat_lt, UInt32.toNat_sub,
      show (1 : UInt32).toNat = 1 from rfl, ← UInt32.toNat_inj]
    simp only [and_true, Nat.reducePow]
    omega

/-- The order of two `UInt64`s from their words: the high words', or equal high words and the low
words'. -/
theorem lt_words (a b : UInt64) :
    a < b ↔ (a >>> 32).toUInt32 < (b >>> 32).toUInt32 ∨
      ((a >>> 32).toUInt32 = (b >>> 32).toUInt32 ∧ a.toUInt32 < b.toUInt32) := by
  have ha := Udiv.pair_toUInt32 a
  have hb := Udiv.pair_toUInt32 b
  have := toNat_lt32 a.toUInt32
  have := toNat_lt32 b.toUInt32
  unfold Udiv.pair at ha hb
  rw [UInt64.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt, UInt32.lt_iff_toNat_lt, ← UInt32.toNat_inj]
  omega

/-- The signed order of two `UInt64`s from their words: the signed high words', or equal high words
and the unsigned low words'. -/
theorem slt_words (a b : UInt64) :
    a.toInt64 < b.toInt64 ↔ sint (a >>> 32).toUInt32 < sint (b >>> 32).toUInt32 ∨
      ((a >>> 32).toUInt32 = (b >>> 32).toUInt32 ∧ a.toUInt32 < b.toUInt32) := by
  have ha := Udiv.pair_toUInt32 a
  have hb := Udiv.pair_toUInt32 b
  have := toNat_lt32 a.toUInt32
  have := toNat_lt32 b.toUInt32
  have := toNat_lt32 (a >>> 32).toUInt32
  have := toNat_lt32 (b >>> 32).toUInt32
  unfold Udiv.pair at ha hb
  have e : a.toInt64 < b.toInt64 ↔ a + Signed64.M < b + Signed64.M :=
    Signed64.lt_iff a.toInt64 b.toInt64
  have hM : Signed64.M.toNat = 9223372036854775808 := rfl
  rw [e, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_add, hM, UInt32.lt_iff_toNat_lt,
    ← UInt32.toNat_inj]
  unfold sint
  simp only [Nat.reducePow]
  split <;> split <;> omega

/-- The `OR` of the high words' comparison and of the equality test below the low words'
comparison is the `if` of the order of the pairs. -/
theorem flag_or_iff {p q r : Prop} [Decidable p] [Decidable q] [Decidable r] (h : p ∨ q ↔ r) :
    flag (decide p) ||| flag (decide q) = if r then 1 else 0 := by
  rw [flag_or, ← Bool.decide_or]
  exact flag_iff h

theorem ite_xor_one {r : Prop} [Decidable r] :
    ((if r then 1 else 0 : UInt32) ^^^ 1) = if ¬ r then 1 else 0 := by
  by_cases h : r
  · rw [ite_eq_left h, ite_eq_right (Classical.not_not.mpr h)]; rfl
  · rw [ite_eq_right h, ite_eq_left h]; rfl

theorem lt_slot (a b : UInt64) :
    SlotRel (.i32 (if a < b then 1 else 0))
      (flag (decide ((a >>> 32).toUInt32 < (b >>> 32).toUInt32)) |||
        flag (decide ((a >>> 32).toUInt32 - (b >>> 32).toUInt32 <
          flag (decide (a.toUInt32 < b.toUInt32))))) 0 := by
  refine ⟨flag_or_iff ?_, rfl⟩
  rw [sub_lt_flag, decide_eq_true_iff]
  exact (lt_words a b).symm

theorem slt_slot (a b : UInt64) :
    SlotRel (.i32 (if a.toInt64 < b.toInt64 then 1 else 0))
      (flag (decide (sint (a >>> 32).toUInt32 < sint (b >>> 32).toUInt32)) |||
        flag (decide ((a >>> 32).toUInt32 - (b >>> 32).toUInt32 <
          flag (decide (a.toUInt32 < b.toUInt32))))) 0 := by
  refine ⟨flag_or_iff ?_, rfl⟩
  rw [sub_lt_flag, decide_eq_true_iff]
  exact (slt_words a b).symm

theorem ge_slot (a b : UInt64) :
    SlotRel (.i32 (if a ≥ b then 1 else 0))
      ((flag (decide ((a >>> 32).toUInt32 < (b >>> 32).toUInt32)) |||
        flag (decide ((a >>> 32).toUInt32 - (b >>> 32).toUInt32 <
          flag (decide (a.toUInt32 < b.toUInt32))))) ^^^ 1) 0 := by
  refine ⟨?_, rfl⟩
  rw [(lt_slot a b).1, ite_xor_one]
  by_cases h : a < b
  · rw [ite_eq_right (Classical.not_not.mpr h), ite_eq_right (UInt64.not_le.mpr h)]
  · rw [ite_eq_left h, ite_eq_left (UInt64.not_lt.mp h)]

theorem le_slot (a b : UInt64) :
    SlotRel (.i32 (if a ≤ b then 1 else 0))
      ((flag (decide ((b >>> 32).toUInt32 < (a >>> 32).toUInt32)) |||
        flag (decide ((b >>> 32).toUInt32 - (a >>> 32).toUInt32 <
          flag (decide (b.toUInt32 < a.toUInt32))))) ^^^ 1) 0 := by
  refine ⟨?_, rfl⟩
  rw [(lt_slot b a).1, ite_xor_one]
  by_cases h : b < a
  · rw [ite_eq_right (Classical.not_not.mpr h), ite_eq_right (UInt64.not_le.mpr h)]
  · rw [ite_eq_left h, ite_eq_left (UInt64.not_lt.mp h)]

theorem sle_slot (a b : UInt64) :
    SlotRel (.i32 (if a.toInt64 ≤ b.toInt64 then 1 else 0))
      ((flag (decide (sint (b >>> 32).toUInt32 < sint (a >>> 32).toUInt32)) |||
        flag (decide ((b >>> 32).toUInt32 - (a >>> 32).toUInt32 <
          flag (decide (b.toUInt32 < a.toUInt32))))) ^^^ 1) 0 := by
  refine ⟨?_, rfl⟩
  rw [(slt_slot b a).1, ite_xor_one]
  by_cases h : b.toInt64 < a.toInt64
  · rw [ite_eq_right (Classical.not_not.mpr h), ite_eq_right (Int64.not_le.mpr h)]
  · rw [ite_eq_left h, ite_eq_left (Int64.not_lt.mp h)]

/-! ## Shifts -/

/-- The mask that `maskOps` computes from the amount `k`: all ones when bit 5 of `k` is set, and 0
otherwise. -/
def maskOf (k : UInt32) : UInt32 := sra (k <<< UInt32.ofNat (26 : Fin 32).val) (31 : Fin 32).val

/-- The low word that `shlOps` leaves, from the words `lo` and `hi` and the amount `k`. -/
def shlLo (lo _hi k : UInt32) : UInt32 :=
  (lo &&& (maskOf k ^^^ sext 12 (imm12 (-1)).val)) <<< (k % 32)

/-- The high word that `shlOps` leaves. -/
def shlHi (lo hi k : UInt32) : UInt32 :=
  ((hi ^^^ ((hi ^^^ lo) &&& maskOf k)) <<< (k % 32)) |||
    (((lo &&& (maskOf k ^^^ sext 12 (imm12 (-1)).val)) >>> UInt32.ofNat (1 : Fin 32).val) >>>
      ((k ^^^ sext 12 (imm12 31).val) % 32))

/-- The low word that `shrOps` leaves. -/
def shrLo (lo hi k : UInt32) : UInt32 :=
  ((lo ^^^ ((lo ^^^ hi) &&& maskOf k)) >>> (k % 32)) |||
    (((hi &&& (maskOf k ^^^ sext 12 (imm12 (-1)).val)) <<< UInt32.ofNat (1 : Fin 32).val) <<<
      ((k ^^^ sext 12 (imm12 31).val) % 32))

/-- The high word that `shrOps` leaves. -/
def shrHi (_lo hi k : UInt32) : UInt32 :=
  (hi &&& (maskOf k ^^^ sext 12 (imm12 (-1)).val)) >>> (k % 32)

/-- The low word that `sarOps` leaves. -/
def sarLo (lo hi k : UInt32) : UInt32 :=
  ((lo ^^^ ((lo ^^^ hi) &&& maskOf k)) >>> (k % 32)) |||
    (((hi ^^^ ((sra hi (31 : Fin 32).val ^^^ hi) &&& maskOf k)) <<<
        UInt32.ofNat (1 : Fin 32).val) <<< ((k ^^^ sext 12 (imm12 31).val) % 32))

/-- The high word that `sarOps` leaves. -/
def sarHi (_lo hi k : UInt32) : UInt32 :=
  sra (hi ^^^ ((sra hi (31 : Fin 32).val ^^^ hi) &&& maskOf k)) (k % 32).toNat

theorem toNat_sra (x : UInt32) (n : Nat) :
    (sra x n).toNat = if x.toNat < 2147483648 then x.toNat / 2 ^ n
      else 4294967295 - (4294967295 - x.toNat) / 2 ^ n := by
  have hx : x.toBitVec.toNat = x.toNat := rfl
  have e : (sra x n).toNat = (x.toBitVec.sshiftRight n).toNat := rfl
  rw [e]
  split
  · rename_i h
    rw [BitVec.sshiftRight_eq_of_msb_false (BitVec.msb_eq_false_iff_two_mul_lt.mpr
        (by rw [hx]; simp only [Nat.reducePow]; omega)),
      BitVec.toNat_ushiftRight, hx, Nat.shiftRight_eq_div_pow]
  · rename_i h
    rw [BitVec.sshiftRight_eq_of_msb_true (BitVec.msb_eq_true_iff_two_mul_ge.mpr
        (by rw [hx]; simp only [Nat.reducePow]; omega))]
    simp only [BitVec.toNat_not, BitVec.toNat_ushiftRight, hx, Nat.shiftRight_eq_div_pow,
      Nat.reducePow, Nat.reduceSub]

theorem sra_31 (x : UInt32) : sra x 31 = if x.toNat < 2147483648 then 0 else 0xFFFFFFFF := by
  have hx := toNat_lt32 x
  apply UInt32.toNat_inj.mp
  rw [toNat_sra]
  by_cases h : x.toNat < 2147483648
  · rw [ite_eq_left h, ite_eq_left h, Nat.div_eq_of_lt (by simp only [Nat.reducePow]; omega)]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, Nat.div_eq_of_lt (by simp only [Nat.reducePow]; omega)]
    rfl

theorem maskOf_eq (k : UInt32) : maskOf k = if k.toNat / 32 % 2 = 1 then 0xFFFFFFFF else 0 := by
  have hk := toNat_lt32 k
  have h26 : (UInt32.ofNat (26 : Fin 32).val).toNat % 32 = 26 := rfl
  have e : (k <<< UInt32.ofNat (26 : Fin 32).val).toNat = k.toNat * 67108864 % 4294967296 := by
    simp only [UInt32.toNat_shiftLeft, h26, Nat.shiftLeft_eq, Nat.reducePow]
  unfold maskOf
  rw [show ((31 : Fin 32).val) = 31 from rfl, sra_31, e]
  by_cases h : k.toNat / 32 % 2 = 1
  · have h' : ¬ k.toNat * 67108864 % 4294967296 < 2147483648 := by omega
    rw [ite_eq_left h, ite_eq_right h']
  · have h' : k.toNat * 67108864 % 4294967296 < 2147483648 := by omega
    rw [ite_eq_right h, ite_eq_left h']

theorem toNat_amount (k : UInt32) : (k % 32).toNat % 32 = k.toNat % 32 := by
  rw [UInt32.toNat_mod, show (32 : UInt32).toNat = 32 from rfl, Nat.mod_mod]

theorem xor31 : ∀ r < 32, r ^^^ 31 = 31 - r := by decide

/-- The amount of the cross term's second shift is `31 - n` for the amount's low 5 bits `n`. -/
theorem toNat_cross (k : UInt32) :
    (k ^^^ sext 12 (imm12 31).val).toNat % 32 = 31 - k.toNat % 32 := by
  rw [sext_31, UInt32.toNat_xor, show (31 : UInt32).toNat = 31 from rfl]
  have h := @Nat.xor_mod_two_pow k.toNat 31 5
  simp only [Nat.reducePow, Nat.reduceMod] at h
  rw [h]
  exact xor31 _ (Nat.mod_lt _ (by decide))

theorem toNat_one_amount : (UInt32.ofNat (1 : Fin 32).val).toNat % 32 = 1 := rfl

theorem two_mul_pow {n : Nat} (hn : n < 32) : 2 * 2 ^ (31 - n) = 2 ^ (32 - n) := by
  rw [← Nat.pow_succ']
  congr 1
  omega

theorem or_of_lt {a b : Nat} (k : Nat) (hb : b < 2 ^ k) : a * 2 ^ k ||| b = a * 2 ^ k + b := by
  rw [Nat.mul_comm]
  exact (Nat.two_pow_add_eq_or_of_lt hb a).symm

/-- A word times `2^n`, for `n + j = 32`, split at bit 32: the bits from bit `j` up move above bit
32. -/
theorem mul_pow_split (x n j : Nat) (hnj : n + j = 32) :
    x * 2 ^ n = x / 2 ^ j * 4294967296 + x % 2 ^ j * 2 ^ n := by
  have h := Nat.div_add_mod x (2 ^ j)
  have hp : 2 ^ j * 2 ^ n = 4294967296 := by
    rw [← Nat.pow_add, show j + n = 32 by omega]
  calc x * 2 ^ n = (2 ^ j * (x / 2 ^ j) + x % 2 ^ j) * 2 ^ n := by rw [h]
    _ = x / 2 ^ j * (2 ^ j * 2 ^ n) + x % 2 ^ j * 2 ^ n := by
      rw [Nat.add_mul, Nat.mul_comm (2 ^ j), Nat.mul_assoc]
    _ = _ := by rw [hp]

theorem shl_pair_low {H L n : Nat} (hL : L < 4294967296) (hn : n < 32) :
    (H * 2 ^ n % 4294967296 ||| L / 2 ^ (32 - n)) * 4294967296 + L * 2 ^ n % 4294967296 =
      (H * 4294967296 + L) * 2 ^ n % 18446744073709551616 := by
  have hQ : 0 < 2 ^ (32 - n) := Nat.two_pow_pos _
  have hPQ : 2 ^ (32 - n) * 2 ^ n = 4294967296 := by
    rw [← Nat.pow_add, show 32 - n + n = 32 by omega]
  have sH := mul_pow_split H n (32 - n) (by omega)
  have sL := mul_pow_split L n (32 - n) (by omega)
  have hc : L / 2 ^ (32 - n) < 2 ^ n :=
    (Nat.div_lt_iff_lt_mul hQ).mpr (by rw [Nat.mul_comm, hPQ]; exact hL)
  have hb : (H % 2 ^ (32 - n) + 1) * 2 ^ n ≤ 4294967296 := by
    rw [← hPQ]; exact Nat.mul_le_mul_right _ (Nat.mod_lt _ hQ)
  have he : (L % 2 ^ (32 - n) + 1) * 2 ^ n ≤ 4294967296 := by
    rw [← hPQ]; exact Nat.mul_le_mul_right _ (Nat.mod_lt _ hQ)
  have hm : (H * 4294967296 + L) * 2 ^ n = H * 2 ^ n * 4294967296 + L * 2 ^ n := by
    rw [Nat.add_mul, Nat.mul_right_comm]
  have hP : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [Nat.add_mul, Nat.one_mul] at hb he
  have hX : H * 2 ^ n % 4294967296 = H % 2 ^ (32 - n) * 2 ^ n := by
    rw [sH, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hY : L * 2 ^ n % 4294967296 = L % 2 ^ (32 - n) * 2 ^ n := by
    rw [sL, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [hX, hY, or_of_lt n hc, hm, sH, sL]
  generalize H / 2 ^ (32 - n) = a at *
  generalize H % 2 ^ (32 - n) * 2 ^ n = X at *
  generalize L / 2 ^ (32 - n) = c at *
  generalize L % 2 ^ (32 - n) * 2 ^ n = Y at *
  generalize 2 ^ n = P at *
  clear sH sL hm hPQ hQ hX hY
  omega

theorem shr_pair_low {H L n : Nat} (hL : L < 4294967296) (hn : n < 32) :
    H / 2 ^ n * 4294967296 + (L / 2 ^ n ||| H * 2 ^ (32 - n) % 4294967296) =
      (H * 4294967296 + L) / 2 ^ n := by
  have hK : 0 < 2 ^ n := Nat.two_pow_pos n
  have hKQ : 2 ^ n * 2 ^ (32 - n) = 4294967296 := by
    rw [← Nat.pow_add, show n + (32 - n) = 32 by omega]
  have sH := mul_pow_split H (32 - n) n (by omega)
  have hb : L / 2 ^ n < 2 ^ (32 - n) :=
    (Nat.div_lt_iff_lt_mul hK).mpr (by rw [Nat.mul_comm, hKQ]; exact hL)
  have hr : (H % 2 ^ n + 1) * 2 ^ (32 - n) ≤ 4294967296 := by
    rw [← hKQ]
    exact Nat.mul_le_mul_right _ (Nat.mod_lt _ hK)
  rw [Nat.add_mul, Nat.one_mul] at hr
  have hX : H * 2 ^ (32 - n) % 4294967296 = H % 2 ^ n * 2 ^ (32 - n) := by
    rw [sH, Nat.add_comm, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)) hr)
  have hdiv : (H * 4294967296 + L) / 2 ^ n = L / 2 ^ n + H * 2 ^ (32 - n) := by
    rw [show H * 4294967296 + L = L + H * 2 ^ (32 - n) * 2 ^ n by
      rw [← hKQ, Nat.mul_comm (2 ^ n), ← Nat.mul_assoc, Nat.add_comm],
      Nat.add_mul_div_right _ _ hK]
  rw [hX, or_add_shift hb, hdiv, sH]
  generalize H / 2 ^ n = A at *
  generalize H % 2 ^ n * 2 ^ (32 - n) = X at *
  generalize L / 2 ^ n = B at *
  omega

/-- The cross term of a right shift: a word shifted left by 1 and by `31 - n`, modulo 2^32. -/
theorem cross_mod (Z n : Nat) (hn : n < 32) :
    Z * 2 % 4294967296 * 2 ^ (31 - n) % 4294967296 = Z * 2 ^ (32 - n) % 4294967296 := by
  rw [Nat.mod_mul_mod, Nat.mul_assoc, two_mul_pow hn]

/-- The pair `L`, `H` shifted left by the amount's low 5 bits, as `shlOps` computes it after the
selection of the words. -/
theorem shl_core (L H k : UInt32) :
    Udiv.pair (L <<< (k % 32))
      ((H <<< (k % 32)) ||| ((L >>> UInt32.ofNat (1 : Fin 32).val) >>>
        ((k ^^^ sext 12 (imm12 31).val) % 32))) =
      Udiv.pair L H * 2 ^ (k.toNat % 32) % 18446744073709551616 := by
  have hL := toNat_lt32 L
  have hn : k.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  unfold Udiv.pair
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight, toNat_amount,
    toNat_cross, toNat_one_amount, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.pow_one,
    Nat.div_div_eq_div_mul, Nat.reducePow]
  generalize k.toNat % 32 = n at *
  rw [two_mul_pow hn]
  exact shl_pair_low hL hn

/-- The pair `L`, `H` shifted right by the amount's low 5 bits, as `shrOps` computes it after the
selection of the words. -/
theorem shr_core (L H k : UInt32) :
    Udiv.pair ((L >>> (k % 32)) ||| ((H <<< UInt32.ofNat (1 : Fin 32).val) <<<
        ((k ^^^ sext 12 (imm12 31).val) % 32))) (H >>> (k % 32)) =
      Udiv.pair L H / 2 ^ (k.toNat % 32) := by
  have hL := toNat_lt32 L
  have hn : k.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  unfold Udiv.pair
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight, toNat_amount,
    toNat_cross, toNat_one_amount, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.pow_one,
    Nat.reducePow]
  generalize k.toNat % 32 = n at *
  rw [cross_mod _ _ hn]
  exact shr_pair_low hL hn

/-- The complement of `N Q - 1 - X` by `N`: its quotient and remainder. -/
theorem div_mod_compl {X N Q : Nat} (hN : 0 < N) (hX : X < N * Q) :
    (N * Q - 1 - X) / N = Q - 1 - X / N ∧ (N * Q - 1 - X) % N = N - 1 - X % N := by
  have h1 := Nat.div_add_mod X N
  have h2 := Nat.mod_lt X hN
  have h3 : X / N < Q := (Nat.div_lt_iff_lt_mul hN).mpr (by rw [Nat.mul_comm]; exact hX)
  have hq : N * Q = N * (Q - 1 - X / N) + N * (X / N) + N := by
    rw [← Nat.mul_add, ← Nat.mul_succ]
    congr 1
    omega
  have e : N * Q - 1 - X = (N - 1 - X % N) + N * (Q - 1 - X / N) := by omega
  rw [e]
  constructor
  · rw [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt (by omega)]
    omega
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- A word times `2^(32 - n)` modulo 2^32 keeps the word's low `n` bits. -/
theorem mul_pow_mod (Z n : Nat) (hn : n < 32) :
    Z * 2 ^ (32 - n) % 4294967296 = Z % 2 ^ n * 2 ^ (32 - n) := by
  have hK : 0 < 2 ^ n := Nat.two_pow_pos n
  have hKQ : 2 ^ n * 2 ^ (32 - n) = 4294967296 := by
    rw [← Nat.pow_add, show n + (32 - n) = 32 by omega]
  have hr : (Z % 2 ^ n + 1) * 2 ^ (32 - n) ≤ 4294967296 := by
    rw [← hKQ]
    exact Nat.mul_le_mul_right _ (Nat.mod_lt _ hK)
  rw [Nat.add_mul, Nat.one_mul] at hr
  rw [mul_pow_split Z (32 - n) n (by omega), Nat.add_comm, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos _)) hr)

/-- The right-shift words of the complements are the complements of the right-shift words. -/
theorem not_cross (X Y k : UInt32) :
    (X >>> (k % 32)) ||| ((Y <<< UInt32.ofNat (1 : Fin 32).val) <<<
        ((k ^^^ sext 12 (imm12 31).val) % 32)) =
      ~~~(((~~~X) >>> (k % 32)) ||| (((~~~Y) <<< UInt32.ofNat (1 : Fin 32).val) <<<
        ((k ^^^ sext 12 (imm12 31).val) % 32))) := by
  have hX := toNat_lt32 X
  have hY := toNat_lt32 Y
  have hn : k.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_not, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight,
    toNat_amount, toNat_cross, toNat_one_amount, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    Nat.pow_one, UInt32.size, Nat.reducePow, Nat.reduceSub]
  generalize k.toNat % 32 = n at *
  generalize X.toNat = x at *
  generalize Y.toNat = y at *
  have hK : 0 < 2 ^ n := Nat.two_pow_pos n
  have hKQ : 2 ^ n * 2 ^ (32 - n) = 4294967296 := by
    rw [← Nat.pow_add, show n + (32 - n) = 32 by omega]
  rw [cross_mod _ _ hn, cross_mod _ _ hn, mul_pow_mod _ _ hn, mul_pow_mod _ _ hn]
  have bx : x / 2 ^ n < 2 ^ (32 - n) :=
    (Nat.div_lt_iff_lt_mul hK).mpr (by rw [Nat.mul_comm, hKQ]; exact hX)
  have bx' : (4294967295 - x) / 2 ^ n < 2 ^ (32 - n) :=
    (Nat.div_lt_iff_lt_mul hK).mpr (by rw [Nat.mul_comm, hKQ]; omega)
  rw [or_add_shift bx, or_add_shift bx']
  obtain ⟨cx, -⟩ := div_mod_compl (X := x) hK (by rw [hKQ]; exact hX)
  obtain ⟨-, cy⟩ := div_mod_compl (X := y) hK (by rw [hKQ]; exact hY)
  rw [hKQ] at cx cy
  simp only [Nat.reduceSub] at cx cy
  rw [cx, cy]
  have hy0 := Nat.mod_lt y hK
  have hsum : (2 ^ n - 1 - y % 2 ^ n) * 2 ^ (32 - n) + y % 2 ^ n * 2 ^ (32 - n) + 2 ^ (32 - n) =
      4294967296 := by
    rw [← Nat.add_mul, ← Nat.succ_mul, ← hKQ]
    congr 1
    omega
  have hx1 : x / 2 ^ n < 2 ^ (32 - n) := bx
  generalize (2 ^ n - 1 - y % 2 ^ n) * 2 ^ (32 - n) = A at *
  generalize y % 2 ^ n * 2 ^ (32 - n) = B at *
  generalize x / 2 ^ n = C at *
  generalize 2 ^ (32 - n) = Q at *
  omega

theorem sra_pos (x k : UInt32) (h : x.toNat < 2147483648) :
    sra x (k % 32).toNat = x >>> (k % 32) := by
  apply UInt32.toNat_inj.mp
  have hk : (k % 32).toNat < 32 := by
    rw [UInt32.toNat_mod]; exact Nat.mod_lt _ (by decide)
  rw [toNat_sra, ite_eq_left h, UInt32.toNat_shiftRight, Nat.mod_eq_of_lt hk,
    Nat.shiftRight_eq_div_pow]

theorem sra_neg (x k : UInt32) (h : 2147483648 ≤ x.toNat) :
    sra x (k % 32).toNat = ~~~((~~~x) >>> (k % 32)) := by
  apply UInt32.toNat_inj.mp
  have hk : (k % 32).toNat < 32 := by
    rw [UInt32.toNat_mod]; exact Nat.mod_lt _ (by decide)
  rw [toNat_sra, ite_eq_right (show ¬ x.toNat < 2147483648 by omega)]
  simp only [UInt32.toNat_not, UInt32.toNat_shiftRight, Nat.mod_eq_of_lt hk,
    Nat.shiftRight_eq_div_pow, UInt32.size, Nat.reduceSub]

theorem pair_not (x y : UInt32) :
    Udiv.pair (~~~x) (~~~y) = 18446744073709551615 - Udiv.pair x y := by
  have := toNat_lt32 x
  have := toNat_lt32 y
  unfold Udiv.pair
  simp only [UInt32.toNat_not, UInt32.size]
  omega

theorem toNat_shl64 (a b : UInt64) :
    (a <<< (b % 64)).toNat = a.toNat * 2 ^ (b.toNat % 64) % 18446744073709551616 := by
  simp only [UInt64.toNat_shiftLeft, UInt64.toNat_mod, UInt64.reduceToNat, Nat.shiftLeft_eq,
    Nat.mod_mod, Nat.reducePow]

theorem toNat_shr64 (a b : UInt64) : (a >>> (b % 64)).toNat = a.toNat / 2 ^ (b.toNat % 64) := by
  simp only [UInt64.toNat_shiftRight, UInt64.toNat_mod, UInt64.reduceToNat,
    Nat.shiftRight_eq_div_pow, Nat.mod_mod]

theorem toNat_sar_pos (a b : UInt64) (h : a.toNat < 9223372036854775808) :
    (Signed64.sar a b).toNat = a.toNat / 2 ^ (b.toNat % 64) := by
  have e := Signed64.toBitVec_sar a b
  have ha : a.toBitVec.toNat = a.toNat := rfl
  rw [BitVec.sshiftRight_eq_of_msb_false (BitVec.msb_eq_false_iff_two_mul_lt.mpr
    (by rw [ha]; simp only [Nat.reducePow]; omega))] at e
  show (Signed64.sar a b).toBitVec.toNat = _
  rw [e, BitVec.toNat_ushiftRight, ha, Nat.shiftRight_eq_div_pow]

theorem toNat_sar_neg (a b : UInt64) (h : 9223372036854775808 ≤ a.toNat) :
    (Signed64.sar a b).toNat =
      18446744073709551615 - (18446744073709551615 - a.toNat) / 2 ^ (b.toNat % 64) := by
  have e := Signed64.toBitVec_sar a b
  have ha : a.toBitVec.toNat = a.toNat := rfl
  rw [BitVec.sshiftRight_eq_of_msb_true (BitVec.msb_eq_true_iff_two_mul_ge.mpr
    (by rw [ha]; simp only [Nat.reducePow]; omega))] at e
  show (Signed64.sar a b).toBitVec.toNat = _
  rw [e]
  simp only [BitVec.toNat_not, BitVec.toNat_ushiftRight, ha, Nat.shiftRight_eq_div_pow,
    Nat.reducePow, Nat.reduceSub]

theorem ones_xor_ones : (0xFFFFFFFF : UInt32) ^^^ sext 12 (imm12 (-1)).val = 0 := by decide

theorem zero_xor_ones : (0 : UInt32) ^^^ sext 12 (imm12 (-1)).val = 0xFFFFFFFF := by decide

/-- The amount's bits: its low word's low 5 bits and bit 5, and its low 6 bits. -/
theorem amount_bits (b : UInt64) :
    b.toUInt32.toNat % 32 = b.toNat % 32 ∧ b.toUInt32.toNat / 32 % 2 = b.toNat / 32 % 2 ∧
      b.toNat % 64 = 32 * (b.toNat / 32 % 2) + b.toNat % 32 := by
  rw [toNat_lo64]
  omega

theorem shl_slot (a b : UInt64) :
    SlotRel (.i64 (a <<< (b % 64))) (shlLo a.toUInt32 (a >>> 32).toUInt32 b.toUInt32)
      (shlHi a.toUInt32 (a >>> 32).toUInt32 b.toUInt32) := by
  apply Udiv.eq_of_pair
  have ha := Udiv.pair_toUInt32 a
  have hlo := toNat_lt32 a.toUInt32
  have hhi := toNat_lt32 (a >>> 32).toUInt32
  obtain ⟨b0, b5, b64⟩ := amount_bits b
  rw [toNat_shl64]
  unfold shlLo shlHi
  rw [maskOf_eq]
  by_cases h5 : b.toUInt32.toNat / 32 % 2 = 1
  · rw [ite_eq_left h5, ones_xor_ones, UInt32.and_zero, and_ones, xor_cancel_left, shl_core, b0]
    have hk : b.toNat % 64 = 32 + b.toNat % 32 := by omega
    have hw : Udiv.pair 0 a.toUInt32 = a.toNat * 2 ^ 32 % 18446744073709551616 := by
      rw [← ha]
      unfold Udiv.pair
      simp only [show (0 : UInt32).toNat = 0 from rfl, Nat.add_zero, Nat.reducePow]
      omega
    rw [hk, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mod_mul_mod (a.toNat * 2 ^ 32), hw]
  · rw [ite_eq_right h5, zero_xor_ones, and_ones, UInt32.and_zero, UInt32.xor_zero, shl_core, ha,
      b0]
    have hk : b.toNat % 64 = b.toNat % 32 := by omega
    rw [hk]

theorem shr_slot (a b : UInt64) :
    SlotRel (.i64 (a >>> (b % 64))) (shrLo a.toUInt32 (a >>> 32).toUInt32 b.toUInt32)
      (shrHi a.toUInt32 (a >>> 32).toUInt32 b.toUInt32) := by
  apply Udiv.eq_of_pair
  have ha := Udiv.pair_toUInt32 a
  have hlo := toNat_lt32 a.toUInt32
  have hhi := toNat_lt32 (a >>> 32).toUInt32
  obtain ⟨b0, b5, b64⟩ := amount_bits b
  rw [toNat_shr64]
  unfold shrLo shrHi
  rw [maskOf_eq]
  by_cases h5 : b.toUInt32.toNat / 32 % 2 = 1
  · rw [ite_eq_left h5, ones_xor_ones, UInt32.and_zero, and_ones, xor_cancel_left, shr_core, b0]
    have hk : b.toNat % 64 = 32 + b.toNat % 32 := by omega
    have hw : Udiv.pair (a >>> 32).toUInt32 0 = a.toNat / 2 ^ 32 := by
      rw [← ha]
      unfold Udiv.pair
      simp only [show (0 : UInt32).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_add, Nat.reducePow]
      omega
    rw [hk, Nat.pow_add, ← Nat.div_div_eq_div_mul, hw]
  · rw [ite_eq_right h5, zero_xor_ones, and_ones, UInt32.and_zero, UInt32.xor_zero, shr_core, ha,
      b0]
    have hk : b.toNat % 64 = b.toNat % 32 := by omega
    rw [hk]

theorem sar_slot (a b : UInt64) :
    SlotRel (.i64 (UInt64.ofNat (BitVec.sshiftRight a.toBitVec (b % 64).toNat).toNat))
      (sarLo a.toUInt32 (a >>> 32).toUInt32 b.toUInt32)
      (sarHi a.toUInt32 (a >>> 32).toUInt32 b.toUInt32) := by
  rw [Signed64.shrS_sar]
  apply Udiv.eq_of_pair
  have ha := Udiv.pair_toUInt32 a
  have hlo := toNat_lt32 a.toUInt32
  have hhi := toNat_lt32 (a >>> 32).toUInt32
  have ha' := ha
  unfold Udiv.pair at ha'
  obtain ⟨b0, b5, b64⟩ := amount_bits b
  unfold sarLo sarHi
  rw [maskOf_eq, show ((31 : Fin 32).val) = 31 from rfl, sra_31]
  by_cases hs : (a >>> 32).toUInt32.toNat < 2147483648
  · rw [ite_eq_left hs, UInt32.zero_xor, toNat_sar_pos a b (by omega)]
    by_cases h5 : b.toUInt32.toNat / 32 % 2 = 1
    · rw [ite_eq_left h5, and_ones, and_ones, xor_cancel_left, UInt32.xor_self,
        sra_pos 0 b.toUInt32 (by decide), shr_core, b0]
      have hk : b.toNat % 64 = 32 + b.toNat % 32 := by omega
      have hw : Udiv.pair (a >>> 32).toUInt32 0 = a.toNat / 2 ^ 32 := by
        rw [← ha]
        unfold Udiv.pair
        simp only [show (0 : UInt32).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_add,
          Nat.reducePow]
        omega
      rw [hk, Nat.pow_add, ← Nat.div_div_eq_div_mul, hw]
    · rw [ite_eq_right h5, UInt32.and_zero, UInt32.and_zero, UInt32.xor_zero, UInt32.xor_zero,
        sra_pos _ b.toUInt32 hs, shr_core, ha, b0]
      have hk : b.toNat % 64 = b.toNat % 32 := by omega
      rw [hk]
  · rw [ite_eq_right hs, toNat_sar_neg a b (by omega)]
    by_cases h5 : b.toUInt32.toNat / 32 % 2 = 1
    · rw [ite_eq_left h5, and_ones, and_ones, xor_cancel_left, xor_cancel_right,
        sra_neg 0xFFFFFFFF b.toUInt32 (by decide), not_cross, pair_not, shr_core, pair_not, b0]
      have hk : b.toNat % 64 = 32 + b.toNat % 32 := by omega
      have hw : 18446744073709551615 - Udiv.pair (a >>> 32).toUInt32 0xFFFFFFFF =
          (18446744073709551615 - a.toNat) / 2 ^ 32 := by
        rw [← ha]
        unfold Udiv.pair
        simp only [show (0xFFFFFFFF : UInt32).toNat = 4294967295 from rfl, Nat.reducePow]
        omega
      rw [hk, Nat.pow_add, ← Nat.div_div_eq_div_mul, hw]
    · rw [ite_eq_right h5, UInt32.and_zero, UInt32.and_zero, UInt32.xor_zero, UInt32.xor_zero,
        sra_neg (a >>> 32).toUInt32 b.toUInt32 (by omega), not_cross, pair_not, shr_core,
        pair_not, ha, b0]
      have hk : b.toNat % 64 = b.toNat % 32 := by omega
      rw [hk]

/-! ## The register code of the operations -/

theorem regs_add (u : State) (a b : UInt64) (h3 : u.x 3 = a.toUInt32)
    (h4 : u.x 4 = (a >>> 32).toUInt32) (h5 : u.x 5 = b.toUInt32)
    (h6 : u.x 6 = (b >>> 32).toUInt32) :
    SlotRel (.i64 (a + b)) ((slotRun P σ addOps u).x 3) ((slotRun P σ addOps u).x 4) := by
  simp only [addOps]
  regs_simp
  rw [h3, h4, h5, h6]
  exact add_slot a b

theorem regs_sub (u : State) (a b : UInt64) (h3 : u.x 3 = a.toUInt32)
    (h4 : u.x 4 = (a >>> 32).toUInt32) (h5 : u.x 5 = b.toUInt32)
    (h6 : u.x 6 = (b >>> 32).toUInt32) :
    SlotRel (.i64 (a - b)) ((slotRun P σ subOps u).x 3) ((slotRun P σ subOps u).x 4) := by
  simp only [subOps]
  regs_simp
  rw [h3, h4, h5, h6]
  exact sub_slot a b

theorem regs_mul (u : State) (a b : UInt64) (h3 : u.x 3 = a.toUInt32)
    (h4 : u.x 4 = (a >>> 32).toUInt32) (h5 : u.x 5 = b.toUInt32)
    (h6 : u.x 6 = (b >>> 32).toUInt32) :
    SlotRel (.i64 (a * b)) ((slotRun P σ mulOps u).x 3) ((slotRun P σ mulOps u).x 4) := by
  simp only [mulOps]
  regs_simp
  rw [h3, h4, h5, h6]
  exact mul_slot a b

theorem regs_and (u : State) (a b : UInt64) (h3 : u.x 3 = a.toUInt32)
    (h4 : u.x 4 = (a >>> 32).toUInt32) (h5 : u.x 5 = b.toUInt32)
    (h6 : u.x 6 = (b >>> 32).toUInt32) :
    SlotRel (.i64 (a &&& b)) ((slotRun P σ [.and 3 3 5, .and 4 4 6] u).x 3)
      ((slotRun P σ [.and 3 3 5, .and 4 4 6] u).x 4) := by
  regs_simp
  rw [h3, h4, h5, h6]
  exact and_slot a b

theorem regs_or (u : State) (a b : UInt64) (h3 : u.x 3 = a.toUInt32)
    (h4 : u.x 4 = (a >>> 32).toUInt32) (h5 : u.x 5 = b.toUInt32)
    (h6 : u.x 6 = (b >>> 32).toUInt32) :
    SlotRel (.i64 (a ||| b)) ((slotRun P σ [.or 3 3 5, .or 4 4 6] u).x 3)
      ((slotRun P σ [.or 3 3 5, .or 4 4 6] u).x 4) := by
  regs_simp
  rw [h3, h4, h5, h6]
  exact or_slot a b

theorem regs_xor (u : State) (a b : UInt64) (h3 : u.x 3 = a.toUInt32)
    (h4 : u.x 4 = (a >>> 32).toUInt32) (h5 : u.x 5 = b.toUInt32)
    (h6 : u.x 6 = (b >>> 32).toUInt32) :
    SlotRel (.i64 (a ^^^ b)) ((slotRun P σ [.xor 3 3 5, .xor 4 4 6] u).x 3)
      ((slotRun P σ [.xor 3 3 5, .xor 4 4 6] u).x 4) := by
  regs_simp
  rw [h3, h4, h5, h6]
  exact xor_slot a b

theorem regs_eq (u : State) (a b : UInt64) (h3 : u.x 3 = a.toUInt32)
    (h4 : u.x 4 = (a >>> 32).toUInt32) (h5 : u.x 5 = b.toUInt32)
    (h6 : u.x 6 = (b >>> 32).toUInt32) :
    SlotRel (.i32 (if a = b then 1 else 0)) ((slotRun P σ eqOps u).x 3)
      ((slotRun P σ eqOps u).x 0) := by
  simp only [eqOps]
  regs_simp
  rw [h3, h4, h5, h6, sext_one]
  exact eq_slot a b

/-- The equality of the `i32`s in x3 and x5 as 1 or 0 in x3. -/
theorem regs_eq32 (u : State) (a b : UInt32) (h3 : u.x 3 = a) (h5 : u.x 5 = b) :
    (slotRun P σ [.xor 3 3 5, .sltiu 3 3 1] u).x 3 = if a = b then 1 else 0 := by
  regs_simp
  rw [h3, h5, sext_one]
  exact flag_iff ((lt_one_iff _).trans UInt32.xor_eq_zero_iff)

theorem regs_ne (u : State) (a b : UInt64) (h3 : u.x 3 = a.toUInt32)
    (h4 : u.x 4 = (a >>> 32).toUInt32) (h5 : u.x 5 = b.toUInt32)
    (h6 : u.x 6 = (b >>> 32).toUInt32) :
    SlotRel (.i32 (if a ≠ b then 1 else 0)) ((slotRun P σ neOps u).x 3)
      ((slotRun P σ neOps u).x 0) := by
  simp only [neOps]
  regs_simp
  rw [h3, h4, h5, h6]
  exact ne_slot a b

theorem regs_ltU (u : State) (a b : UInt64) (h3 : u.x 3 = a.toUInt32)
    (h4 : u.x 4 = (a >>> 32).toUInt32) (h5 : u.x 5 = b.toUInt32)
    (h6 : u.x 6 = (b >>> 32).toUInt32) :
    SlotRel (.i32 (if a < b then 1 else 0)) ((slotRun P σ (ltOps .sltu) u).x 3)
      ((slotRun P σ (ltOps .sltu) u).x 0) := by
  simp only [ltOps]
  regs_simp
  rw [h3, h4, h5, h6]
  exact lt_slot a b

theorem regs_ltS (u : State) (a b : UInt64) (h3 : u.x 3 = a.toUInt32)
    (h4 : u.x 4 = (a >>> 32).toUInt32) (h5 : u.x 5 = b.toUInt32)
    (h6 : u.x 6 = (b >>> 32).toUInt32) :
    SlotRel (.i32 (if a.toInt64 < b.toInt64 then 1 else 0)) ((slotRun P σ (ltOps .slt) u).x 3)
      ((slotRun P σ (ltOps .slt) u).x 0) := by
  simp only [ltOps]
  regs_simp
  rw [h3, h4, h5, h6]
  exact slt_slot a b

theorem regs_geU (u : State) (a b : UInt64) (h3 : u.x 3 = a.toUInt32)
    (h4 : u.x 4 = (a >>> 32).toUInt32) (h5 : u.x 5 = b.toUInt32)
    (h6 : u.x 6 = (b >>> 32).toUInt32) :
    SlotRel (.i32 (if a ≥ b then 1 else 0)) ((slotRun P σ (ltOps .sltu ++ notOps) u).x 3)
      ((slotRun P σ (ltOps .sltu ++ notOps) u).x 0) := by
  simp only [ltOps, notOps]
  regs_simp
  rw [h3, h4, h5, h6, sext_one]
  exact ge_slot a b

theorem regs_leU (u : State) (a b : UInt64) (h3 : u.x 3 = a.toUInt32)
    (h4 : u.x 4 = (a >>> 32).toUInt32) (h5 : u.x 5 = b.toUInt32)
    (h6 : u.x 6 = (b >>> 32).toUInt32) :
    SlotRel (.i32 (if a ≤ b then 1 else 0)) ((slotRun P σ (gtOps .sltu ++ notOps) u).x 3)
      ((slotRun P σ (gtOps .sltu ++ notOps) u).x 0) := by
  simp only [gtOps, notOps]
  regs_simp
  rw [h3, h4, h5, h6, sext_one]
  exact le_slot a b

theorem regs_leS (u : State) (a b : UInt64) (h3 : u.x 3 = a.toUInt32)
    (h4 : u.x 4 = (a >>> 32).toUInt32) (h5 : u.x 5 = b.toUInt32)
    (h6 : u.x 6 = (b >>> 32).toUInt32) :
    SlotRel (.i32 (if a.toInt64 ≤ b.toInt64 then 1 else 0))
      ((slotRun P σ (gtOps .slt ++ notOps) u).x 3)
      ((slotRun P σ (gtOps .slt ++ notOps) u).x 0) := by
  simp only [gtOps, notOps]
  regs_simp
  rw [h3, h4, h5, h6, sext_one]
  exact sle_slot a b

theorem regs_eqz (u : State) (a : UInt64) (h3 : u.x 3 = a.toUInt32)
    (h4 : u.x 4 = (a >>> 32).toUInt32) :
    SlotRel (.i32 (if a = 0 then 1 else 0)) ((slotRun P σ [.or 3 3 4, .sltiu 3 3 1] u).x 3)
      ((slotRun P σ [.or 3 3 4, .sltiu 3 3 1] u).x 0) := by
  regs_simp
  rw [h3, h4, sext_one]
  exact eqz_slot a

theorem regs_shl (u : State) (a b : UInt64) (h3 : u.x 3 = a.toUInt32)
    (h4 : u.x 4 = (a >>> 32).toUInt32) (h5 : u.x 5 = b.toUInt32) :
    SlotRel (.i64 (a <<< (b % 64))) ((slotRun P σ shlOps u).x 3)
      ((slotRun P σ shlOps u).x 4) := by
  have e : (slotRun P σ shlOps u).x 3 = shlLo (u.x 3) (u.x 4) (u.x 5) ∧
      (slotRun P σ shlOps u).x 4 = shlHi (u.x 3) (u.x 4) (u.x 5) := by
    simp only [shlOps, maskOps]
    regs_simp
    exact ⟨rfl, rfl⟩
  rw [e.1, e.2, h3, h4, h5]
  exact shl_slot a b

theorem regs_shr (u : State) (a b : UInt64) (h3 : u.x 3 = a.toUInt32)
    (h4 : u.x 4 = (a >>> 32).toUInt32) (h5 : u.x 5 = b.toUInt32) :
    SlotRel (.i64 (a >>> (b % 64))) ((slotRun P σ shrOps u).x 3)
      ((slotRun P σ shrOps u).x 4) := by
  have e : (slotRun P σ shrOps u).x 3 = shrLo (u.x 3) (u.x 4) (u.x 5) ∧
      (slotRun P σ shrOps u).x 4 = shrHi (u.x 3) (u.x 4) (u.x 5) := by
    simp only [shrOps, maskOps]
    regs_simp
    exact ⟨rfl, rfl⟩
  rw [e.1, e.2, h3, h4, h5]
  exact shr_slot a b

theorem regs_sar (u : State) (a b : UInt64) (h3 : u.x 3 = a.toUInt32)
    (h4 : u.x 4 = (a >>> 32).toUInt32) (h5 : u.x 5 = b.toUInt32) :
    SlotRel (.i64 (UInt64.ofNat (BitVec.sshiftRight a.toBitVec (b % 64).toNat).toNat))
      ((slotRun P σ sarOps u).x 3) ((slotRun P σ sarOps u).x 4) := by
  have e : (slotRun P σ sarOps u).x 3 = sarLo (u.x 3) (u.x 4) (u.x 5) ∧
      (slotRun P σ sarOps u).x 4 = sarHi (u.x 3) (u.x 4) (u.x 5) := by
    simp only [sarOps, maskOps]
    regs_simp
    exact ⟨rfl, rfl⟩
  rw [e.1, e.2, h3, h4, h5]
  exact sar_slot a b

end LeanExe.RV32
