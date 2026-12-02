module

public import LeanExe.RV32.Isla.Check

@[expose] public section

/-!
The arithmetic of the traces of `tests/isla/rv32` as the model's `UInt32` operations.  The Sail
model computes on bit vectors and on integers of 128 bits, so a trace writes a register with a
natural number built from the operands' `toNat`, sign-extended where the model reads a word as an
integer, and these lemmas state each such number as the model's word.  `rv_eval` takes them in its
set, and the forward direction's leaves take the conditional ones, such as the quotient by a
nonzero divisor, with the path's facts.
-/

namespace LeanExe.RV32.Isla

/-- The word `a` sign-extended from 32 to 128 bits, as the trace writes it. -/
theorem sint128_ext32 (a : UInt32) :
    LeanExe.A64.Isla.sint 128
        (a.toNat + a.toNat / 2147483648 * 340282366920938463463374607427473244160) = sint a := by
  have := a.toNat_lt
  unfold LeanExe.A64.Isla.sint sint
  by_cases h : a.toNat < 2147483648
  · rw [ite_eq_left h, Nat.div_eq_of_lt h]
    simp only [Nat.zero_mul, Nat.add_zero, Nat.reducePow, Nat.reduceSub]
    omega
  · rw [ite_eq_right h, show a.toNat / 2147483648 = 1 by omega]
    simp only [Nat.one_mul, Nat.reducePow, Nat.reduceSub]
    omega

/-- A word read as a 128-bit integer, as the unsigned comparisons do. -/
theorem sint128_toNat (a : UInt32) : LeanExe.A64.Isla.sint 128 a.toNat = a.toNat := by
  have := a.toNat_lt
  unfold LeanExe.A64.Isla.sint
  rw [Nat.div_eq_of_lt (by simp only [Nat.reducePow, Nat.reduceSub]; omega)]
  simp

/-- A word sign-extended from 64 to 128 bits after its zero extension to 64, as the divisions read
it. -/
theorem ext64_32 (a : UInt32) :
    a.toNat % 18446744073709551616 +
        a.toNat % 18446744073709551616 / 9223372036854775808 *
          340282366920938463444927863358058659840 = a.toNat := by
  have := a.toNat_lt
  rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
  simp

/-- The 12-bit immediate sign-extended to 32 bits, as the trace writes it. -/
theorem toNat_sext12 (imm : Fin 4096) :
    (sext 12 imm.val).toNat = imm.val + imm.val / 2048 * 4294963200 := by
  have := imm.isLt
  unfold sext
  by_cases h : imm.val < 2048
  · rw [ite_eq_left (by simpa using h), Nat.div_eq_of_lt h]
    simp only [UInt32.toNat_ofNat', Nat.reducePow]
    omega
  · rw [ite_eq_right (by simpa using h), show imm.val / 2048 = 1 by omega]
    simp only [Nat.reducePow, UInt32.toNat_sub, UInt32.toNat_ofNat', Nat.one_mul]
    omega

theorem ofNat_add32 (a b : UInt32) : UInt32.ofNat ((a.toNat + b.toNat) % 4294967296) = a + b := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_ofNat', UInt32.toNat_add, Nat.reducePow, Nat.mod_mod]

theorem ofNat_sub32 (a b : UInt32) :
    UInt32.ofNat ((a.toNat + (4294967296 - b.toNat)) % 4294967296) = a - b := by
  have := b.toNat_lt
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_ofNat', UInt32.toNat_sub, Nat.reducePow, Nat.mod_mod]
  omega

theorem ofNat_and32 (a b : UInt32) : UInt32.ofNat (a.toNat &&& b.toNat) = a &&& b := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_ofNat', UInt32.toNat_and, Nat.reducePow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right b.toNat_lt)

theorem ofNat_or32 (a b : UInt32) : UInt32.ofNat (a.toNat ||| b.toNat) = a ||| b := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_ofNat', UInt32.toNat_or, Nat.reducePow]
  exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow a.toNat_lt b.toNat_lt)

theorem ofNat_xor32 (a b : UInt32) : UInt32.ofNat (a.toNat ^^^ b.toNat) = a ^^^ b := by
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_ofNat', UInt32.toNat_xor, Nat.reducePow]
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow a.toNat_lt b.toNat_lt)

theorem toNat_32 : (32 : UInt32).toNat = 32 := rfl

/-- `SLL`: a shift by the low 5 bits of the second operand. -/
theorem ofNat_sll32 (a b : UInt32) :
    UInt32.ofNat (if b.toNat % 32 < 32 then a.toNat * 2 ^ (b.toNat % 32) % 4294967296 else 0) =
      a <<< (b % 32) := by
  rw [ite_eq_left (Nat.mod_lt _ (by decide))]
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_ofNat', UInt32.toNat_shiftLeft, UInt32.toNat_mod, toNat_32,
    Nat.shiftLeft_eq, Nat.reducePow, Nat.mod_mod]

/-- `SRL`: a shift by the low 5 bits of the second operand. -/
theorem ofNat_srl32 (a b : UInt32) :
    UInt32.ofNat (if b.toNat % 32 < 32 then a.toNat / 2 ^ (b.toNat % 32) else 0) =
      a >>> (b % 32) := by
  rw [ite_eq_left (Nat.mod_lt _ (by decide))]
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_ofNat', UInt32.toNat_shiftRight, UInt32.toNat_mod, toNat_32,
    Nat.shiftRight_eq_div_pow, Nat.reducePow, Nat.mod_mod]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.toNat_lt)

/-- SMT-LIB's `bvashr` of width 32 by `k` below 32 is the model's `sra`. -/
theorem ofNat_ashr32 (a : UInt32) {k : Nat} (hk : k < 32) :
    UInt32.ofNat (LeanExe.A64.Isla.ashr 32 a.toNat k) = sra a k := by
  have ha := a.toNat_lt
  apply UInt32.toNat_inj.mp
  show (UInt32.ofNat (LeanExe.A64.Isla.ashr 32 a.toNat k)).toNat = (a.toBitVec.sshiftRight k).toNat
  rw [UInt32.toNat_ofNat', BitVec.toNat_sshiftRight, BitVec.msb_eq_decide]
  unfold LeanExe.A64.Isla.ashr LeanExe.A64.Isla.lshr
  rw [ite_eq_left hk, ite_eq_left hk]
  simp only [UInt32.toNat_toBitVec, Nat.reducePow, Nat.reduceSub, Nat.shiftRight_eq_div_pow]
  by_cases h : a.toNat / 2147483648 % 2 = 0
  · rw [ite_eq_left h, decide_eq_false (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)
  · rw [ite_eq_right h, decide_eq_true (by omega)]
    simp only [↓reduceIte]
    have hp := Nat.two_pow_pos k
    generalize 2 ^ k = p at *
    have : (4294967295 - a.toNat) / p ≤ 4294967295 := Nat.le_trans (Nat.div_le_self _ _) (by omega)
    generalize (4294967295 - a.toNat) / p = q at *
    omega

theorem ofNat_sra32 (a b : UInt32) :
    UInt32.ofNat (LeanExe.A64.Isla.ashr 32 a.toNat (b.toNat % 32 % 4294967296)) =
      sra a (b % 32).toNat := by
  rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
    ofNat_ashr32 a (Nat.mod_lt _ (by decide)), UInt32.toNat_mod, toNat_32]

theorem ofNat_srai32 (a : UInt32) (k : Fin 32) :
    UInt32.ofNat (LeanExe.A64.Isla.ashr 32 a.toNat k.val) = sra a k.val :=
  ofNat_ashr32 a k.isLt

theorem ofNat_slli32 (a : UInt32) (k : Fin 32) :
    UInt32.ofNat (a.toNat * 2 ^ k.val % 4294967296) = a <<< UInt32.ofNat k.val := by
  have := k.isLt
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_ofNat', UInt32.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.reducePow,
    Nat.mod_mod]
  rw [Nat.mod_eq_of_lt (show k.val < 4294967296 by omega),
    Nat.mod_eq_of_lt (show k.val < 32 by omega)]

theorem ofNat_srli32 (a : UInt32) (k : Fin 32) :
    UInt32.ofNat (a.toNat / 2 ^ k.val) = a >>> UInt32.ofNat k.val := by
  have := k.isLt
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_ofNat', UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    Nat.reducePow]
  rw [Nat.mod_eq_of_lt (show k.val < 4294967296 by omega),
    Nat.mod_eq_of_lt (show k.val < 32 by omega),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.toNat_lt)]

/-- `MUL`: the low word of the product of the operands sign-extended to 128 bits. -/
theorem ofNat_mul32 (a b : UInt32) :
    UInt32.ofNat ((a.toNat + a.toNat / 2147483648 * 340282366920938463463374607427473244160) *
          (b.toNat + b.toNat / 2147483648 * 340282366920938463463374607427473244160) %
        340282366920938463463374607431768211456 % 18446744073709551616 % 4294967296) = a * b := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_ofNat', UInt32.toNat_mul, Nat.reducePow, Nat.mod_mod]
  rw [Nat.mod_mod_of_dvd _ (by decide : (4294967296 : Nat) ∣ 18446744073709551616),
    Nat.mod_mod_of_dvd _ (by decide : (4294967296 : Nat) ∣ 340282366920938463463374607431768211456),
    Nat.mul_mod, Nat.mul_mod a.toNat]
  congr 2 <;> omega

/-- `MULHU`: the high word of the product, which is below 2^64. -/
theorem ofNat_mulhu32 (a b : UInt32) :
    UInt32.ofNat (a.toNat * b.toNat % 340282366920938463463374607431768211456 %
        18446744073709551616 / 4294967296 % 4294967296) =
      UInt32.ofNat (a.toNat * b.toNat / 4294967296) := by
  have hab : a.toNat * b.toNat < 18446744073709551616 :=
    Nat.mul_lt_mul'' a.toNat_lt b.toNat_lt
  rw [Nat.mod_eq_of_lt (show a.toNat * b.toNat < 340282366920938463463374607431768211456 by omega),
    Nat.mod_eq_of_lt hab,
    Nat.mod_eq_of_lt (show a.toNat * b.toNat / 4294967296 < 4294967296 by omega)]

/-- `DIVU` by a nonzero divisor: Sail's quotient of the 128-bit integers, cut to 32 bits. -/
theorem ofNat_divu32 (a b : UInt32) (h : ¬b.toNat = 0) :
    UInt32.ofNat (LeanExe.A64.Isla.sdiv 128 a.toNat b.toNat % 4294967296) = a / b := by
  rw [ofNat_mod32]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  rw [LeanExe.A64.Isla.sdiv_128 (by omega) (by omega) (by omega)]
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_ofNat', UInt32.toNat_div, Nat.reducePow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)

/-- `REMU` by a nonzero divisor: Sail's remainder of the 128-bit integers, cut to 32 bits. -/
theorem ofNat_remu32 (a b : UInt32) (h : ¬b.toNat = 0) :
    UInt32.ofNat (LeanExe.A64.Isla.srem 128 a.toNat b.toNat % 4294967296) = a % b := by
  rw [ofNat_mod32]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have h2 : (2 : Nat) ^ 128 = 340282366920938463463374607431768211456 := by decide
  unfold LeanExe.A64.Isla.srem LeanExe.A64.Isla.urem
  rw [h2, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h]
  apply UInt32.toNat_inj.mp
  simp only [UInt32.toNat_ofNat', UInt32.toNat_mod, Nat.reducePow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha)

theorem ofNat_toNat_mod32 (a : UInt32) : UInt32.ofNat (a.toNat % 4294967296) = a := by
  rw [Nat.mod_eq_of_lt a.toNat_lt]
  exact UInt32.ofNat_toNat

theorem ofNat_max32 : UInt32.ofNat 4294967295 = 4294967295 := rfl

theorem ofNat_zero32 : UInt32.ofNat 0 = 0 := rfl

theorem ofNat_one32 : UInt32.ofNat 1 = 1 := rfl

theorem eq_zero_toNat (a : UInt32) : (a = 0) = (a.toNat = 0) := by
  rw [← UInt32.toNat_inj]
  rfl

theorem lt_toNat (a b : UInt32) : (a < b) = (a.toNat < b.toNat) := rfl

/-- The target of a B-type branch, as the trace writes it: the program counter plus the offset of
`b12:b11:imm6:imm4:'0'` sign-extended from 13 bits. -/
theorem bTarget (pc : UInt32) (b12 : Fin 2) (imm6 : Fin 64) (imm4 : Fin 16) (b11 : Fin 2) :
    (pc.toNat + ((((b12.val * 2 + b11.val) * 64 + imm6.val) * 16 + imm4.val) * 2 +
        (((b12.val * 2 + b11.val) * 64 + imm6.val) * 16 + imm4.val) * 2 / 4096 * 4294959104)) %
      4294967296 = (pc + bOffset b12 imm6 imm4 b11).toNat := by
  have := pc.toNat_lt
  have := b12.isLt
  have := imm6.isLt
  have := imm4.isLt
  have := b11.isLt
  unfold bOffset sext
  simp only [Nat.reducePow, Nat.reduceSub]
  split
  · simp only [UInt32.toNat_add, UInt32.toNat_ofNat', Nat.reducePow]
    omega
  · simp only [UInt32.toNat_add, UInt32.toNat_sub, UInt32.toNat_ofNat', Nat.reducePow]
    omega

/-- The target of `JAL`, as the trace writes it: the program counter plus the offset of
`b20:imm8:b11:imm10:'0'` sign-extended from 21 bits. -/
theorem jTarget (pc : UInt32) (b20 : Fin 2) (imm10 : Fin 1024) (b11 : Fin 2) (imm8 : Fin 256) :
    (pc.toNat + ((((b20.val * 256 + imm8.val) * 2 + b11.val) * 1024 + imm10.val) * 2 +
        (((b20.val * 256 + imm8.val) * 2 + b11.val) * 1024 + imm10.val) * 2 / 1048576 *
          4292870144)) % 4294967296 = (pc + jOffset b20 imm10 b11 imm8).toNat := by
  have := pc.toNat_lt
  have := b20.isLt
  have := imm10.isLt
  have := b11.isLt
  have := imm8.isLt
  unfold jOffset sext
  simp only [Nat.reducePow, Nat.reduceSub]
  split
  · simp only [UInt32.toNat_add, UInt32.toNat_ofNat', Nat.reducePow]
    omega
  · simp only [UInt32.toNat_add, UInt32.toNat_sub, UInt32.toNat_ofNat', Nat.reducePow]
    omega

/-- The target of `JALR`, as the trace writes it: the register plus the sign-extended immediate,
with bit 0 cleared. -/
theorem jalrTarget (a : UInt32) (imm : Fin 4096) :
    ((a.toNat + (imm.val + imm.val / 2048 * 4294963200)) % 4294967296 &&& 4294967294) =
      ((a + sext 12 imm.val) &&& 0xFFFFFFFE).toNat := by
  rw [← toNat_sext12, UInt32.toNat_and, UInt32.toNat_add]
  rfl

end LeanExe.RV32.Isla
