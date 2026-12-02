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

/-! The loads and stores.  Their traces read the base register through Isla's linearized `rX`,
add the sign-extended immediate as natural numbers, test the address's alignment with a 128-bit
remainder and its page with a mask, compare it with the PMA regions through `sint 128`, and read
or write its bytes; these lemmas state each step in the model's terms. -/

/-- Register x`k` of x1 to x7 as the linearized read of the trace reads it. -/
theorem x_mk (s : State) (k : Nat) (h : k < 8) (h0 : k ≠ 0) : s.x ⟨k, h⟩ = regIdx s (k - 1) := by
  unfold State.x regIdx
  simp only [h0, ↓reduceDIte, show k - 1 < 31 by omega]

/-- Register x0 reads as 0. -/
theorem x_mk0 (s : State) (h : 0 < 8) : s.x ⟨0, h⟩ = 0 := rfl

/-- A base register plus the sign-extended immediate, as the trace writes the address. -/
theorem toNat_addr (a : UInt32) (imm : Fin 4096) :
    (a + sext 12 imm.val).toNat =
      (a.toNat + (imm.val + imm.val / 2048 * 4294963200)) % 4294967296 := by
  rw [← toNat_sext12, UInt32.toNat_add]

/-- The address of `toNat_addr` as a word. -/
theorem ofNat_addr (a : UInt32) (imm : Fin 4096) :
    UInt32.ofNat ((a.toNat + (imm.val + imm.val / 2048 * 4294963200)) % 4294967296) =
      a + sext 12 imm.val := by
  rw [← toNat_sext12, ofNat_add32]

/-- SMT-LIB's `bvsrem` of two numbers below `2 ^ 127` at width 128 is their remainder. -/
theorem srem128_small (a b : Nat) (ha : a < 2 ^ 127) (hb : b < 2 ^ 127) (hb0 : 0 < b) :
    LeanExe.A64.Isla.srem 128 a b = a % b := by
  unfold LeanExe.A64.Isla.srem LeanExe.A64.Isla.urem
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- A number below `2 ^ 127` read as a 128-bit two's complement integer is itself. -/
theorem sint128_small (a : Nat) (h : a < 2 ^ 127) : LeanExe.A64.Isla.sint 128 a = a := by
  unfold LeanExe.A64.Isla.sint
  rw [Nat.div_eq_of_lt (by simpa using h)]
  simp

/-- The mask of a 4 KiB page's number below 2 ^ 32. -/
theorem and_page (x : Nat) (hx : x < 4294967296) : x &&& 4294963200 = x / 4096 * 4096 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h1 : (4294963200 : Nat) = (2 ^ 20 - 1) * 2 ^ 12 := by decide
  have h2 : (4096 : Nat) = 2 ^ 12 := by decide
  rw [h1, h2, Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases hi : 12 ≤ i
  · by_cases hj : i < 32
    · simp [hi, show i - 12 < 20 by omega, Nat.sub_add_cancel hi]
    · have : x.testBit i = false :=
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (n := 2) (by decide) (show 32 ≤ i by omega)))
      simp [hi, show ¬ i - 12 < 20 by omega, Nat.sub_add_cancel hi, this]
  · simp [hi]

/-- The OR of a number below `2 ^ k` and a number shifted left by `k` within 32 bits is their
sum. -/
theorem or_shl32 {x b k : Nat} (hx : x < 2 ^ k) (hb : b * 2 ^ k < 4294967296) :
    x ||| b <<< k % 4294967296 = x + b * 2 ^ k := by
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hb, Nat.or_comm, ← Nat.shiftLeft_eq,
    ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq, Nat.add_comm]

/-- The semantics' four bytes from `a` are the model's `load32`. -/
theorem bytes_load32 (m : UInt32 → UInt8) (a : UInt32) : bytes m a 4 = (load32 m a).toNat := by
  simp only [load32, bytes, UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32,
    UInt32.toNat_ofNat, UInt32.add_assoc, UInt32.reduceAdd, Nat.reducePow, Nat.reduceMod]
  have := UInt8.toNat_lt (m a)
  have := UInt8.toNat_lt (m (a + 1))
  have := UInt8.toNat_lt (m (a + 2))
  have := UInt8.toNat_lt (m (a + 3))
  rw [or_shl32 (k := 8) ?_ ?_, or_shl32 (k := 16) ?_ ?_, or_shl32 (k := 24) ?_ ?_]
  all_goals omega

/-- The semantics' write of a word's four bytes at `a` is the model's `store32`. -/
theorem writeBytes_store32 (m : UInt32 → UInt8) (a v : UInt32) :
    writeBytes m a v.toNat 4 = store32 m a v := by
  funext b
  simp only [writeBytes, store32, UInt32.lt_iff_toNat_lt, UInt32.reduceToNat]
  split
  · apply UInt8.toNat_inj.mp
    have e : ((b - a) * 8).toNat % 32 = (b - a).toNat * 8 := by
      rw [UInt32.toNat_mul]
      simp only [UInt32.reduceToNat]
      omega
    rw [UInt8.toNat_ofNat', UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, e,
      Nat.shiftRight_eq_div_pow,
      show 2 ^ ((b - a).toNat * 8) = 256 ^ (b - a).toNat by rw [Nat.pow_mul']]
  · rfl

/-- The value of `senvcfg`, which the profile leaves unknown, has 64 bits. -/
theorem bv64_true (x : BitVec 64) : (x.toNat < 18446744073709551616) = True :=
  eq_true x.isLt

/-- A word's `toNat` below the moduli that the address arithmetic of the loads and stores
applies. -/
theorem toNat_mod32 (x : UInt32) : x.toNat % 4294967296 = x.toNat := Nat.mod_eq_of_lt x.toNat_lt

theorem toNat_mod34 (x : UInt32) : x.toNat % 17179869184 = x.toNat := by
  have := x.toNat_lt
  omega

theorem toNat_mod64 (x : UInt32) : x.toNat % 18446744073709551616 = x.toNat := by
  have := x.toNat_lt
  omega

theorem toNat_div63 (x : UInt32) : x.toNat / 9223372036854775808 = 0 := by
  have := x.toNat_lt
  omega

/-- The sign-extended 12-bit immediate is below 2 ^ 32. -/
theorem imm_mod32 (imm : Fin 4096) :
    (imm.val + imm.val / 2048 * 4294963200) % 4294967296 =
      imm.val + imm.val / 2048 * 4294963200 := by
  have := imm.isLt
  omega

/-- The alignment test of a word address: `bvsrem` by 4 at width 128. -/
theorem srem128_toNat4 (x : UInt32) : LeanExe.A64.Isla.srem 128 x.toNat 4 = x.toNat % 4 := by
  have := x.toNat_lt
  exact srem128_small _ _ (by omega) (by omega) (by omega)

theorem mod4_mod64 (x : Nat) : x % 4 % 18446744073709551616 = x % 4 := by omega

theorem mod4_div63 (x : Nat) : x % 4 / 9223372036854775808 = 0 := by omega

/-- A 64-bit number read as a 128-bit two's complement integer. -/
theorem sint128_mod64 (x : Nat) :
    LeanExe.A64.Isla.sint 128 (x % 18446744073709551616) =
      ((x % 18446744073709551616 : Nat) : Int) :=
  sint128_small _ (by omega)

/-- The page masks of the loads' and stores' traces. -/
theorem and_page_toNat (x : UInt32) : x.toNat &&& 4294963200 = x.toNat / 4096 * 4096 :=
  and_page _ x.toNat_lt

theorem and_page_mod (y : Nat) : y % 4294967296 &&& 4294963200 = y % 4294967296 / 4096 * 4096 :=
  and_page _ (Nat.mod_lt _ (by decide))

theorem toNat_add_mod64 (x : UInt32) (c : Nat) (h : c < 4294967296) :
    (x.toNat + c) % 18446744073709551616 = x.toNat + c := by
  have := x.toNat_lt
  omega

theorem toNat_add_div63 (x : UInt32) (c : Nat) (h : c < 4294967296) :
    (x.toNat + c) / 9223372036854775808 = 0 := by
  have := x.toNat_lt
  omega

theorem sint128_toNat_add (x : UInt32) (c : Nat) (h : c < 4294967296) :
    LeanExe.A64.Isla.sint 128 (x.toNat + c) = ((x.toNat + c : Nat) : Int) := by
  have := x.toNat_lt
  exact sint128_small _ (by omega)

/-- The linearized read of the register `m` of x0 to x7 in a store's trace, after the field bound
`fin8_eq` and the declared values of x7 to x1. -/
theorem chainX (s : State) (m : Fin 8) :
    (bif !decide (m.val = 0) && !decide (m.val = 1) && !decide (m.val = 2) && !decide (m.val = 3) &&
          !decide (m.val = 4) && !decide (m.val = 5) && !decide (m.val = 6) &&
          decide (m.val = 7) then (regIdx s 6).toNat
      else bif !decide (m.val = 0) && !decide (m.val = 1) && !decide (m.val = 2) &&
          !decide (m.val = 3) && !decide (m.val = 4) && !decide (m.val = 5) &&
          decide (m.val = 6) then (regIdx s 5).toNat
      else bif !decide (m.val = 0) && !decide (m.val = 1) && !decide (m.val = 2) &&
          !decide (m.val = 3) && !decide (m.val = 4) && decide (m.val = 5) then (regIdx s 4).toNat
      else bif !decide (m.val = 0) && !decide (m.val = 1) && !decide (m.val = 2) &&
          !decide (m.val = 3) && decide (m.val = 4) then (regIdx s 3).toNat
      else bif !decide (m.val = 0) && !decide (m.val = 1) && !decide (m.val = 2) &&
          decide (m.val = 3) then (regIdx s 2).toNat
      else bif !decide (m.val = 0) && !decide (m.val = 1) &&
          decide (m.val = 2) then (regIdx s 1).toNat
      else bif !decide (m.val = 0) && decide (m.val = 1) then (regIdx s 0).toNat
      else bif decide (m.val = 0) then 0 else (regIdx s 30).toNat) = (s.x m).toNat := by
  rcases m with ⟨_ | _ | _ | _ | _ | _ | _ | _ | k, hk⟩
  all_goals simp [State.x, regIdx]
  omega

/-- A register field of x0 to x7 differs from every number from 8. -/
theorem fin8_eq (m : Fin 8) (k : Nat) : (m.val = k + 8) = False := by
  have := m.isLt
  simp only [eq_iff_iff, iff_false]
  omega

/-- The immediate of `SW`, `imm7:imm5`, sign-extended from 12 bits as the trace writes it. -/
theorem toNat_sextS (imm7 : Fin 128) (imm5 : Fin 32) :
    (sext 12 (imm7.val * 32 + imm5.val)).toNat =
      imm7.val * 32 + imm5.val + (imm7.val * 32 + imm5.val) / 2048 * 4294963200 :=
  toNat_sext12 ⟨imm7.val * 32 + imm5.val, by omega⟩

theorem immS_mod32 (imm7 : Fin 128) (imm5 : Fin 32) :
    (imm7.val * 32 + imm5.val + (imm7.val * 32 + imm5.val) / 2048 * 4294963200) % 4294967296 =
      imm7.val * 32 + imm5.val + (imm7.val * 32 + imm5.val) / 2048 * 4294963200 := by
  have := imm7.isLt
  have := imm5.isLt
  omega

/-- A store's base register plus its immediate, as the trace writes the address. -/
theorem toNat_addrS (a : UInt32) (imm7 : Fin 128) (imm5 : Fin 32) :
    (a + sext 12 (imm7.val * 32 + imm5.val)).toNat =
      (a.toNat + (imm7.val * 32 + imm5.val + (imm7.val * 32 + imm5.val) / 2048 * 4294963200)) %
        4294967296 := by
  rw [UInt32.toNat_add, toNat_sextS]

/-- Normalizes the formula of a load or store after its declared values are fixed: the address
as the model's word, the alignment test, the page test, and the PMA comparisons as linear
arithmetic over it, the device test as the platform's, and the bytes as the model's word.  The
lemmas in brackets join the set. -/
syntax "rv_mnorm" " [" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| rv_mnorm [$xs,*] $(loc)?) => `(tactic| simp (disch := decide) only [toNat_mod32,
      toNat_mod34, toNat_mod64, toNat_div63, toNat_add_mod64, toNat_add_div63, imm_mod32,
      srem128_toNat4, mod4_mod64, mod4_div63, sint128_mod64, sint128_toNat, sint128_toNat_add,
      sint128_small, and_page_toNat, and_page_mod, bv64_true, device, Bool.true_and,
      beq_self_eq_true, UInt32.ofNat_toNat, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add,
      bytes_load32, devRead, devWrite, toNat_lt32, not_true_eq_false, not_false_eq_true, true_and,
      and_true, false_and, and_false, ↓reduceIte, eq_self_iff_true, $xs,*] $(loc)?)

/-- Closes the equation of a load's or store's outcome with `exec`'s state, which `hs` gives:
the device test and whether the address is mapped select `exec`'s branch. -/
syntax "rv_mleaf " ident : tactic
macro_rules
  | `(tactic| rv_mleaf $hs) => `(tactic| (
      simp -failIfUnchanged only [*, ↓reduceIte, Bool.false_eq_true, Option.map_some,
        Option.map_none] at $hs:ident
      first
        | (simp only [Option.some.injEq] at $hs:ident; subst $hs:ident; rfl)
        | (split at $hs:ident
           · simp only [Option.map_some, Option.some.injEq] at $hs:ident; subst $hs:ident; rfl
           · simp at $hs:ident)))

/-- The forward direction of a load or store from the hypothesis `h` of the evaluated formula:
it fixes the declared values, splits the forks and the conditions, and closes each outcome with
`rv_mnorm` and the lemmas in brackets and `rv_mleaf`. -/
syntax "rv_mcases " ident ppSpace ident " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| rv_mcases $h $hs [$xs,*]) => `(tactic| repeat' (first
      | (guard_hyp $h : @Eq Outcome _ _
         subst $h:ident
         subst_vars
         rv_mnorm [$xs,*] at *
         all_goals rv_mleaf $hs)
      | (guard_hyp $h : And _ _; obtain ⟨_, $h:ident⟩ := $h:ident)
      | (guard_hyp $h : Or _ _; rcases $h:ident with $h:ident | $h:ident)
      | (guard_hyp $h : Exists _; obtain ⟨_, $h:ident⟩ := $h:ident)
      | (rw [ite_or] at $h:ident)
      | (guard_hyp $h : False; exact False.elim $h)))

/-- The existence of an outcome of a load or store, after `rv_mnorm`: it splits the conjunctions
and the forks, proves the arithmetic with `omega`, and closes each outcome with `rv_mleaf`. -/
syntax "rv_mtree " ident : tactic
macro_rules
  | `(tactic| rv_mtree $hs) => `(tactic| repeat' (first
      | exact True.intro
      | (refine ⟨?_, ?_⟩)
      | split
      | omega
      | rv_mleaf $hs))

/-- Proves `Agrees` for the footprint `F` of a load or store whose base register is fixed, with
the premise `ha` on its address `addr`, the state `st`, and `haddr`, the equation of `addr`'s
`toNat` with the trace's sum: the forward direction and the existence of an outcome from one
evaluation into an equivalence (`both_of_iff`).  The trace declares the values of x7 to x1 that its
reset constraint names, and the existence takes the registers' values for them.  A base register
for which the premise has no address, such as x0 with the MMIO window, ends the case at once.  The
first list of lemmas unfolds the fields; the second states the trace's address as `addr`. -/
syntax "rv_mem " ident ppSpace ident ppSpace term:max ppSpace term:max ppSpace term:max
  " [" Lean.Parser.Tactic.simpLemma,* "]" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| rv_mem $F $ha $st $addr $haddr [$fs,*] [$ns,*]) => `(tactic| (
      refine ⟨by decide, by decide, decode_word ?_, fun σ hσ s' hs => ?_⟩
      · simp only [LeanExe.A64.Isla.Opcode.word, LeanExe.A64.Isla.Opcode.wordFrom, encodeNat,
          rType, iType, bType, List.lookup, String.reduceBEq, Option.getD, Nat.reducePow,
          Nat.reduceMul, Nat.reduceAdd, $fs,*]
        omega
      rv_reads [$F:ident, sys_get, sys] at hσ
      simp only [exec, loadWord, storeWord] at hs
      simp (disch := decide) only [x_mk, x_mk0, Nat.reduceAdd, Nat.reduceSub, UInt32.zero_add]
        at $ha:ident hs
      have hsum := $haddr
      have hA := UInt32.toNat_lt $addr
      have hN := $ha
      simp only [← UInt32.toNat_inj, UInt32.le_iff_toNat_le, UInt32.toNat_mod, UInt32.reduceToNat,
        UInt32.toNat_zero] at hN
      simp only [($ha).1, ne_eq, not_true_eq_false, ↓reduceIte] at hs
      first
        | (exfalso; omega)
        | (
            refine ⟨σ.set "nextPC" (.bits 32 (((State.pc $st).toNat + 4) % 4294967296)), ?_⟩
            rw [← and_assoc]
            refine ⟨?_, by rv_frame⟩
            apply both_of_iff
            · intro o
              rv_eval $F [hσ, pmaRegions, pmaRegion, pmaAttributes, Bool.and_eq_true, hN,
                toNat_mod32, imm_mod32, $fs,*, $ns,*]
              exact Iff.rfl
            · intro o h
              clear hσ
              rv_mcases h hs [$ns,*]
            · refine ⟨(regIdx $st 6).toNat, UInt32.toNat_lt _, (regIdx $st 5).toNat,
                UInt32.toNat_lt _, (regIdx $st 4).toNat, UInt32.toNat_lt _, (regIdx $st 3).toNat,
                UInt32.toNat_lt _, (regIdx $st 2).toNat, UInt32.toNat_lt _, (regIdx $st 1).toNat,
                UInt32.toNat_lt _, (regIdx $st 0).toNat, UInt32.toNat_lt _, ?_⟩
              rv_mnorm [ex_lt_ite, ex_lt_eq', or_ite_not, or_ite, exists_const, $ns,*]
              rv_mtree hs)))

end LeanExe.RV32.Isla
