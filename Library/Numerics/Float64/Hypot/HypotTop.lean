module

public import Library.Numerics.Float64.Hypot.Program
public import Library.Numerics.Arithmetic.Fma.FmaDecode

@[expose] public section

/-!
`belowTop a b` decides `a² + b² < (2 ^ 1024 - 2 ^ 970)²` exactly for positive `a` of biased
exponent 2046 and positive normal `b`.  With the significands `A` and `B` of `a` and `b` and the
biased exponent `E` of `b`, the program tests `4 A² < (2 ^ 54 - 1)²` and then compares
`B² · 2 ^ (2 E - 4090)`, or the floor of `B² / 2 ^ (4090 - 2 E)`, with the difference;
`belowTop_nat` shows that the test is `4 A² · 2 ^ 4090 + B² · 2 ^ (2 E) < (2 ^ 54 - 1)² · 2 ^ 4090`
for all words, and `belowTop_iff` multiplies both sides by `2 ^ -2150`.
-/

namespace Library.Numerics.Float64.Hypot.HypotTop

open CodeLib.IEEE64 Library.Numerics.Arithmetic Library.Numerics.Arithmetic.Fma.FmaWords
  Library.Numerics.Arithmetic.Fma.FmaDecode

set_option exponentiation.threshold 4096

/-- The test of `belowTop` on the significands and the exponent field of `b`. -/
theorem belowTop_nat (a b : Float) :
    belowTop a b = decide (4 * (msig a.toBits * msig a.toBits) * 2 ^ 4090 +
      msig b.toBits * msig b.toBits * 2 ^ (2 * Wasm.IEEE64.exponent b.toBits) <
        (2 ^ 54 - 1) ^ 2 * 2 ^ 4090) := by
  have hma := msig_bits a.toBits
  have hmb := msig_bits b.toBits
  have heb := exponent_bits b.toBits
  have hla := msig_lt a.toBits
  have hlb := msig_lt b.toBits
  have hel := exponent_lt b.toBits
  dsimp only [belowTop]
  generalize (if (a.toBits >>> 52) &&& 0x7FF == 0 then a.toBits &&& 0xFFFFFFFFFFFFF
      else (a.toBits &&& 0xFFFFFFFFFFFFF) ||| 0x10000000000000) = ma at hma ⊢
  generalize (if (b.toBits >>> 52) &&& 0x7FF == 0 then b.toBits &&& 0xFFFFFFFFFFFFF
      else (b.toBits &&& 0xFFFFFFFFFFFFF) ||| 0x10000000000000) = mb at hmb ⊢
  generalize (b.toBits >>> 52) &&& 0x7FF = eb at heb ⊢
  generalize msig a.toBits = A at *
  generalize msig b.toBits = B at *
  generalize Wasm.IEEE64.exponent b.toBits = E at *
  have hsa := mul128_spec ma ma (by omega) (by omega)
  rw [hma] at hsa
  generalize Fma.mul128 ma ma = sa at hsa ⊢
  have hAA : A * A < 2 ^ 106 := by
    calc A * A < 2 ^ 53 * 2 ^ 53 := Nat.mul_lt_mul'' hla hla
      _ = 2 ^ 106 := by norm_num
  have hBB : B * B < 2 ^ 106 := by
    calc B * B < 2 ^ 53 * 2 ^ 53 := Nat.mul_lt_mul'' hlb hlb
      _ = 2 ^ 106 := by norm_num
  have hfa := shl128_spec sa.1 sa.2 2 (by decide) (by
    rw [hsa]; simp only [UInt64.reduceToNat, Nat.reducePow] at *; omega)
  rw [hsa] at hfa
  generalize Fma.shl128 sa.1 sa.2 2 = fa at hfa ⊢
  have hsb := mul128_spec mb mb (by omega) (by omega)
  rw [hmb] at hsb
  generalize Fma.mul128 mb mb = sb at hsb ⊢
  have hN : pair 0xFFFFFFFFFFF 0xFF80000000000001 = (2 ^ 54 - 1) ^ 2 := by decide
  have hP : 0 < (2 : ℕ) ^ 4090 := by positivity
  simp only [UInt64.reduceToNat] at hfa
  rw [lt128_spec, hfa, hN]
  by_cases hX : A * A * 2 ^ 2 < (2 ^ 54 - 1) ^ 2
  · rw [decide_eq_true hX, ite_eq_left rfl]
    have hd := sub128_spec 0xFFFFFFFFFFF 0xFF80000000000001 fa.1 fa.2 (by rw [hfa, hN]; omega)
    rw [hfa, hN] at hd
    generalize Fma.sub128 0xFFFFFFFFFFF 0xFF80000000000001 fa.1 fa.2 = d at hd ⊢
    by_cases hE : eb ≥ 2045
    · rw [ite_eq_left hE]
      have hE' : 2045 ≤ E := by rw [← heb]; exact UInt64.le_iff_toNat_le.mp hE
      have hs : (2 * eb - 4090).toNat = 2 * E - 4090 := by
        rw [UInt64.toNat_sub, UInt64.toNat_mul, heb]
        simp only [UInt64.reduceToNat, Nat.reducePow]
        omega
      have hpow : (2 : ℕ) ^ (2 * E) = 2 ^ (2 * E - 4090) * 2 ^ 4090 := by
        rw [← pow_add]; congr 1; omega
      have hQ : 2 ^ (2 * E - 4090) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hv := shl128_spec sb.1 sb.2 (2 * eb - 4090) (by rw [hs]; omega) (by
        rw [hs, hsb]
        calc B * B * 2 ^ (2 * E - 4090) < 2 ^ 106 * 2 ^ 4 :=
              Nat.mul_lt_mul_of_lt_of_le hBB hQ (by positivity)
          _ < 2 ^ 128 := by norm_num)
      rw [hs, hsb] at hv
      rw [lt128_spec, hv, hd, hpow]
      apply decide_eq_decide.mpr
      rw [show 4 * (A * A) * 2 ^ 4090 + B * B * (2 ^ (2 * E - 4090) * 2 ^ 4090) =
        (A * A * 2 ^ 2 + B * B * 2 ^ (2 * E - 4090)) * 2 ^ 4090 by ring,
        Nat.mul_lt_mul_right hP]
      omega
    · rw [ite_eq_right hE]
      have hE' : E < 2045 := by
        rw [← heb]; exact Nat.lt_of_not_le fun h => hE (UInt64.le_iff_toNat_le.mpr h)
      have hk : (4090 - 2 * eb).toNat = 4090 - 2 * E := by
        rw [UInt64.toNat_sub, UInt64.toNat_mul, heb]
        simp only [UInt64.reduceToNat, Nat.reducePow]
        omega
      have hq := shr128_spec sb.1 sb.2 (4090 - 2 * eb)
      rw [hk, hsb] at hq
      rw [lt128_spec, hq, hd]
      apply decide_eq_decide.mpr
      have hpow : 2 ^ (2 * E) * 2 ^ (4090 - 2 * E) = (2 : ℕ) ^ 4090 := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have hK : 0 < (2 : ℕ) ^ (4090 - 2 * E) := by positivity
      have hR : 0 < (2 : ℕ) ^ (2 * E) := by positivity
      rw [Nat.div_lt_iff_lt_mul hK, ← hpow,
        show 4 * (A * A) * (2 ^ (2 * E) * 2 ^ (4090 - 2 * E)) + B * B * 2 ^ (2 * E) =
          (4 * (A * A) * 2 ^ (4090 - 2 * E) + B * B) * 2 ^ (2 * E) by ring,
        show (2 ^ 54 - 1) ^ 2 * (2 ^ (2 * E) * 2 ^ (4090 - 2 * E)) =
          (2 ^ 54 - 1) ^ 2 * 2 ^ (4090 - 2 * E) * 2 ^ (2 * E) by ring,
        Nat.mul_lt_mul_right hR, Nat.sub_mul]
      have hle : 4 * (A * A) * 2 ^ (4090 - 2 * E) ≤ (2 ^ 54 - 1) ^ 2 * 2 ^ (4090 - 2 * E) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [show A * A * 2 ^ 2 = 4 * (A * A) by ring]
      omega
  · rw [decide_eq_false hX, ite_eq_right (by decide)]
    symm
    rw [decide_eq_false_iff_not, not_lt]
    exact Nat.le_add_right_of_le (Nat.mul_le_mul_right _ (by omega))

/-- For positive `a` of biased exponent 2046 and positive normal `b`, `belowTop a b` decides
`a² + b² < (2 ^ 1024 - 2 ^ 970)²`. -/
theorem belowTop_iff (a b : Float) (hea : Wasm.IEEE64.exponent a.toBits = 2046)
    (heb : 1 ≤ Wasm.IEEE64.exponent b.toBits) (hsa : Wasm.IEEE64.sign a.toBits = false)
    (hsb : Wasm.IEEE64.sign b.toBits = false) :
    belowTop a b = true ↔
      value a.toBits ^ 2 + value b.toBits ^ 2 < ((2 : ℝ) ^ 1024 - 2 ^ 970) ^ 2 := by
  rw [belowTop_nat, decide_eq_true_iff]
  have hma : mexp a.toBits = 2046 := by unfold mexp; rw [hea]; rfl
  have hmb : mexp b.toBits = Wasm.IEEE64.exponent b.toBits := by
    unfold mexp; rw [ite_eq_right (by omega)]
  have hA : value a.toBits = (msig a.toBits : ℝ) * 2 ^ 971 := by
    rw [value_units, hsa, hma]
    push_cast
    rw [div_eq_iff (by positivity)]
    ring
  have hB : value b.toBits =
      (msig b.toBits : ℝ) * 2 ^ Wasm.IEEE64.exponent b.toBits / 2 ^ 1075 := by
    rw [value_units, hsb, hmb]
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  generalize msig a.toBits = A at *
  generalize msig b.toBits = B at *
  generalize Wasm.IEEE64.exponent b.toBits = E at *
  have hl : value a.toBits ^ 2 + value b.toBits ^ 2 =
      ((4 * (A * A) * 2 ^ 4090 + B * B * 2 ^ (2 * E) : ℕ) : ℝ) / 2 ^ 2150 := by
    rw [hA, hB, eq_div_iff (by positivity)]
    push_cast
    field_simp
    ring
  have hr : ((2 : ℝ) ^ 1024 - 2 ^ 970) ^ 2 = (((2 ^ 54 - 1) ^ 2 * 2 ^ 4090 : ℕ) : ℝ) / 2 ^ 2150 := by
    norm_num
  rw [hl, hr, div_lt_div_iff_of_pos_right (by positivity), Nat.cast_lt]

#print axioms belowTop_iff

end Library.Numerics.Float64.Hypot.HypotTop
