module

public import Library.Numerics.Float64.Hypot.HypotCore
public import LeanExe.ProofKit.F64ExactProduct
public import LeanExe.ProofKit.F64UpperWord
public import LeanExe.ProofKit.F64RelativeSteps
public import LeanExe.ProofKit.F64FullStep
public import LeanExe.ProofKit.F64WithinSelf
public import LeanExe.ProofKit.F64PositiveSpacing
public import LeanExe.ProofKit.F64Exact
public import Library.Numerics.Arithmetic.Fma.FmaDecode

@[expose] public section

/-!
The constants of `Hypot.hypot` and the exact scalings by powers of two.  A product of a finite
word by a power of two is exact when its exponent stays in range (`mul_pow2`, from
`F64ExactProduct.mul_exact_scaled`), which covers the scaling of `a` and `b` by `2 ^ ∓600` and
by 1, the scaling back of a result by 1 or `2 ^ -600` when it stays normal, and the test
`b · 2 ^ 27 ≤ a` for `b` below `2 ^ 994`.  `corr a b` is the corrected square root
`h - r / (2 h)` of `hypotCore` before the scaling back, and `hypotCore_cases` states
`hypotCore a b` as `corr (a s) (b s) t` for the scale `s` and its inverse `t` of each case.
-/

namespace Library.Numerics.Float64.Hypot.HypotScale

open CodeLib.IEEE64 LeanExe.ProofKit F64Approx Library.Numerics.Arithmetic
  Library.Numerics.Arithmetic.Fma.FmaDecode

set_option exponentiation.threshold 4096

/-- `h - r / (2 h)` of `hypotCore` at the scaled operands. -/
def corr (a1 b1 : Float) : Float :=
  let h := (Fma.fma a1 a1 (b1 * b1)).sqrt
  let hsq := h * h
  let asq := a1 * a1
  let r := (Fma.fma (-b1) b1 (hsq - asq) + Fma.fma h h (-hsq)) - Fma.fma a1 a1 (-asq)
  h - r / (2.0 * h)

theorem word_value (w : UInt64) (q : ℚ) (h : PolyBound.ratOfWord w = q) : value w = q := by
  rw [← PolyBound.ratOfWord_cast, h]

theorem ofBits_word (w : UInt64) (h : Wasm.IEEE64.isNaN w = false) : (Float.ofBits w).toBits = w := by
  rw [F64Bits.toBits_ofBits, h]; rfl

/-- The word of `2 ^ (e - 1023)` for a biased exponent `e` from 1 to 2046: finite, of magnitude
`2 ^ (e + 51)` units, and of value `2 ^ (e + 51) / 2 ^ 1074`. -/
theorem pow_word (e : ℕ) (he1 : 1 ≤ e) (he2 : e ≤ 2046) :
    Finite (UInt64.ofNat (e * 2 ^ 52)) ∧
      Wasm.IEEE64.scaledMagnitude (UInt64.ofNat (e * 2 ^ 52)) = 1 * 2 ^ (e + 51) ∧
      Wasm.IEEE64.isNaN (UInt64.ofNat (e * 2 ^ 52)) = false ∧
      Wasm.IEEE64.sign (UInt64.ofNat (e * 2 ^ 52)) = false ∧
      value (UInt64.ofNat (e * 2 ^ 52)) = (2 : ℝ) ^ (e + 51) / 2 ^ 1074 := by
  have hn : e * 2 ^ 52 < 2 ^ 63 := by omega
  have hw : (UInt64.ofNat (e * 2 ^ 52)).toNat = e * 2 ^ 52 :=
    UInt64.toNat_ofNat_of_lt' (hn.trans (by norm_num))
  have hE : Wasm.IEEE64.exponent (UInt64.ofNat (e * 2 ^ 52)) = e := by
    unfold Wasm.IEEE64.exponent; rw [hw]; omega
  have hF : Wasm.IEEE64.fraction (UInt64.ofNat (e * 2 ^ 52)) = 0 := by
    unfold Wasm.IEEE64.fraction; rw [hw]; omega
  have hfin : Finite (UInt64.ofNat (e * 2 ^ 52)) := by
    unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite; rw [hE]; simp; omega
  refine ⟨hfin, ?_, ?_, ?_, F64PositiveSpacing.boundary_value e he1 (by omega)⟩
  · unfold Wasm.IEEE64.scaledMagnitude
    rw [hE, hF, ite_eq_right (by simp; omega), Nat.add_zero, one_mul,
      show e + 51 = 52 + (e - 1) by omega, pow_add]
  · unfold Wasm.IEEE64.isNaN; rw [hE, hF]; simp
  · unfold Wasm.IEEE64.sign; rw [hw]; simp; omega

/-- A product by the word of a power of two is exact while the exponent stays in range. -/
theorem mul_pow2 (x : Float) (e : ℕ) (he1 : 1 ≤ e) (he2 : e ≤ 2046) (hx : Finite x.toBits)
    (h1 : 1074 ≤ (mexp x.toBits - 1) + (e + 51))
    (h2 : (mexp x.toBits - 1) + (e + 51) ≤ 1074 + 2043) :
    Finite (x * Float.ofBits (UInt64.ofNat (e * 2 ^ 52))).toBits ∧
      value (x * Float.ofBits (UInt64.ofNat (e * 2 ^ 52))).toBits =
        value x.toBits * ((2 : ℝ) ^ (e + 51) / 2 ^ 1074) := by
  obtain ⟨hwf, hwm, hwn, -, hwv⟩ := pow_word e he1 he2
  rw [F64Bits.toBits_mul, ofBits_word _ hwn]
  obtain ⟨hf, hv, -, -⟩ := F64ExactProduct.mul_exact_scaled x.toBits _ hx hwf (msig x.toBits) 1
    (mexp x.toBits - 1) (e + 51) (magnitude_msig x.toBits) hwm
    (by have := msig_lt x.toBits; omega) h1 h2
  exact ⟨hf, by rw [hv, hwv]⟩

theorem c27 : Float.ofBits 0x41A0000000000000 = Float.ofBits (UInt64.ofNat (1050 * 2 ^ 52)) := rfl
theorem c499 : Float.ofBits 0x5F20000000000000 = Float.ofBits (UInt64.ofNat (1522 * 2 ^ 52)) := rfl
theorem cm500 : Float.ofBits 0x20B0000000000000 = Float.ofBits (UInt64.ofNat (523 * 2 ^ 52)) := rfl
theorem c600 : Float.ofBits 0x6570000000000000 = Float.ofBits (UInt64.ofNat (1623 * 2 ^ 52)) := rfl
theorem cm600 : Float.ofBits 0x1A70000000000000 = Float.ofBits (UInt64.ofNat (423 * 2 ^ 52)) := rfl
theorem cone : (1.0 : Float) = Float.ofBits (UInt64.ofNat (1023 * 2 ^ 52)) := by
  conv_lhs => rw [← F64Bits.ofBits_toBits (1.0 : Float)]
  congr 1

/-- The value of the word of `2 ^ k` as a real power. -/
theorem pow_value (e : ℕ) (he1 : 1 ≤ e) (he2 : e ≤ 2046) :
    value (Float.ofBits (UInt64.ofNat (e * 2 ^ 52))).toBits = (2 : ℝ) ^ (e + 51) / 2 ^ 1074 := by
  obtain ⟨-, -, hwn, -, hwv⟩ := pow_word e he1 he2
  rw [ofBits_word _ hwn, hwv]

theorem pow_finite (e : ℕ) (he1 : 1 ≤ e) (he2 : e ≤ 2046) :
    Finite (Float.ofBits (UInt64.ofNat (e * 2 ^ 52))).toBits := by
  obtain ⟨hf, -, hwn, -, -⟩ := pow_word e he1 he2
  rw [ofBits_word _ hwn]; exact hf

/-- `hypotCore a b` in its three cases. -/
theorem hypotCore_cases (a b : Float) :
    (a > Float.ofBits 0x5F20000000000000 →
      hypotCore a b = corr (a * Float.ofBits 0x1A70000000000000) (b * Float.ofBits 0x1A70000000000000) *
        Float.ofBits 0x6570000000000000) ∧
    (¬ a > Float.ofBits 0x5F20000000000000 → b < Float.ofBits 0x20B0000000000000 →
      hypotCore a b = corr (a * Float.ofBits 0x6570000000000000) (b * Float.ofBits 0x6570000000000000) *
        Float.ofBits 0x1A70000000000000) ∧
    (¬ a > Float.ofBits 0x5F20000000000000 → ¬ b < Float.ofBits 0x20B0000000000000 →
      hypotCore a b = corr (a * 1.0) (b * 1.0) * 1.0) := by
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · simp only [hypotCore, corr, h, decide_true, ite_true]
  · simp only [hypotCore, corr, h1, h2, decide_true, decide_false, Bool.false_eq_true, ite_true,
      ite_false]
  · simp only [hypotCore, corr, h1, h2, decide_false, Bool.false_eq_true, ite_false]

end Library.Numerics.Float64.Hypot.HypotScale
