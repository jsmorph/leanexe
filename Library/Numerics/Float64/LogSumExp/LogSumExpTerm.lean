module

public import Library.Numerics.Float64.LogSumExp.StepError
public import LeanExe.ProofKit.F64TopTwoSum
public import LeanExe.ProofKit.F64Saturate

@[expose] public section

/-!
The terms of `logsumexp`.  For finite `x ≤ m`, `exp (x - m)` lies within
`3 e ^ (x - m) / 2 ^ 53 + (3/8) / 2 ^ 53` of `e ^ (x - m)` (`term_bound`).  When
`x - m ≥ -1024`, the difference rounds with relative error `2 ^ -53`, and the error it causes in
the exponential is at most `|δ| e ^ -(1 - u) |δ| u ≤ 0.37 u` (`exp_shift`), since `a e ^ -a ≤ 1 / e`.
Below `-1024`, the rounded difference is at most `-512` or overflows to negative infinity, and the
term and `e ^ (x - m)` both lie below `2 ^ -510`.
-/

namespace Library.Numerics.Float64.LogSumExp.LogSumExpTerm

open CodeLib.IEEE64 LeanExe.ProofKit F64Approx StepError

set_option exponentiation.threshold 4096

/-- `a e ^ -a ≤ e ^ -1`. -/
theorem mul_exp_neg_le (a : ℝ) : a * Real.exp (-a) ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (a - 1)
  have h2 : a * Real.exp (-a) ≤ Real.exp (a - 1) * Real.exp (-a) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  rw [← Real.exp_add, show a - 1 + -a = -1 by ring] at h2
  exact h2

/-- `|e ^ x - e ^ y| ≤ e ^ max x y |x - y|`. -/
theorem exp_sub_le (x y : ℝ) (hyx : y ≤ x) : Real.exp x - Real.exp y ≤ Real.exp x * (x - y) := by
  have h := Real.add_one_le_exp (y - x)
  have h2 : Real.exp x * (y - x + 1) ≤ Real.exp x * Real.exp (y - x) :=
    mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
  rw [← Real.exp_add, show x + (y - x) = y by ring] at h2
  nlinarith

/-- The error of the exponential of a rounded difference `d` of `δ ≤ 0`. -/
theorem exp_shift (δ d : ℝ) (hδ : δ ≤ 0) (hd : |d - δ| ≤ -δ / 2 ^ 53) :
    Real.exp d ≤ 1 ∧ |Real.exp d - Real.exp δ| ≤ (37 / 100) / 2 ^ 53 := by
  have hu : (0 : ℝ) < 1 / 2 ^ 53 := by positivity
  have hdu : d ≤ δ * (1 - 1 / 2 ^ 53) := by
    have := (abs_le.mp hd).2; linarith
  have hd0 : d ≤ 0 := by nlinarith
  refine ⟨Real.exp_le_one_iff.mpr hd0, ?_⟩
  -- both lie at most at `δ (1 - u)`
  have hδu : δ ≤ δ * (1 - 1 / 2 ^ 53) := by nlinarith
  set M := δ * (1 - 1 / 2 ^ 53) with hM
  have hbound : |Real.exp d - Real.exp δ| ≤ Real.exp M * (-δ / 2 ^ 53) := by
    rcases le_total δ d with h | h
    · rw [abs_of_nonneg (by linarith [Real.exp_le_exp.mpr h])]
      have h1 := exp_sub_le d δ h
      have h2 : Real.exp d ≤ Real.exp M := Real.exp_le_exp.mpr hdu
      have h3 : d - δ ≤ -δ / 2 ^ 53 := le_trans (le_abs_self _) hd
      nlinarith [Real.exp_pos d, Real.exp_pos M]
    · rw [abs_of_nonpos (by linarith [Real.exp_le_exp.mpr h])]
      have h1 := exp_sub_le δ d h
      have h2 : Real.exp δ ≤ Real.exp M := Real.exp_le_exp.mpr hδu
      have h3 : δ - d ≤ -δ / 2 ^ 53 := by
        have := neg_abs_le (d - δ); linarith
      nlinarith [Real.exp_pos δ, Real.exp_pos M]
  refine hbound.trans ?_
  -- `e ^ M (-δ) = (a e ^ -a) / (1 - u)` with `a = -M`
  have ha := mul_exp_neg_le (-M)
  rw [neg_neg] at ha
  have he1 := Real.exp_neg_one_lt_d9
  have hδM : -δ = -M / (1 - 1 / 2 ^ 53) := by
    rw [hM]; field_simp
  rw [hδM]
  have hk : (0 : ℝ) < 1 - 1 / 2 ^ 53 := by norm_num
  rw [show Real.exp M * (-M / (1 - 1 / 2 ^ 53) / 2 ^ 53) =
      (-M * Real.exp M) / ((1 - 1 / 2 ^ 53) * 2 ^ 53) by ring]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (0.3678794412 : ℝ) * 2 ^ 53 ≤ 37 / 100 * ((1 - 1 / 2 ^ 53) * 2 ^ 53) := by norm_num
  nlinarith

theorem value_512 : value (UInt64.ofNat (1032 * 2 ^ 52)) = 512 := by
  rw [F64PositiveSpacing.boundary_value 1032 (by norm_num) (by norm_num)]
  norm_num

theorem finite_512 : Finite (UInt64.ofNat (1032 * 2 ^ 52)) := by
  unfold CodeLib.IEEE64.Finite; decide

/-- A sum of finite words whose exact value reaches the overflow threshold in magnitude rounds to
infinity. -/
theorem add_overflow (a b : UInt64) (ha : Finite a) (hb : Finite b)
    (hmax : 2 ^ 1024 - 2 ^ 970 ≤ |value a + value b|) :
    Wasm.IEEE64.add a b = Wasm.IEEE64.infinity (decide (value a + value b < 0)) := by
  set S := Wasm.IEEE64.scaledValue a + Wasm.IEEE64.scaledValue b with hSdef
  have hSv : value a + value b = (S : ℝ) / 2 ^ 1074 := by
    simp only [value, hSdef]
    push_cast
    ring
  have h2 : (0 : ℝ) < 2 ^ 1074 := by positivity
  have hcast : |(S : ℝ)| = (S.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    norm_num
  have hn : 2 ^ 2098 - 2 ^ 2044 ≤ S.natAbs := by
    rw [hSv, abs_div, abs_of_pos h2, le_div_iff₀ h2, hcast] at hmax
    have h1 : (2 ^ 2098 - 2 ^ 2044 : ℝ) ≤ (S.natAbs : ℝ) := by
      have : (2 ^ 1024 - 2 ^ 970 : ℝ) * 2 ^ 1074 = 2 ^ 2098 - 2 ^ 2044 := by norm_num
      linarith
    have h3 : ((2 ^ 2098 - 2 ^ 2044 : ℕ) : ℝ) = (2 ^ 2098 - 2 ^ 2044 : ℝ) := by
      rw [Nat.cast_sub (by norm_num)]; norm_num
    exact_mod_cast (h3 ▸ h1)
  have hS0 : S ≠ 0 := by
    intro h
    rw [h] at hn
    simp at hn
  have hne : (S == 0) = false := by simpa using hS0
  have heq : Wasm.IEEE64.add a b = Wasm.IEEE64.roundScaledMagnitude (decide (S < 0)) S.natAbs := by
    simp only [Wasm.IEEE64.add, not_nan_of_finite ha, not_nan_of_finite hb,
      not_infinite_of_finite ha, not_infinite_of_finite hb, Bool.or_false, Bool.false_eq_true,
      ite_false, ← hSdef, hne]
  rw [heq, F64Saturate.round_overflow _ _ hn]
  congr 1
  have : (S < 0) ↔ value a + value b < 0 := by
    rw [hSv, div_neg_iff]
    constructor
    · intro h; right; exact ⟨by exact_mod_cast h, h2⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · linarith
      · exact_mod_cast h
  simp only [this]

/-- The term `exp (x - m)` for finite `x ≤ m`. -/
theorem term_bound (x m : Float) (hx : Finite x.toBits) (hm : Finite m.toBits)
    (hxm : value x.toBits ≤ value m.toBits) :
    Finite (Exp.exp (x - m)).toBits ∧ 0 ≤ value (Exp.exp (x - m)).toBits ∧
      value (Exp.exp (x - m)).toBits ≤ 2 ∧
      |value (Exp.exp (x - m)).toBits - Real.exp (value x.toBits - value m.toBits)| ≤
        3 * Real.exp (value x.toBits - value m.toBits) / 2 ^ 53 + (3 / 8) / 2 ^ 53 := by
  set δ := value x.toBits - value m.toBits with hδ
  have hδ0 : δ ≤ 0 := by linarith
  have hEδ : 0 < Real.exp δ := Real.exp_pos _
  rcases le_or_gt (-1024) δ with hA | hB
  · have hd := fapprox_sub (approx_self x.toBits hx) (approx_self m.toBits hm) |δ|
      (by rw [hδ]; simp) (by rw [abs_of_nonpos hδ0]; linarith [(by norm_num : (1024 : ℝ) < 2 ^ 1023)])
    have hde : |value (x - m).toBits - δ| ≤ -δ / 2 ^ 53 := by
      have := hd.2; rw [abs_of_nonpos hδ0] at this; simpa using this
    obtain ⟨hle1, hclose⟩ := exp_shift δ _ hδ0 hde
    obtain ⟨hw, hlt⟩ := exp_within (x - m) hd.1
    obtain ⟨hf, he⟩ := within_one_error _ (Real.exp_pos _).le
      (by linarith [(by norm_num : (1 : ℝ) < 2 ^ 1023)]) _ hw
    have h0 := value_nonneg_of_lt _ hlt
    refine ⟨hf, h0, ?_, ?_⟩
    · have := (abs_le.mp he).2
      have : (1 : ℝ) / 2 ^ 1019 ≤ 1 / 2 := by norm_num
      nlinarith
    · have h1 := abs_sub_le (value (Exp.exp (x - m)).toBits) (Real.exp (value (x - m).toBits))
        (Real.exp δ)
      have h2 : Real.exp (value (x - m).toBits) ≤ Real.exp δ + 37 / 100 / 2 ^ 53 := by
        linarith [(abs_le.mp hclose).2]
      have h3 : 3 * Real.exp (value (x - m).toBits) / 2 ^ 53 ≤
          3 * Real.exp δ / 2 ^ 53 + 3 * (37 / 100 / 2 ^ 53) / 2 ^ 53 := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h4 : 3 * (37 / 100 / (2 : ℝ) ^ 53) / 2 ^ 53 + 1 / 2 ^ 1019 + 37 / 100 / 2 ^ 53 ≤
          3 / 8 / 2 ^ 53 := by norm_num
      linarith
  · -- `x - m < -1024`: the rounded difference lies at most at `-512` or overflows
    have hsmall : Real.exp δ ≤ 1 / 2 ^ 512 := by
      have h1 : Real.exp δ ≤ Real.exp (-1024) := Real.exp_le_exp.mpr hB.le
      have h2 : Real.exp (-1024) = (Real.exp (-2)) ^ 512 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h3 : Real.exp (-2) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have := Real.add_one_le_exp 2
        norm_num at this ⊢
        linarith
      have h4 : (Real.exp (-2)) ^ 512 ≤ (1 / 2) ^ 512 :=
        pow_le_pow_left₀ (Real.exp_pos _).le h3 512
      rw [h2] at h1
      have : ((1 : ℝ) / 2) ^ 512 = 1 / 2 ^ 512 := by norm_num
      linarith
    have hnm := F64Magnitude.negate_value m.toBits hm
    have hsub : (x - m).toBits = Wasm.IEEE64.add x.toBits (Wasm.IEEE64.negate m.toBits) := by
      rw [F64Bits.toBits_sub]; rfl
    have hsum : value x.toBits + value (Wasm.IEEE64.negate m.toBits) = δ := by
      rw [hnm.2, hδ]; ring
    have hτ : Finite (Exp.exp (x - m)).toBits ∧ 0 ≤ value (Exp.exp (x - m)).toBits ∧
        value (Exp.exp (x - m)).toBits ≤ 1 / 2 ^ 500 := by
      rcases lt_or_ge |δ| (2 ^ 1024 - 2 ^ 970) with hfin | hover
      · have hR := F64TopTwoSum.add_rounded_top x.toBits _ hx hnm.1 (by rw [hsum]; linarith)
          (by rw [hsum]; exact hfin)
        rw [← hsub, hsum] at hR
        obtain ⟨hdf, hds, -, hnear⟩ := hR
        have hsg := hds (by linarith)
        have hd0 : value (x - m).toBits ≤ 0 := by
          have hc : 2 ^ 63 ≤ (x - m).toBits.toNat := by
            simpa [Wasm.IEEE64.sign] using hsg
          exact (Log1p.Log1pTheorem.sign_value (x - m) hdf).1 hc
        have hn := hnear (UInt64.ofNat (1032 * 2 ^ 52))
        rw [value_512, abs_of_nonpos hd0, abs_of_neg (by linarith : δ < 0),
          show (|(512 : ℝ)|) = 512 by norm_num] at hn
        have hd512 : value (x - m).toBits ≤ -512 := by
          rw [abs_le] at hn
          have h1 := hn.1
          rw [abs_of_neg (by linarith : 512 - -δ < 0)] at h1
          linarith
        obtain ⟨hw, hlt⟩ := exp_within (x - m) hdf
        have hE : Real.exp (value (x - m).toBits) ≤ 1 / 2 ^ 512 := by
          have h1 : Real.exp (value (x - m).toBits) ≤ Real.exp (-512) := Real.exp_le_exp.mpr hd512
          have h2 : Real.exp (-512) = (Real.exp (-1)) ^ 512 := by
            rw [← Real.exp_nat_mul]; norm_num
          have h3 : Real.exp (-1) ≤ 1 / 2 := by
            have := Real.exp_neg_one_lt_d9; linarith
          have h4 : (Real.exp (-1)) ^ 512 ≤ (1 / 2) ^ 512 :=
            pow_le_pow_left₀ (Real.exp_pos _).le h3 512
          have : ((1 : ℝ) / 2) ^ 512 = 1 / 2 ^ 512 := by norm_num
          linarith
        obtain ⟨hf, he⟩ := within_one_error _ (Real.exp_pos _).le
          (by linarith [(by norm_num : (1 : ℝ) / 2 ^ 512 < 2 ^ 1023)]) _ hw
        refine ⟨hf, value_nonneg_of_lt _ hlt, ?_⟩
        have := (abs_le.mp he).2
        have : (1 : ℝ) / 2 ^ 512 + 3 * (1 / 2 ^ 512) / 2 ^ 53 + 1 / 2 ^ 1019 ≤ 1 / 2 ^ 500 := by
          norm_num
        have : 3 * Real.exp (value (x - m).toBits) / 2 ^ 53 ≤ 3 * (1 / 2 ^ 512) / 2 ^ 53 := by
          apply div_le_div_of_nonneg_right _ (by positivity); linarith
        linarith
      · have hov := add_overflow x.toBits _ hx hnm.1 (by rw [hsum]; exact hover)
        rw [hsum, decide_eq_true (by linarith : δ < 0)] at hov
        have hbits : (x - m).toBits = 0xFFF0000000000000 := by rw [hsub, hov]; decide
        have h0 : Exp.exp (x - m) = 0.0 := exp_neg_inf _ _ hbits
        rw [h0, zero_bits, F64Magnitude.value_zero]
        exact ⟨zero_finite, le_rfl, by positivity⟩
    obtain ⟨hf, h0, h1⟩ := hτ
    refine ⟨hf, h0, by linarith [(by norm_num : (1 : ℝ) / 2 ^ 500 ≤ 2)], ?_⟩
    have h2 := abs_sub (value (Exp.exp (x - m)).toBits) (Real.exp δ)
    rw [abs_of_nonneg h0, abs_of_pos hEδ] at h2
    have : (1 : ℝ) / 2 ^ 500 + 1 / 2 ^ 512 ≤ 3 / 8 / 2 ^ 53 := by norm_num
    have : 0 ≤ 3 * Real.exp δ / 2 ^ 53 := by positivity
    linarith

end Library.Numerics.Float64.LogSumExp.LogSumExpTerm
