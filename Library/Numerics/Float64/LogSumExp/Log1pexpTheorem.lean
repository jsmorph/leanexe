module

public import Library.Numerics.Float64.LogSumExp.LogisticTheorem
public import Library.Numerics.Float64.Log1p.Log1pTheorem
public import LeanExe.ProofKit.F64TopTwoSum

@[expose] public section

/-!
Accuracy of `log1pexp`.  With `t = e ^ -|x|`, the program's `e` lies within `3 t / 2 ^ 53` of `t`,
and `log1p e` within one step of `log (1 + e)`.  For `t ≥ 2 ^ -60` the two errors compose to
`6 1/16` units of roundoff relative to `log (1 + t)` (`log1p_stage`), since `log (1 + t) ≥
t / (1 + t)` bounds the propagated error of `e`.  For `x ≤ 0` that is the result, within six steps.
For `x > 0` the result `x + log1p e` adds the rounding of the sum, and the error of the logarithm
weighs at most fully against `x + log (1 + t)`, which gives seven steps.  For `t < 2 ^ -60`,
`log1p e` returns `e` (`StepError.log1p_tiny`): for `x ≤ 0`, `e` lies within two steps of
`log (1 + t)`, and for `x > 0` the sum's nearest rounding is no farther from `x + e` than `x` is.
-/

namespace Library.Numerics.Float64.LogSumExp.Log1pexpTheorem

open CodeLib.IEEE64 LeanExe.ProofKit F64Approx StepError LogisticTheorem Spec

set_option exponentiation.threshold 4096

theorem log1pexp_eq (x : Float) : log1pexp x =
    if x ≤ 0.0 then Log1p.log1p (Exp.exp (-x.abs)) else x + Log1p.log1p (Exp.exp (-x.abs)) := rfl

/-- `t / (1 + t) ≤ log (1 + t)`. -/
theorem log_lower (t : ℝ) (ht : 0 ≤ t) : t / (1 + t) ≤ Real.log (1 + t) := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 + t) by positivity)
  rw [one_div, Real.log_inv] at h
  have : (1 + t)⁻¹ - 1 = -(t / (1 + t)) := by field_simp; ring
  linarith

/-- `|log (1 + e) - log (1 + t)| ≤ |e - t| / (1 + t - |e - t|)`. -/
theorem log_close (t e : ℝ) (ht : 0 ≤ t) (he : 0 ≤ e) (hd : |e - t| < 1) :
    |Real.log (1 + e) - Real.log (1 + t)| ≤ |e - t| / (1 + t - |e - t|) := by
  have hm : 0 < 1 + t - |e - t| := by linarith
  have he' : 1 + t - |e - t| ≤ 1 + e := by linarith [neg_abs_le (e - t)]
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 + e) / (1 + t) by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (1 + t) / (1 + e) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h1 h2
  have h3 : (1 + e) / (1 + t) - 1 = (e - t) / (1 + t) := by field_simp; ring
  have h4 : (1 + t) / (1 + e) - 1 = (t - e) / (1 + e) := by field_simp; ring
  rw [h3] at h1
  rw [h4] at h2
  have h5 : (e - t) / (1 + t) ≤ |e - t| / (1 + t - |e - t|) := by
    calc (e - t) / (1 + t) ≤ |e - t| / (1 + t) :=
          div_le_div_of_nonneg_right (le_abs_self _) (by linarith)
      _ ≤ |e - t| / (1 + t - |e - t|) :=
          div_le_div_of_nonneg_left (abs_nonneg _) hm (by linarith [abs_nonneg (e - t)])
  have h6 : (t - e) / (1 + e) ≤ |e - t| / (1 + t - |e - t|) := by
    calc (t - e) / (1 + e) ≤ |e - t| / (1 + e) := by
          apply div_le_div_of_nonneg_right _ (by linarith)
          rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ |e - t| / (1 + t - |e - t|) := div_le_div_of_nonneg_left (abs_nonneg _) hm he'
  rw [abs_le]
  constructor <;> linarith

/-- The error of `log1p e` against `log (1 + t)` for `2 ^ -60 ≤ t ≤ 1`. -/
theorem log1p_stage (t e l : ℝ) (ht0 : 1 / 2 ^ 60 ≤ t) (ht1 : t ≤ 1) (he0 : 0 ≤ e)
    (he : |e - t| ≤ 3 * t / 2 ^ 53 + 1 / 2 ^ 1019)
    (hl : |l - Real.log (1 + e)| ≤ 3 * Real.log (1 + e) / 2 ^ 53 + 1 / 2 ^ 1019) :
    |l - Real.log (1 + t)| ≤ (6 + 1 / 16) * (1 / 2 ^ 53) * |Real.log (1 + t)| := by
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht0
  set L := Real.log (1 + t) with hL
  set Y := Real.log (1 + e) with hY
  have hLl : t / 2 ≤ L := by
    have := log_lower t ht'.le
    have : t / 2 ≤ t / (1 + t) := div_le_div_of_nonneg_left ht'.le (by linarith) (by linarith)
    linarith
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hLl
  have hLt : t ≤ (1 + t) * L := by
    have := log_lower t ht'.le
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  set D := |e - t| with hD
  have hDb : D ≤ 4 / 2 ^ 53 := by
    have : 3 * t / 2 ^ 53 ≤ 3 / 2 ^ 53 := by
      rw [div_le_div_iff_of_pos_right (by positivity)]; linarith
    have : (1 : ℝ) / 2 ^ 1019 ≤ 1 / 2 ^ 53 := by norm_num
    linarith
  have hD0 : 0 ≤ D := abs_nonneg _
  -- the propagated error of `e`
  have hA : |Y - L| ≤ (3 * (1 / 2 ^ 53) + 1 / 2 ^ 100) * |L| := by
    rw [abs_of_pos hL0]
    have h1 := log_close t e ht'.le he0 (by linarith [(by norm_num : (4 : ℝ) / 2 ^ 53 < 1)])
    refine h1.trans ?_
    rw [div_le_iff₀ (by linarith)]
    -- `(3 u t + slop) ≤ (3 u + 2 ^ -100) L (1 + t - D)` with `t ≤ (1 + t) L`
    have h2 : 3 * t / 2 ^ 53 ≤ 3 * (1 / 2 ^ 53) * ((1 + t) * L) := by
      have : 3 * t / 2 ^ 53 = 3 * (1 / 2 ^ 53) * t := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hLt (by norm_num)
    have h3 : 3 * (1 / 2 ^ 53) * (L * D) ≤ 3 * (1 / 2 ^ 53) * (L * (4 / 2 ^ 53)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDb hL0.le) (by norm_num)
    have h4 : 1 / 2 ^ 100 * (L * (1 / 2)) ≤ 1 / 2 ^ 100 * (L * (1 + t - D)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ hL0.le
      linarith [(by norm_num : (4 : ℝ) / 2 ^ 53 ≤ 1 / 2)]
    have h5 : (1 : ℝ) / 2 ^ 1019 ≤ 1 / 2 ^ 100 * (1 / 2 ^ 61 * (1 / 2)) - 12 / 2 ^ 106 * (1 / 2 ^ 61) := by
      norm_num
    have h6 : 1 / 2 ^ 61 ≤ L := by
      have : (1 : ℝ) / 2 ^ 61 = 1 / 2 ^ 60 / 2 := by norm_num
      linarith
    have h7 : 1 / 2 ^ 100 * (1 / 2 ^ 61 * (1 / 2)) - 12 / 2 ^ 106 * (1 / 2 ^ 61) ≤
        1 / 2 ^ 100 * (L * (1 / 2)) - 12 / 2 ^ 106 * L := by
      have : (0 : ℝ) ≤ 1 / 2 ^ 100 * (1 / 2) - 12 / 2 ^ 106 := by norm_num
      nlinarith
    have h8 : 3 * (1 / 2 ^ 53) * (L * (4 / 2 ^ 53)) = 12 / 2 ^ 106 * L := by ring
    nlinarith
  have hYl : L / 2 ≤ Y := by
    have := (abs_le.mp hA).1
    rw [abs_of_pos hL0] at this
    have : (3 * (1 / 2 ^ 53) + 1 / 2 ^ 100) * L ≤ L / 2 := by
      have : (3 * (1 / 2 ^ 53) + 1 / 2 ^ 100 : ℝ) ≤ 1 / 2 := by norm_num
      nlinarith
    linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hYl
  -- the step of `log1p`
  have hB : |l - Y| ≤ (3 * (1 / 2 ^ 53) + 1 / 2 ^ 900) * |Y| := by
    rw [abs_of_pos hY0]
    refine hl.trans ?_
    have h6 : 1 / 2 ^ 62 ≤ Y := by
      have : (1 : ℝ) / 2 ^ 62 = 1 / 2 ^ 60 / 2 / 2 := by norm_num
      linarith
    have h1 : (1 : ℝ) / 2 ^ 1019 ≤ 1 / 2 ^ 900 * (1 / 2 ^ 62) := by norm_num
    have h2 : 1 / 2 ^ 900 * (1 / 2 ^ 62) ≤ 1 / 2 ^ 900 * Y := mul_le_mul_of_nonneg_left h6 (by norm_num)
    have h3 : 3 * Y / 2 ^ 53 = 3 * (1 / 2 ^ 53) * Y := by ring
    nlinarith
  have h := rel_trans _ _ _ _ _ (by positivity) hB hA
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  norm_num

theorem largest_value : value (0x7FEFFFFFFFFFFFFF : UInt64) = (2 : ℝ) ^ 1024 - (2 : ℝ) ^ 971 := by
  have h : Wasm.IEEE64.scaledValue (0x7FEFFFFFFFFFFFFF : UInt64) =
      (2 : Int) ^ 2098 - (2 : Int) ^ 2045 := by decide +kernel
  rw [value, h]
  norm_num

/-- A finite float is at most the largest finite double. -/
theorem value_le_largest (x : UInt64) (hx : Finite x) : value x ≤ (2 : ℝ) ^ 1024 - 2 ^ 971 := by
  rcases Nat.lt_or_ge x.toNat (2 ^ 63) with h | h
  · rw [← largest_value]
    refine (F64PositiveOrder.value_le_iff h (by decide)).mpr ?_
    have := hx
    unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite Wasm.IEEE64.exponent at this
    simp only [bne_iff_ne, ne_eq] at this
    change x.toNat ≤ 0x7FEFFFFFFFFFFFFF
    omega
  · have hs : Wasm.IEEE64.sign x = true := by
      simp only [Wasm.IEEE64.sign, decide_eq_true_eq]; exact h
    have : value x ≤ 0 := by
      simp only [value, Wasm.IEEE64.scaledValue, hs, ite_true]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      push_cast
      linarith [(Nat.cast_nonneg (Wasm.IEEE64.scaledMagnitude x) : (0 : ℝ) ≤ _)]
    have : (0 : ℝ) ≤ 2 ^ 1024 - 2 ^ 971 := by norm_num
    linarith

/-- The pieces of the logarithm: `log1p e` against `log (1 + t)`, as a relative error for
`t ≥ 2 ^ -60` and as `e` itself below. -/
theorem log_part (x : Float) (hx : Finite x.toBits) :
    let e := Exp.exp (-x.abs)
    let t := Real.exp (-|value x.toBits|)
    let l := Log1p.log1p e
    0 < t ∧ t ≤ 1 ∧ Finite l.toBits ∧
      (1 / 2 ^ 60 ≤ t →
        |value l.toBits - Real.log (1 + t)| ≤ (6 + 1 / 16) * (1 / 2 ^ 53) * |Real.log (1 + t)|) ∧
      (t < 1 / 2 ^ 60 → l = e ∧ F64SignedRounding.WithinSteps 1 t e.toBits ∧
        |value e.toBits - t| ≤ 3 * t / 2 ^ 53 + 1 / 2 ^ 1019 ∧ value e.toBits < 1 / 2 ^ 54) := by
  intro e t l
  obtain ⟨hw, hef, hlt, he0, hee, ht0, ht1, -, -⟩ := parts x hx
  have he2 : value e.toBits ≤ 2 := by
    have := (abs_le.mp hee).2
    have : (1 : ℝ) / 2 ^ 1019 ≤ 1 / 2 := by norm_num
    nlinarith
  have hlw := Log1p.Log1pTheorem.log1p_within_one e hef (by linarith)
  have hY0 : 0 ≤ Real.log (1 + value e.toBits) := Real.log_nonneg (by linarith)
  have hY2 : Real.log (1 + value e.toBits) < 2 ^ 1023 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + value e.toBits by linarith)
    linarith [(by norm_num : (3 : ℝ) < 2 ^ 1023)]
  obtain ⟨hlf, hle⟩ := within_one_error _ hY0 hY2 l.toBits hlw
  refine ⟨ht0, ht1, hlf, fun hbig => ?_, fun hsmall => ?_⟩
  · exact log1p_stage t (value e.toBits) (value l.toBits) hbig ht1 he0 hee hle
  · have he54 : value e.toBits < 1 / 2 ^ 54 := by
      have := (abs_le.mp hee).2
      have h1 : 3 * t / 2 ^ 53 ≤ 3 / 2 ^ 113 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : t * 2 ^ 113 ≤ 2 ^ 53 := by
          have := mul_le_mul_of_nonneg_right hsmall.le (by positivity : (0 : ℝ) ≤ 2 ^ 113)
          have h2 : (1 : ℝ) / 2 ^ 60 * 2 ^ 113 = 2 ^ 53 := by norm_num
          linarith
        nlinarith
      have h2 : (1 : ℝ) / 2 ^ 60 + 3 / 2 ^ 113 + 1 / 2 ^ 1019 < 1 / 2 ^ 54 := by norm_num
      linarith
    exact ⟨log1p_tiny e hef hlt he54, hw, hee, he54⟩

theorem log_one_add_exp (v : ℝ) :
    Real.log (1 + Real.exp v) = v + Real.log (1 + Real.exp (-v)) := by
  have h : 1 + Real.exp v = Real.exp v * (1 + Real.exp (-v)) := by
    rw [mul_add, ← Real.exp_add]; simp; ring
  rw [h, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]

/-- `log1pexp x` lies within six steps of `log (1 + e ^ x)` for finite `x ≤ 0`. -/
theorem log1pexp_within_nonpos (x : Float) (hx : Finite x.toBits) (h0 : value x.toBits ≤ 0) :
    F64SignedRounding.WithinSteps 6 (log1pexpReal (value x.toBits)) (log1pexp x).toBits := by
  obtain ⟨ht0, ht1, hlf, hbig, hsmall⟩ := log_part x hx
  have hle : x ≤ 0.0 := (le_zero_iff x hx).mpr h0
  rw [log1pexp_eq, ite_eq_left hle]
  have hav : -|value x.toBits| = value x.toBits := by rw [abs_of_nonpos h0]; ring
  set t := Real.exp (-|value x.toBits|) with htd
  have hyt : log1pexpReal (value x.toBits) = Real.log (1 + t) := by
    unfold log1pexpReal; rw [htd, hav]
  rw [hyt]
  have hL := log_lower t ht0.le
  have hL0 : 0 < Real.log (1 + t) := lt_of_lt_of_le (by positivity) hL
  have hLl : t / 2 ≤ Real.log (1 + t) := by
    have : t / 2 ≤ t / (1 + t) := div_le_div_of_nonneg_left ht0.le (by linarith) (by linarith)
    linarith
  rcases le_or_gt (1 / 2 ^ 60) t with hb | hs
  · have hy : (17 / 16) / (2 : ℝ) ^ 1022 ≤ |Real.log (1 + t)| := by
      rw [abs_of_pos hL0]
      have : (17 / 16) / (2 : ℝ) ^ 1022 ≤ 1 / 2 ^ 60 / 2 := by norm_num
      linarith
    exact F64RelativeSteps.within_steps_relative 6 (by norm_num) (by norm_num) _ _ hlf hy
      (by
        rw [show unitRoundoff64 = 1 / 2 ^ 53 from rfl]
        refine (hbig hb).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
        norm_num)
  · obtain ⟨hle', hw, -, -⟩ := hsmall hs
    rw [hle']
    have hnear := Log1p.Log1pTheoremTail.log_near_t t (by
      rw [abs_of_pos ht0]; linarith [(by norm_num : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2)])
    have hup : Real.log (1 + t) ≤ t := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + t by linarith); linarith
    have hd : t - Real.log (1 + t) ≤ 2 * t ^ 2 := by
      have := (abs_le.mp hnear).1; linarith
    refine within_mono 2 6 (by norm_num) _ _ (within_two_near t _ _ hw hL0.le hup
      (by linarith [(by norm_num : (1 : ℝ) < 2 ^ 1023)]) ?_ ?_)
    · have h1 : 2 * t ^ 2 ≤ 4 * t * Real.log (1 + t) := by nlinarith
      have h2 : 4 * t ≤ 1 / 2 ^ 54 := by
        have : (4 : ℝ) * (1 / 2 ^ 60) ≤ 1 / 2 ^ 54 := by norm_num
        linarith
      have h3 : 4 * t * Real.log (1 + t) ≤ 1 / 2 ^ 54 * Real.log (1 + t) :=
        mul_le_mul_of_nonneg_right h2 hL0.le
      have h4 : Real.log (1 + t) / 2 ^ 54 = 1 / 2 ^ 54 * Real.log (1 + t) := by ring
      linarith
    · intro hsm
      have h1 : t < 2 / 2 ^ 1022 := by linarith
      have h2 : 2 * t ^ 2 < 2 * (2 / 2 ^ 1022) ^ 2 := by nlinarith
      have h3 : 2 * ((2 : ℝ) / 2 ^ 1022) ^ 2 < 1 / 2 ^ 1074 := by norm_num
      linarith

/-- `log1pexp x` lies within seven steps of `log (1 + e ^ x)` for finite `x > 0`. -/
theorem log1pexp_within_pos (x : Float) (hx : Finite x.toBits) (h0 : 0 < value x.toBits) :
    F64SignedRounding.WithinSteps 7 (log1pexpReal (value x.toBits)) (log1pexp x).toBits := by
  obtain ⟨ht0, ht1, hlf, hbig, hsmall⟩ := log_part x hx
  have hle : ¬ x ≤ 0.0 := by rw [le_zero_iff x hx]; linarith
  rw [log1pexp_eq, ite_eq_right hle]
  set v := value x.toBits with hv
  have hav : -|v| = -v := by rw [abs_of_pos h0]
  set t := Real.exp (-|v|) with htd
  have htv : t = Real.exp (-v) := by rw [htd, hav]
  have hyt : log1pexpReal v = v + Real.log (1 + t) := by
    unfold log1pexpReal; rw [log_one_add_exp, htv]
  rw [hyt]
  set Lt := Real.log (1 + t) with hLt
  have hLt0 : 0 < Lt := Real.log_pos (by linarith)
  have hLt2 : (1 / 2 : ℝ) ≤ v + Lt := by
    have h1 : Real.log 2 ≤ Real.log (1 + Real.exp v) :=
      Real.log_le_log (by norm_num) (by linarith [Real.one_lt_exp_iff.mpr h0])
    have h2 := Real.log_two_gt_d9
    rw [log_one_add_exp, ← htv] at h1
    linarith
  have hy : (17 / 16) / (2 : ℝ) ^ 1022 ≤ |v + Lt| := by
    rw [abs_of_pos (by linarith)]
    have : (17 / 16) / (2 : ℝ) ^ 1022 ≤ 1 / 2 := by norm_num
    linarith
  set l := Log1p.log1p (Exp.exp (-x.abs)) with hl
  rcases le_or_gt (1 / 2 ^ 60) t with hb | hs
  · have hE := hbig hb
    rw [abs_of_pos hLt0] at hE
    -- `v < e ^ v = 1 / t ≤ 2 ^ 60`
    have hv60 : v ≤ 2 ^ 60 := by
      have h1 := Real.add_one_le_exp v
      have h2 : Real.exp v * t = 1 := by rw [htv, ← Real.exp_add]; simp
      have h3 : Real.exp v ≤ 2 ^ 60 := by
        by_contra hc
        push Not at hc
        have : 2 ^ 60 * (1 / 2 ^ 60) < Real.exp v * t :=
          mul_lt_mul hc hb (by positivity) (by positivity)
        norm_num at this
        linarith
      linarith
    have hLt1 : Lt ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + t by linarith); linarith
    have hl1 : |value l.toBits| ≤ 2 := by
      have := abs_sub_abs_le_abs_sub (value l.toBits) Lt
      rw [abs_of_pos hLt0] at this
      have : (6 + 1 / 16) * (1 / 2 ^ 53) * Lt ≤ 1 := by
        have : (6 + 1 / 16) * (1 / (2 : ℝ) ^ 53) ≤ 1 := by norm_num
        nlinarith
      linarith
    have hr := fapprox_add (approx_self x.toBits hx) (approx_self l.toBits hlf)
      |v + value l.toBits| (by rw [hv]; simp) (by
        have := abs_add_le v (value l.toBits)
        rw [abs_of_pos h0] at this
        linarith [(by norm_num : (2 : ℝ) ^ 60 + 2 < 2 ^ 1023)])
    have hre : |value (x + l).toBits - (v + value l.toBits)| ≤ |v + value l.toBits| / 2 ^ 53 := by
      have := hr.2; simpa using this
    refine F64RelativeSteps.within_steps_relative 7 (by norm_num) (by norm_num) _ _ hr.1 hy ?_
    rw [show unitRoundoff64 = 1 / 2 ^ 53 from rfl, abs_of_pos (by linarith : (0 : ℝ) < v + Lt)]
    have h1 : |v + value l.toBits| ≤ v + Lt + |value l.toBits - Lt| := by
      have := abs_add_le (v + Lt) (value l.toBits - Lt)
      rw [show v + Lt + (value l.toBits - Lt) = v + value l.toBits by ring,
        abs_of_pos (by linarith : (0 : ℝ) < v + Lt)] at this
      exact this
    have h2 := abs_sub_le (value (x + l).toBits) (v + value l.toBits) (v + Lt)
    rw [show v + value l.toBits - (v + Lt) = value l.toBits - Lt by ring] at h2
    have h3 : Lt ≤ v + Lt := by linarith
    have h4 : |value l.toBits - Lt| ≤ (6 + 1 / 16) * (1 / 2 ^ 53) * (v + Lt) :=
      hE.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))
    have h5 : |v + value l.toBits| / 2 ^ 53 ≤
        (v + Lt) / 2 ^ 53 + (6 + 1 / 16) * (1 / 2 ^ 53) * (v + Lt) / 2 ^ 53 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h6 : (v + Lt) / 2 ^ 53 + (6 + 1 / 16) * (1 / 2 ^ 53) * (v + Lt) / 2 ^ 53 +
        (6 + 1 / 16) * (1 / 2 ^ 53) * (v + Lt) ≤ (7 + 3 / 8) * (1 / 2 ^ 53) * (v + Lt) := by
      have hp : 0 < v + Lt := by linarith
      have : (1 : ℝ) / 2 ^ 53 + (6 + 1 / 16) * (1 / 2 ^ 53) / 2 ^ 53 + (6 + 1 / 16) * (1 / 2 ^ 53) ≤
          (7 + 3 / 8) * (1 / 2 ^ 53) := by norm_num
      nlinarith
    linarith
  · obtain ⟨hle', -, hee, he54⟩ := hsmall hs
    obtain ⟨-, hef, hlt, he0, -, -, -, -, -⟩ := parts x hx
    rw [hle']
    set e := Exp.exp (-x.abs)
    have hmax := value_le_largest x.toBits hx
    have hR := F64TopTwoSum.add_rounded_top x.toBits e.toBits hx hef (by linarith) (by
      rw [abs_of_pos (by linarith)]
      have : (1 : ℝ) / 2 ^ 54 < 2 ^ 970 := by norm_num
      have : (2 : ℝ) ^ 1024 - 2 ^ 971 + 2 ^ 970 = 2 ^ 1024 - 2 ^ 970 := by norm_num
      linarith)
    rw [← F64Bits.toBits_add] at hR
    obtain ⟨hcf, -, hcs, hnear⟩ := hR
    have hsgn := hcs (by linarith)
    have hc0 : 0 ≤ value (x + e).toBits := by
      have : (x + e).toBits.toNat < 2 ^ 63 := by
        simpa [Wasm.IEEE64.sign] using hsgn
      exact value_nonneg_of_lt _ this
    have hn := hnear x.toBits
    rw [abs_of_nonneg hc0, abs_of_pos (by linarith : (0 : ℝ) < v + value e.toBits),
      abs_of_pos h0, show v - (v + value e.toBits) = -value e.toBits by ring, abs_neg,
      abs_of_nonneg he0] at hn
    have hnear2 := Log1p.Log1pTheoremTail.log_near_t t (by
      rw [abs_of_pos ht0]; linarith [(by norm_num : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2)])
    have ht2 : 2 * t ^ 2 ≤ 2 / 2 ^ 120 := by
      have : t ^ 2 ≤ (1 / 2 ^ 60) ^ 2 := by nlinarith
      have : (2 : ℝ) * (1 / 2 ^ 60) ^ 2 = 2 / 2 ^ 120 := by norm_num
      nlinarith
    have hte : 3 * t / 2 ^ 53 ≤ 3 / 2 ^ 113 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : t * 2 ^ 113 ≤ 2 ^ 53 := by
        have := mul_le_mul_of_nonneg_right hs.le (by positivity : (0 : ℝ) ≤ 2 ^ 113)
        have h2 : (1 : ℝ) / 2 ^ 60 * 2 ^ 113 = 2 ^ 53 := by norm_num
        linarith
      nlinarith
    refine F64RelativeSteps.within_steps_relative 7 (by norm_num) (by norm_num) _ _ hcf hy ?_
    rw [show unitRoundoff64 = 1 / 2 ^ 53 from rfl, abs_of_pos (by linarith : (0 : ℝ) < v + Lt)]
    have h1 := abs_sub_le (value (x + e).toBits) (v + value e.toBits) (v + Lt)
    rw [show v + value e.toBits - (v + Lt) = (value e.toBits - t) + (t - Lt) by ring] at h1
    have h2 := abs_add_le (value e.toBits - t) (t - Lt)
    rw [abs_sub_comm t Lt] at h2
    have h3 : |value (x + e).toBits - (v + value e.toBits)| ≤ 1 / 2 ^ 54 := by
      rw [abs_le]; constructor <;> linarith [(abs_le.mp hn).1, (abs_le.mp hn).2]
    have h4 : (1 : ℝ) / 2 ^ 54 + (3 / 2 ^ 113 + 1 / 2 ^ 1019) + 2 / 2 ^ 120 ≤
        (7 + 3 / 8) * (1 / 2 ^ 53) * (1 / 2) := by norm_num
    have h5 : (7 + 3 / 8) * (1 / 2 ^ 53) * (1 / 2) ≤ (7 + 3 / 8) * (1 / 2 ^ 53) * (v + Lt) :=
      mul_le_mul_of_nonneg_left hLt2 (by norm_num)
    linarith

/-- `log1pexp x` lies within seven steps of `log (1 + e ^ x)` for every finite `x`. -/
theorem log1pexp_within (x : Float) (hx : Finite x.toBits) :
    F64SignedRounding.WithinSteps 7 (log1pexpReal (value x.toBits)) (log1pexp x).toBits := by
  rcases le_or_gt (value x.toBits) 0 with h | h
  · exact within_mono 6 7 (by norm_num) _ _ (log1pexp_within_nonpos x hx h)
  · exact log1pexp_within_pos x hx h

end Library.Numerics.Float64.LogSumExp.Log1pexpTheorem
