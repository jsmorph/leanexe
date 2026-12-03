module

public import Library.Numerics.Float64.LogSumExp.Program
public import Library.Numerics.Float64.LogSumExp.StepError
public import Library.Numerics.Float64.LogSumExp.Spec
public import LeanExe.ProofKit.F64RelativeSteps

@[expose] public section

/-!
Accuracy of `logistic`.  With `t = e ^ -|x|`, the program's `e` lies within `3 t / 2 ^ 53` of `t`
(`StepError.within_one_error`), and the sum `s = 1 + e` and the quotient each add one rounding.
For `x ≥ 0` the result `1 / s` approximates `1 / (1 + t)`; the error of `e` enters relative to
`1 + t ≥ 2 t`, which gives `3.5` units of roundoff and four steps (`pos_real`).  For `x < 0` the
result `e / s` approximates `t / (1 + t)`; the error of `e` enters with its full relative weight,
since `e / (1 + e) - t / (1 + t) = (e - t) / ((1 + e) (1 + t))`, which gives five units and five
steps for `t ≥ 2 ^ -60` (`neg_real`).  Below, `e ≤ 2 ^ -54`, so `1 + e` rounds to 1, the quotient
is `e`, and `t` and `t / (1 + t)` differ by less than `t / 2 ^ 60`, so `e` lies within two steps
(`StepError.within_two_near`).
-/

namespace Library.Numerics.Float64.LogSumExp.LogisticTheorem

open CodeLib.IEEE64 LeanExe.ProofKit F64Approx StepError Spec

set_option exponentiation.threshold 4096

theorem logistic_eq (x : Float) : logistic x =
    if x < 0.0 then Exp.exp (-x.abs) / (1.0 + Exp.exp (-x.abs))
    else 1.0 / (1.0 + Exp.exp (-x.abs)) := rfl

/-- Bounds on the rounded sum `s` of `1 + e`. -/
theorem sum_bounds (e s : ℝ) (he0 : 0 ≤ e) (he2 : e ≤ 2)
    (hs : |s - (1 + e)| ≤ (1 + e) / 2 ^ 53) :
    |s - (1 + e)| ≤ 1 / 2 ^ 53 * (1 + e) ∧ 1 / 2 ≤ s ∧ s ≤ 4 ∧
      1 + e ≤ (1 + 1 / 2 ^ 49) * s := by
  have hs' : |s - (1 + e)| ≤ 1 / 2 ^ 53 * (1 + e) := by
    rw [show 1 / 2 ^ 53 * (1 + e) = (1 + e) / 2 ^ 53 by ring]; exact hs
  have hl := (abs_le.mp hs').1
  have hh := (abs_le.mp hs').2
  have hu : (1 : ℝ) / 2 ^ 53 ≤ 1 / 4 := by norm_num
  have h1 : 1 / 2 ^ 53 * (1 + e) ≤ 1 / 4 * (1 + e) := mul_le_mul_of_nonneg_right hu (by linarith)
  refine ⟨hs', by linarith, by linarith, ?_⟩
  have h2 : (1 + e) * (1 - 1 / 2 ^ 53) ≤ s := by linarith
  have h3 : (1 : ℝ) ≤ (1 + 1 / 2 ^ 49) * (1 - 1 / 2 ^ 53) := by norm_num
  have h4 : (1 + e) * 1 ≤ (1 + e) * ((1 + 1 / 2 ^ 49) * (1 - 1 / 2 ^ 53)) :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  have h5 : (1 + 1 / 2 ^ 49) * ((1 + e) * (1 - 1 / 2 ^ 53)) ≤ (1 + 1 / 2 ^ 49) * s :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  nlinarith

/-- The rounding of `1 / s` against `1 / (1 + e)`. -/
theorem quotient_step (n e s : ℝ) (hn : 0 < n) (he0 : 0 ≤ e) (hs : |s - (1 + e)| ≤ 1 / 2 ^ 53 * (1 + e))
    (hsl : 1 / 2 ≤ s) (hsr : 1 + e ≤ (1 + 1 / 2 ^ 49) * s) :
    |n / s - n / (1 + e)| ≤ (1 / 2 ^ 53 * (1 + 1 / 2 ^ 49)) * |n / (1 + e)| := by
  have heq : n / s - n / (1 + e) = n * ((1 + e) - s) / (s * (1 + e)) := by
    field_simp
  rw [heq, abs_div, abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < s by linarith),
    abs_of_pos (show (0 : ℝ) < 1 + e by linarith), abs_of_pos hn, abs_sub_comm,
    abs_of_pos (show (0 : ℝ) < n / (1 + e) by positivity), div_le_iff₀ (by positivity)]
  have hr : 1 / 2 ^ 53 * (1 + 1 / 2 ^ 49) * (n / (1 + e)) * (s * (1 + e)) =
      n * (1 / 2 ^ 53 * ((1 + 1 / 2 ^ 49) * s)) := by
    field_simp
  rw [hr]
  apply mul_le_mul_of_nonneg_left _ hn.le
  calc |s - (1 + e)| ≤ 1 / 2 ^ 53 * (1 + e) := hs
    _ ≤ 1 / 2 ^ 53 * ((1 + 1 / 2 ^ 49) * s) := mul_le_mul_of_nonneg_left hsr (by norm_num)

/-- The error of `1 / s` against `1 / (1 + t)` for `0 < t ≤ 1`. -/
theorem pos_real (t e s q : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) (he0 : 0 ≤ e)
    (he : |e - t| ≤ 3 * t / 2 ^ 53 + 1 / 2 ^ 1019)
    (hs : |s - (1 + e)| ≤ (1 + e) / 2 ^ 53)
    (hq : |q - 1 / s| ≤ 1 / s / 2 ^ 53 + 1 / 2 ^ 1075) :
    |q - 1 / (1 + t)| ≤ (4 + 3 / 8) * (1 / 2 ^ 53) * |1 / (1 + t)| := by
  have hslop : (1 : ℝ) / 2 ^ 1019 ≤ 1 / 2 ^ 101 := by norm_num
  have h3t : 3 * t / 2 ^ 53 ≤ 3 / 2 ^ 53 := by
    rw [div_le_div_iff_of_pos_right (by positivity)]; linarith
  have he2 : e ≤ 2 := by
    have := (abs_le.mp he).2
    have : (3 : ℝ) / 2 ^ 53 + 1 / 2 ^ 101 ≤ 1 := by norm_num
    linarith
  obtain ⟨hs', hsl, hsu, hsr⟩ := sum_bounds e s he0 he2 hs
  -- `e` against `t`, relative to `1 + t`
  have hA : |1 / (1 + e) - 1 / (1 + t)| ≤ (3 / 2 * (1 / 2 ^ 53) + 1 / 2 ^ 100) * |1 / (1 + t)| := by
    have heq : 1 / (1 + e) - 1 / (1 + t) = (t - e) / ((1 + e) * (1 + t)) := by
      field_simp
      ring
    rw [heq, abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 1 + e by linarith),
      abs_of_pos (show (0 : ℝ) < 1 + t by linarith), abs_sub_comm,
      abs_of_pos (show (0 : ℝ) < 1 / (1 + t) by positivity), div_le_iff₀ (by positivity)]
    have hr : (3 / 2 * (1 / 2 ^ 53) + 1 / 2 ^ 100) * (1 / (1 + t)) * ((1 + e) * (1 + t)) =
        (3 / 2 * (1 / 2 ^ 53) + 1 / 2 ^ 100) * (1 + e) := by
      field_simp
    rw [hr]
    have hel : t - (3 / 2 ^ 53 + 1 / 2 ^ 101) ≤ e := by linarith [(abs_le.mp he).1]
    have h1 : 3 * t / 2 ^ 53 = 3 / 2 * (1 / 2 ^ 53) * (2 * t) := by ring
    have h2 : 3 / 2 * (1 / 2 ^ 53) * (2 * t) ≤ 3 / 2 * (1 / 2 ^ 53) * (1 + t) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    have h3 : 3 / 2 * (1 / 2 ^ 53) * (1 + t) ≤
        3 / 2 * (1 / 2 ^ 53) * (1 + e) + 3 / 2 * (1 / 2 ^ 53) * (3 / 2 ^ 53 + 1 / 2 ^ 101) := by
      nlinarith
    have h4 : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 100 * (1 + e) := by nlinarith
    have h5 : 3 / 2 * (1 / 2 ^ 53) * (3 / 2 ^ 53 + 1 / 2 ^ 101) + 1 / 2 ^ 101 ≤ (1 : ℝ) / 2 ^ 100 := by
      norm_num
    nlinarith
  have hB := quotient_step 1 e s one_pos he0 hs' hsl hsr
  -- the rounding of the quotient
  have hC : |q - 1 / s| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 1000) * |1 / s| := by
    rw [abs_of_pos (show (0 : ℝ) < 1 / s by positivity)]
    have h4 : (1 : ℝ) / 4 ≤ 1 / s := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have h3 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 1000 * (1 / 4) := by norm_num
    have h5 : 1 / 2 ^ 1000 * (1 / 4) ≤ 1 / 2 ^ 1000 * (1 / s) :=
      mul_le_mul_of_nonneg_left h4 (by norm_num)
    have h6 : 1 / s / 2 ^ 53 = 1 / 2 ^ 53 * (1 / s) := by ring
    nlinarith
  have h1 := rel_trans _ _ _ _ _ (by positivity) hC hB
  have h2 := rel_trans _ _ _ _ _ (by positivity) h1 hA
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  norm_num

/-- The error of `e / s` against `t / (1 + t)` for `2 ^ -60 ≤ t ≤ 1`. -/
theorem neg_real (t e s q : ℝ) (ht0 : 1 / 2 ^ 60 ≤ t) (ht1 : t ≤ 1) (he0 : 0 ≤ e)
    (he : |e - t| ≤ 3 * t / 2 ^ 53 + 1 / 2 ^ 1019)
    (hs : |s - (1 + e)| ≤ (1 + e) / 2 ^ 53)
    (hq : |q - e / s| ≤ e / s / 2 ^ 53 + 1 / 2 ^ 1075) :
    |q - t / (1 + t)| ≤ (5 + 3 / 8) * (1 / 2 ^ 53) * |t / (1 + t)| := by
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht0
  have hslop : (1 : ℝ) / 2 ^ 1019 ≤ 1 / 2 ^ 950 * (1 / 2 ^ 60) := by norm_num
  have h3t : 3 * t / 2 ^ 53 ≤ 3 / 2 ^ 53 := by
    rw [div_le_div_iff_of_pos_right (by positivity)]; linarith
  have he2 : e ≤ 2 := by
    have := (abs_le.mp he).2
    have : (3 : ℝ) / 2 ^ 53 + 1 / 2 ^ 1019 ≤ 1 := by norm_num
    linarith
  obtain ⟨hs', hsl, hsu, hsr⟩ := sum_bounds e s he0 he2 hs
  have hel : t / 2 ≤ e := by
    have h1 := (abs_le.mp he).1
    have h2 : 3 * t / 2 ^ 53 ≤ t / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h3 : (1 : ℝ) / 2 ^ 1019 ≤ t / 4 := by
      have : (1 : ℝ) / 2 ^ 1019 ≤ 1 / 2 ^ 60 / 4 := by norm_num
      linarith
    linarith
  have hep : 0 < e := lt_of_lt_of_le (by positivity) hel
  -- `e` against `t`
  have hA : |e / (1 + e) - t / (1 + t)| ≤ (3 * (1 / 2 ^ 53) + 1 / 2 ^ 950) * |t / (1 + t)| := by
    have heq : e / (1 + e) - t / (1 + t) = (e - t) / ((1 + e) * (1 + t)) := by
      field_simp
      ring
    rw [heq, abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 1 + e by linarith),
      abs_of_pos (show (0 : ℝ) < 1 + t by linarith),
      abs_of_pos (show (0 : ℝ) < t / (1 + t) by positivity), div_le_iff₀ (by positivity)]
    have hr : (3 * (1 / 2 ^ 53) + 1 / 2 ^ 950) * (t / (1 + t)) * ((1 + e) * (1 + t)) =
        (3 * (1 / 2 ^ 53) + 1 / 2 ^ 950) * t * (1 + e) := by
      field_simp
    rw [hr]
    have key : |e - t| ≤ (3 * (1 / 2 ^ 53) + 1 / 2 ^ 950) * t := by
      refine he.trans ?_
      have h1 : 1 / 2 ^ 950 * (1 / 2 ^ 60) ≤ 1 / 2 ^ 950 * t :=
        mul_le_mul_of_nonneg_left ht0 (by norm_num)
      have h2 : 3 * t / 2 ^ 53 = 3 * (1 / 2 ^ 53) * t := by ring
      nlinarith
    have h0 : 0 ≤ (3 * (1 / 2 ^ 53) + 1 / 2 ^ 950) * t := by positivity
    nlinarith
  have hB := quotient_step e e s hep he0 hs' hsl hsr
  -- the rounding of the quotient
  have hC : |q - e / s| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 1000) * |e / s| := by
    rw [abs_of_pos (show (0 : ℝ) < e / s by positivity)]
    have h4 : 1 / 2 ^ 63 ≤ e / s := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      have : (1 : ℝ) / 2 ^ 61 ≤ e := by
        have : (1 : ℝ) / 2 ^ 61 = 1 / 2 ^ 60 / 2 := by norm_num
        linarith
      nlinarith
    have h3 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 1000 * (1 / 2 ^ 63) := by norm_num
    have h5 : 1 / 2 ^ 1000 * (1 / 2 ^ 63) ≤ 1 / 2 ^ 1000 * (e / s) :=
      mul_le_mul_of_nonneg_left h4 (by norm_num)
    have h6 : e / s / 2 ^ 53 = 1 / 2 ^ 53 * (e / s) := by ring
    nlinarith
  have h1 := rel_trans _ _ _ _ _ (by positivity) hC hB
  have h2 := rel_trans _ _ _ _ _ (by positivity) h1 hA
  refine h2.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  norm_num

/-- The finite operands: `e = exp (-|x|)` within one step of `t`, and the rounded sum. -/
theorem parts (x : Float) (hx : Finite x.toBits) :
    let e := Exp.exp (-x.abs)
    let t := Real.exp (-|value x.toBits|)
    F64SignedRounding.WithinSteps 1 t e.toBits ∧ Finite e.toBits ∧ e.toBits.toNat < 2 ^ 63 ∧
      0 ≤ value e.toBits ∧ |value e.toBits - t| ≤ 3 * t / 2 ^ 53 + 1 / 2 ^ 1019 ∧
      0 < t ∧ t ≤ 1 ∧
      Finite (1.0 + e).toBits ∧
      |value (1.0 + e).toBits - (1 + value e.toBits)| ≤ (1 + value e.toBits) / 2 ^ 53 := by
  intro e t
  have ha := neg_abs x hx
  have hva : value (-x.abs).toBits = -|value x.toBits| := by
    have := ha.2; rw [abs_le] at this; linarith [this.1, this.2]
  obtain ⟨hw, hlt⟩ := exp_within (-x.abs) ha.1
  rw [hva] at hw
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t ≤ 1 := Real.exp_le_one_iff.mpr (by simp)
  obtain ⟨hef, hee⟩ := within_one_error t ht0.le (by linarith [(by norm_num : (1 : ℝ) < 2 ^ 1023)])
    e.toBits hw
  have he0 := value_nonneg_of_lt _ hlt
  have hs := fapprox_add one_approx (approx_self e.toBits hef) (1 + value e.toBits)
    (by rw [abs_of_nonneg (by linarith)]; linarith) (by
      have : value e.toBits ≤ 2 := by
        have := (abs_le.mp hee).2
        have : (1 : ℝ) / 2 ^ 1019 ≤ 1 / 2 := by norm_num
        nlinarith
      linarith [(by norm_num : (3 : ℝ) < 2 ^ 1023)])
  refine ⟨hw, hef, hlt, he0, hee, ht0, ht1, hs.1, ?_⟩
  have := hs.2
  simpa using this

/-- `logistic x` lies within four steps of `1 / (1 + e ^ -x)` for finite `x ≥ 0`. -/
theorem logistic_within_nonneg (x : Float) (hx : Finite x.toBits) (h0 : 0 ≤ value x.toBits) :
    F64SignedRounding.WithinSteps 4 (logisticReal (value x.toBits)) (logistic x).toBits := by
  obtain ⟨-, hef, hlt, he0, hee, ht0, ht1, hsf, hse⟩ := parts x hx
  have hneg : ¬ x < 0.0 := by rw [lt_zero_iff x hx]; linarith
  rw [logistic_eq, ite_eq_right hneg]
  set e := Exp.exp (-x.abs)
  set s := 1.0 + e
  have hs1 : 1 / 2 ≤ value s.toBits := by
    have := (abs_le.mp hse).1
    have : (1 + value e.toBits) / 2 ^ 53 ≤ (1 + value e.toBits) / 2 := by
      apply div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num)
    linarith
  have hq := fapprox_div one_approx (approx_self s.toBits hsf) 1 (value s.toBits)
    (by norm_num) (le_abs_self _) (by linarith) (1 / value s.toBits) (by simp)
    (by rw [div_lt_iff₀ (by linarith)]; nlinarith [(by norm_num : (1 : ℝ) ≤ 2 ^ 1022)])
  have hqe : |value (1.0 / s).toBits - 1 / value s.toBits| ≤
      1 / value s.toBits / 2 ^ 53 + 1 / 2 ^ 1075 := by
    have := hq.2; simpa using this
  have hav : |value x.toBits| = value x.toBits := abs_of_nonneg h0
  have hreal := pos_real (Real.exp (-|value x.toBits|)) (value e.toBits) (value s.toBits)
    (value (1.0 / s).toBits) ht0 ht1 he0 hee hse hqe
  rw [hav] at hreal
  unfold logisticReal
  have hy : (17 / 16) / (2 : ℝ) ^ 1022 ≤ |1 / (1 + Real.exp (-value x.toBits))| := by
    rw [abs_of_pos (by positivity), le_div_iff₀ (by positivity)]
    have : Real.exp (-value x.toBits) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have : (17 / 16) / (2 : ℝ) ^ 1022 * 2 ≤ 1 := by norm_num
    nlinarith
  exact F64RelativeSteps.within_steps_relative 4 (by norm_num) (by norm_num) _ _ hq.1 hy
    (by rw [show unitRoundoff64 = 1 / 2 ^ 53 from rfl]; exact_mod_cast hreal)

/-- `logistic x` lies within five steps of `1 / (1 + e ^ -x)` for finite `x < 0`. -/
theorem logistic_within_neg (x : Float) (hx : Finite x.toBits) (h0 : value x.toBits < 0) :
    F64SignedRounding.WithinSteps 5 (logisticReal (value x.toBits)) (logistic x).toBits := by
  obtain ⟨hw, hef, hlt, he0, hee, ht0, ht1, hsf, hse⟩ := parts x hx
  have hneg : x < 0.0 := by rw [lt_zero_iff x hx]; exact h0
  rw [logistic_eq, ite_eq_left hneg]
  set e := Exp.exp (-x.abs)
  set s := 1.0 + e
  have hav : -|value x.toBits| = value x.toBits := by rw [abs_of_neg h0]; ring
  set t := Real.exp (-|value x.toBits|) with htd
  have hyt : logisticReal (value x.toBits) = t / (1 + t) := by
    unfold logisticReal
    rw [htd, hav, Real.exp_neg]
    have : 0 < Real.exp (value x.toBits) := Real.exp_pos _
    field_simp
    ring
  rw [hyt]
  have hy0 : 0 < t / (1 + t) := by positivity
  rcases le_or_gt (1 / 2 ^ 60) t with hbig | hsmall
  · have hs1 : 1 / 2 ≤ value s.toBits := by
      have := (abs_le.mp hse).1
      have : (1 + value e.toBits) / 2 ^ 53 ≤ (1 + value e.toBits) / 2 := by
        apply div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num)
      linarith
    have he2 : value e.toBits ≤ 2 := by
      have := (abs_le.mp hee).2
      have : (1 : ℝ) / 2 ^ 1019 ≤ 1 / 2 := by norm_num
      nlinarith
    have hq := fapprox_div (approx_self e.toBits hef) (approx_self s.toBits hsf) (value e.toBits)
      (value s.toBits) (le_of_eq (abs_of_nonneg he0)) (le_abs_self _) (by linarith)
      (value e.toBits / value s.toBits) (by simp)
      (by rw [div_lt_iff₀ (by linarith)]; nlinarith [(by norm_num : (4 : ℝ) ≤ 2 ^ 1022)])
    have hqe : |value (e / s).toBits - value e.toBits / value s.toBits| ≤
        value e.toBits / value s.toBits / 2 ^ 53 + 1 / 2 ^ 1075 := by
      have := hq.2; simpa using this
    have hreal := neg_real t (value e.toBits) (value s.toBits) (value (e / s).toBits) hbig ht1 he0
      hee hse hqe
    have hy : (17 / 16) / (2 : ℝ) ^ 1022 ≤ |t / (1 + t)| := by
      rw [abs_of_pos hy0, le_div_iff₀ (by positivity)]
      have : (17 / 16) / (2 : ℝ) ^ 1022 * 2 ≤ 1 / 2 ^ 60 := by norm_num
      nlinarith
    exact F64RelativeSteps.within_steps_relative 5 (by norm_num) (by norm_num) _ _ hq.1 hy
      (by rw [show unitRoundoff64 = 1 / 2 ^ 53 from rfl]; exact_mod_cast hreal)
  · -- the tiny case: `1 + e` rounds to 1 and the quotient is `e`
    have he54 : value e.toBits ≤ 1 / 2 ^ 54 := by
      have := (abs_le.mp hee).2
      have h1 : 3 * t / 2 ^ 53 ≤ 3 / 2 ^ 113 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : t * 2 ^ 113 ≤ 2 ^ 53 := by
          have := mul_le_mul_of_nonneg_right hsmall.le (by positivity : (0 : ℝ) ≤ 2 ^ 113)
          have h2 : (1 : ℝ) / 2 ^ 60 * 2 ^ 113 = 2 ^ 53 := by norm_num
          linarith
        nlinarith
      have h2 : (1 : ℝ) / 2 ^ 60 + 3 / 2 ^ 113 + 1 / 2 ^ 1019 ≤ 1 / 2 ^ 54 := by norm_num
      linarith
    have hs1 : s = 1.0 := one_add_tiny e hef he0 he54
    have hq : e / s = e := by rw [hs1]; exact div_one e hef (sign_of_lt _ hlt)
    rw [hq]
    refine within_mono 2 5 (by norm_num) _ _ (within_two_near t (t / (1 + t)) e.toBits hw
      hy0.le ?_ (by linarith [(by norm_num : (1 : ℝ) < 2 ^ 1023)]) ?_ ?_)
    · exact div_le_self ht0.le (by linarith)
    · have heq : t - t / (1 + t) = t * (t / (1 + t)) := by field_simp; ring
      rw [heq]
      have : t ≤ 1 / 2 ^ 54 := by linarith [(by norm_num : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 54)]
      rw [show t / (1 + t) / 2 ^ 54 = 1 / 2 ^ 54 * (t / (1 + t)) by ring]
      exact mul_le_mul_of_nonneg_right this hy0.le
    · intro hsm
      have heq : t - t / (1 + t) = t * (t / (1 + t)) := by field_simp; ring
      rw [heq]
      have h1 : t * (t / (1 + t)) ≤ 1 / 2 ^ 60 * (1 / 2 ^ 1022) :=
        mul_le_mul hsmall.le hsm.le hy0.le (by positivity)
      have h2 : (1 : ℝ) / 2 ^ 60 * (1 / 2 ^ 1022) < 1 / 2 ^ 1074 := by norm_num
      linarith

/-- `logistic x` lies within five steps of `1 / (1 + e ^ -x)` for every finite `x`. -/
theorem logistic_within (x : Float) (hx : Finite x.toBits) :
    F64SignedRounding.WithinSteps 5 (logisticReal (value x.toBits)) (logistic x).toBits := by
  rcases le_or_gt 0 (value x.toBits) with h | h
  · exact within_mono 4 5 (by norm_num) _ _ (logistic_within_nonneg x hx h)
  · exact logistic_within_neg x hx h

end Library.Numerics.Float64.LogSumExp.LogisticTheorem
