module

public import Library.Numerics.Float64.LogSumExp.LogSumExpLoops
public import Library.Numerics.Float64.LogSumExp.Log1pexpTheorem
public import Library.Numerics.Float64.Log.LogTheorem
public import LeanExe.ProofKit.F64RelativeSteps

@[expose] public section

/-!
Accuracy of `logsumexp` for an array of at most `2 ^ 24` elements that are finite or negative
infinity, at least one finite.  With `m` the largest element and `S = Σ e ^ (x - m)` over the
finite elements, `L = log Σ e ^ x = m + log S` and `1 ≤ S ≤ n`.  The computed sum lies within
`(1.4 n + 4) S / 2 ^ 53` of `S`: each term within `3 e ^ (x - m) / 2 ^ 53 + (3/8) / 2 ^ 53`, which
`S ≥ 1` makes relative, and the summation within `n (1 + 2 ^ -28) / 2 ^ 53` of its terms' sum.
Its logarithm adds `3 |log s| / 2 ^ 53`, at most `(3/8 n + 3.24) / 2 ^ 53` from `log n ≤ n / 8 +
log 8 - 1`, so the logarithm lies within `(9/5 n + 15/2) / 2 ^ 53` of `log S` (`log_part_bound`).
The last sum `m + log s` rounds with relative error `2 ^ -53`, which gives the bound
`(2 n + 8) / 2 ^ 53 + |L| / 2 ^ 53` (`logsumexp_error`).  Cancellation in `m + log s` makes the
first part absolute; where `|L| ≥ 2 n + 8`, the bound is relative and gives two steps
(`logsumexp_within`).
-/

namespace Library.Numerics.Float64.LogSumExp.LogSumExpTheorem

open CodeLib.IEEE64 LeanExe.ProofKit F64Approx StepError LogSumExpLoops Spec

set_option exponentiation.threshold 4096

/-- One step of any `y` below `2 ^ 1023` in magnitude: a finite word within
`3 |y| / 2 ^ 53 + 2 ^ -1019` of `y`. -/
theorem within_one_error_signed (y : ℝ) (hy : |y| < 2 ^ 1023) (c : UInt64)
    (h : F64SignedRounding.WithinSteps 1 y c) :
    Finite c ∧ |value c - y| ≤ 3 * |y| / 2 ^ 53 + 1 / 2 ^ 1019 := by
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0] at hy ⊢
    exact within_one_error y hy0 hy c h
  · have hn := (F64SignedRounding.within_negate 1 y c).mpr h
    rw [abs_of_neg hy0] at hy ⊢
    obtain ⟨hf, he⟩ := within_one_error (-y) (by linarith) hy _ hn
    have hcf : Finite c := by
      unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite at hf ⊢
      rwa [(F64Sign.fields_negate c).1] at hf
    have hv := (F64Magnitude.negate_value c hcf).2
    rw [hv, show -value c - -y = -(value c - y) by ring, abs_neg] at he
    exact ⟨hcf, he⟩

/-- `|log a - log b| ≤ |a - b| / (b - |a - b|)`. -/
theorem log_close (a b : ℝ) (ha : 0 < a) (hb : |a - b| < b) :
    |Real.log a - Real.log b| ≤ |a - b| / (b - |a - b|) := by
  have hm : 0 < b - |a - b| := by linarith
  have hb0 : 0 < b := by linarith [abs_nonneg (a - b)]
  have ha' : b - |a - b| ≤ a := by linarith [neg_abs_le (a - b)]
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < a / b by positivity)
  have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < b / a by positivity)
  rw [Real.log_div ha.ne' hb0.ne'] at h1
  rw [Real.log_div hb0.ne' ha.ne'] at h2
  have h3 : a / b - 1 = (a - b) / b := by field_simp
  have h4 : b / a - 1 = (b - a) / a := by field_simp
  rw [h3] at h1
  rw [h4] at h2
  have h5 : (a - b) / b ≤ |a - b| / (b - |a - b|) := by
    calc (a - b) / b ≤ |a - b| / b := div_le_div_of_nonneg_right (le_abs_self _) hb0.le
      _ ≤ |a - b| / (b - |a - b|) :=
          div_le_div_of_nonneg_left (abs_nonneg _) hm (by linarith [abs_nonneg (a - b)])
  have h6 : (b - a) / a ≤ |a - b| / (b - |a - b|) := by
    calc (b - a) / a ≤ |a - b| / a := by
          apply div_le_div_of_nonneg_right _ ha.le
          rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ |a - b| / (b - |a - b|) := div_le_div_of_nonneg_left (abs_nonneg _) hm ha'
  rw [abs_le]
  constructor <;> linarith

/-- `3 log n ≤ 3 n / 8 + 13/4` for `n ≥ 1`. -/
theorem log_le_linear (n : ℝ) (hn : 1 ≤ n) : 3 * Real.log n ≤ 3 / 8 * n + 13 / 4 := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / 8 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at h1
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  have h2 := Real.log_two_lt_d9
  linarith

set_option maxHeartbeats 1000000 in
/-- The error of the logarithm of the computed sum against `log S`. -/
theorem log_part_bound (n : ℕ) (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ 24) (S T s l : ℝ) (hS1 : 1 ≤ S)
    (hSn : S ≤ n) (hT : |T - S| ≤ 3 * S / 2 ^ 53 + 3 / 8 * n / 2 ^ 53)
    (hs : |s - T| ≤ n * (1 + 1 / 2 ^ 28) / 2 ^ 53 * T)
    (hl : |l - Real.log s| ≤ 3 * |Real.log s| / 2 ^ 53 + 1 / 2 ^ 1019) :
    0 < s ∧ |l - Real.log S| ≤ (9 / 5 * n + 15 / 2) / 2 ^ 53 := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnr2 : (n : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hn
  set u : ℝ := 1 / 2 ^ 53 with hu
  have hu0 : 0 < u := by positivity
  -- the error of the sum, relative to `S`
  have hA : |T - S| ≤ (3 + 3 / 8 * n) * u * S := by
    refine hT.trans ?_
    rw [hu]
    have : 3 / 8 * (n : ℝ) / 2 ^ 53 ≤ 3 / 8 * n / 2 ^ 53 * S := by
      have : 0 ≤ 3 / 8 * (n : ℝ) / 2 ^ 53 := by positivity
      nlinarith
    have : (3 + 3 / 8 * (n : ℝ)) * (1 / 2 ^ 53) * S = 3 * S / 2 ^ 53 + 3 / 8 * n / 2 ^ 53 * S := by
      ring
    linarith
  have hα : (3 + 3 / 8 * (n : ℝ)) * u ≤ 1 / 2 ^ 27 := by
    rw [hu]
    have : (3 + 3 / 8 * (2 : ℝ) ^ 24) * (1 / 2 ^ 53) ≤ 1 / 2 ^ 27 := by norm_num
    nlinarith
  have hTS : T ≤ (1 + 1 / 2 ^ 27) * S := by
    have := (abs_le.mp hA).2
    nlinarith
  have hT0 : 0 ≤ T := by
    have := (abs_le.mp hA).1
    nlinarith
  have hβ : (n : ℝ) * (1 + 1 / 2 ^ 28) / 2 ^ 53 ≤ n * u * (1 + 1 / 2 ^ 28) := by
    rw [hu]; apply le_of_eq; ring
  have hB : |s - T| ≤ n * u * (1 + 1 / 2 ^ 28) * ((1 + 1 / 2 ^ 27) * S) := by
    refine hs.trans ?_
    have h1 : (n : ℝ) * (1 + 1 / 2 ^ 28) / 2 ^ 53 * T ≤ n * u * (1 + 1 / 2 ^ 28) * T :=
      mul_le_mul_of_nonneg_right hβ hT0
    have h2 : (n : ℝ) * u * (1 + 1 / 2 ^ 28) * T ≤
        n * u * (1 + 1 / 2 ^ 28) * ((1 + 1 / 2 ^ 27) * S) :=
      mul_le_mul_of_nonneg_left hTS (by positivity)
    linarith
  set ε : ℝ := (7 / 5 * n + 4) * u with hε
  have hsS : |s - S| ≤ ε * S := by
    have h1 := abs_sub_le s T S
    have h2 : (n : ℝ) * u * (1 + 1 / 2 ^ 28) * ((1 + 1 / 2 ^ 27) * S) + (3 + 3 / 8 * n) * u * S ≤
        ε * S := by
      rw [hε]
      have hk : (1 + 1 / 2 ^ 28 : ℝ) * (1 + 1 / 2 ^ 27) ≤ 1 + 1 / 2 ^ 25 := by norm_num
      have h3 : (n : ℝ) * u * ((1 + 1 / 2 ^ 28) * (1 + 1 / 2 ^ 27)) ≤ n * u * (1 + 1 / 2 ^ 25) :=
        mul_le_mul_of_nonneg_left hk (by positivity)
      have h4 : (n : ℝ) * u * (1 + 1 / 2 ^ 25) + (3 + 3 / 8 * n) * u ≤ (7 / 5 * n + 4) * u := by
        have : (n : ℝ) * (1 / 2 ^ 25) ≤ 1 / 2 := by
          have : (2 : ℝ) ^ 24 * (1 / 2 ^ 25) = 1 / 2 := by norm_num
          nlinarith
        nlinarith
      have h5 : (n : ℝ) * u * (1 + 1 / 2 ^ 28) * ((1 + 1 / 2 ^ 27) * S) =
          n * u * ((1 + 1 / 2 ^ 28) * (1 + 1 / 2 ^ 27)) * S := by ring
      rw [h5]
      have h6 : (0 : ℝ) ≤ S := by linarith
      nlinarith
    linarith
  have hεs : ε ≤ 1 / 2 ^ 27 := by
    rw [hε, hu]
    have : (7 / 5 * (2 : ℝ) ^ 24 + 4) * (1 / 2 ^ 53) ≤ 1 / 2 ^ 27 := by norm_num
    nlinarith
  have hε0 : 0 ≤ ε := by positivity
  have hs0 : 0 < s := by
    have := (abs_le.mp hsS).1
    nlinarith
  refine ⟨hs0, ?_⟩
  -- the logarithm of the sum
  have hlog := log_close s S hs0 (by
    have : ε * S < S := by nlinarith
    linarith)
  have hd : |s - S| / (S - |s - S|) ≤ ε * (1 + 2 * ε) := by
    rw [div_le_iff₀ (by nlinarith)]
    have h1 : ε * S ≤ ε * (1 + 2 * ε) * (S - ε * S) := by
      have : ε * (1 + 2 * ε) * (S - ε * S) = ε * S * ((1 + 2 * ε) * (1 - ε)) := by ring
      rw [this]
      have : 1 ≤ (1 + 2 * ε) * (1 - ε) := by nlinarith
      nlinarith [mul_nonneg hε0 (by linarith : (0 : ℝ) ≤ S)]
    have h2 : ε * (1 + 2 * ε) * (S - ε * S) ≤ ε * (1 + 2 * ε) * (S - |s - S|) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hY := hlog.trans hd
  have hlogS : Real.log S ≤ Real.log n := Real.log_le_log (by linarith) hSn
  have hlogS0 : 0 ≤ Real.log S := Real.log_nonneg hS1
  have hlin := log_le_linear n hnr
  have hYabs : |Real.log s| ≤ Real.log n + 1 / 2 ^ 26 := by
    have := abs_sub_abs_le_abs_sub (Real.log s) (Real.log S)
    rw [abs_of_nonneg hlogS0] at this
    have : ε * (1 + 2 * ε) ≤ 1 / 2 ^ 26 := by
      have h1 : ε * ε ≤ ε * (1 / 2 ^ 27) := mul_le_mul_of_nonneg_left hεs hε0
      have h2 : ε * (1 / 2 ^ 27) ≤ 1 / 2 ^ 27 * (1 / 2 ^ 27) :=
        mul_le_mul_of_nonneg_right hεs (by norm_num)
      have h3 : (1 : ℝ) / 2 ^ 27 + 2 * (1 / 2 ^ 27 * (1 / 2 ^ 27)) ≤ 1 / 2 ^ 26 := by norm_num
      have h4 : ε * (1 + 2 * ε) = ε + 2 * (ε * ε) := by ring
      linarith
    linarith
  have h1 := abs_sub_le l (Real.log s) (Real.log S)
  have h2 : 3 * |Real.log s| / 2 ^ 53 ≤ (3 / 8 * n + 13 / 4 + 3 / 2 ^ 26) / 2 ^ 53 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have h3 : ε * (1 + 2 * ε) ≤ (7 / 5 * n + 4) * (1 + 1 / 2 ^ 26) / 2 ^ 53 := by
    have : ε * (1 + 2 * ε) ≤ ε * (1 + 1 / 2 ^ 26) := by
      apply mul_le_mul_of_nonneg_left _ hε0
      have : 2 * ε ≤ 1 / 2 ^ 26 := by
        have : (2 : ℝ) * (1 / 2 ^ 27) = 1 / 2 ^ 26 := by norm_num
        linarith
      linarith
    have he : ε * (1 + 1 / 2 ^ 26) = (7 / 5 * n + 4) * (1 + 1 / 2 ^ 26) / 2 ^ 53 := by
      rw [hε, hu]; ring
    linarith
  have h4 : (3 / 8 * (n : ℝ) + 13 / 4 + 3 / 2 ^ 26) / 2 ^ 53 + 1 / 2 ^ 1019 +
      (7 / 5 * n + 4) * (1 + 1 / 2 ^ 26) / 2 ^ 53 ≤ (9 / 5 * n + 15 / 2) / 2 ^ 53 := by
    have h5 : (0 : ℝ) ≤ (1 / 40 - 7 / 5 / 2 ^ 26) * n := mul_nonneg (by norm_num) (by positivity)
    have h6 : (1 : ℝ) / 2 ^ 1019 ≤ (1 / 4 - 7 / 2 ^ 26) / 2 ^ 53 := by norm_num
    have heq : (9 / 5 * (n : ℝ) + 15 / 2) / 2 ^ 53 - ((3 / 8 * n + 13 / 4 + 3 / 2 ^ 26) / 2 ^ 53 +
        (7 / 5 * n + 4) * (1 + 1 / 2 ^ 26) / 2 ^ 53) =
        ((1 / 40 - 7 / 5 / 2 ^ 26) * n + (1 / 4 - 7 / 2 ^ 26)) / 2 ^ 53 := by ring
    have h7 : (1 / 4 - 7 / 2 ^ 26 : ℝ) / 2 ^ 53 ≤
        ((1 / 40 - 7 / 5 / 2 ^ 26) * n + (1 / 4 - 7 / 2 ^ 26)) / 2 ^ 53 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  linarith

theorem termReal_eq (x m : Float) : termReal x = Real.exp (value m.toBits) * shifted x m := by
  unfold termReal shifted
  split_ifs
  · simp
  · rw [← Real.exp_add]; ring_nf

theorem no_nan (xs : Array Float) (hd : FiniteDomain xs) :
    ∀ j < xs.size, Wasm.IEEE64.isNaN xs[j]!.toBits = false := by
  intro j hj
  rcases hd.1 j hj with h | h
  · exact not_nan_of_finite h
  · rw [h]; decide

theorem not_finite_inf : ¬ Finite (0xFFF0000000000000 : UInt64) ∧
    ¬ Finite (0x7FF0000000000000 : UInt64) := by
  unfold CodeLib.IEEE64.Finite; decide

/-- `scan` returns a finite element that no element exceeds. -/
theorem scan_max (xs : Array Float) (hn : xs.size ≤ 2 ^ 24) (hd : FiniteDomain xs) :
    (scan xs).2 = false ∧ Finite (scan xs).1.toBits ∧ (∃ j < xs.size, (scan xs).1 = xs[j]!) ∧
      ∀ j < xs.size, value xs[j]!.toBits ≤ value (scan xs).1.toBits := by
  obtain ⟨h1, h2⟩ := scan_inv xs (by omega)
  have hnn := no_nan xs hd
  have hb : (scan xs).2 = false := by
    cases hc : (scan xs).2
    · rfl
    · obtain ⟨j, hj, hjn⟩ := h1.mp hc
      rw [hnn j hj] at hjn
      exact absurd hjn (by simp)
  obtain ⟨-, hor, hle⟩ := h2 hnn
  obtain ⟨i0, hi0, hf0⟩ := hd.2
  have hv0 := hle i0 hi0
  have hlow := (abs_lt.mp (abs_value_lt _ hf0)).1
  have hnotinf : (scan xs).1.toBits ≠ 0xFFF0000000000000 := by
    intro h; rw [h, value_neg_inf] at hv0; linarith
  rcases hor with h | ⟨j, hj, hjeq⟩
  · exact absurd h hnotinf
  · refine ⟨hb, ?_, ⟨j, hj, hjeq⟩, hle⟩
    rcases hd.1 j hj with hf | hinf
    · rw [hjeq]; exact hf
    · exact absurd (by rw [hjeq]; exact hinf) hnotinf

/-- The sum of the exact terms against the sum of the computed ones. -/
theorem sums_close (xs : Array Float) (m : Float) (hm : Finite m.toBits) (hadm : Admissible xs m) :
    |∑ j ∈ Finset.range xs.size, computed xs[j]! m - ∑ j ∈ Finset.range xs.size, shifted xs[j]! m| ≤
      3 * (∑ j ∈ Finset.range xs.size, shifted xs[j]! m) / 2 ^ 53 + 3 / 8 * xs.size / 2 ^ 53 := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h := Finset.sum_le_sum (s := Finset.range xs.size)
    (f := fun j => |computed xs[j]! m - shifted xs[j]! m|)
    (g := fun j => 3 * shifted xs[j]! m / 2 ^ 53 + (3 / 8) / 2 ^ 53)
    (fun j hj => (term_facts xs[j]! m hm (hadm j (by simpa using hj))).2.2.2.2)
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_div,
    ← Finset.mul_sum]
  ring

set_option maxHeartbeats 1000000 in
/-- `logsumexp xs` lies within `(2 n + 8) / 2 ^ 53 + |L| / 2 ^ 53` of `L = log Σ e ^ xs[j]` for
`n ≤ 2 ^ 24` elements that are finite or negative infinity, at least one finite. -/
theorem logsumexp_error (xs : Array Float) (hn : xs.size ≤ 2 ^ 24) (hd : FiniteDomain xs) :
    Finite (logsumexp xs).toBits ∧
      |value (logsumexp xs).toBits - logsumexpReal xs| ≤
        (2 * xs.size + 8) / 2 ^ 53 + |logsumexpReal xs| / 2 ^ 53 := by
  obtain ⟨hb, hmf, ⟨jm, hjm, hjmeq⟩, hle⟩ := scan_max xs hn hd
  set m := (scan xs).1 with hm
  have hm1 : (m.toBits == 0xFFF0000000000000 || m.toBits == 0x7FF0000000000000) = false := by
    have h1 : m.toBits ≠ 0xFFF0000000000000 := fun h => not_finite_inf.1 (h ▸ hmf)
    have h2 : m.toBits ≠ 0x7FF0000000000000 := fun h => not_finite_inf.2 (h ▸ hmf)
    simp [h1, h2]
  have heq : logsumexp xs = m + Log.log (sumShiftedWith Exp.expTable xs m) := by
    simp only [logsumexp, logsumexpWith, ← hm, hb, hm1, Bool.false_eq_true, ite_false]
    rfl
  rw [heq]
  have hadm : Admissible xs m := fun j hj => by
    rcases hd.1 j hj with h | h
    · exact Or.inr ⟨h, hle j hj⟩
    · exact Or.inl h
  have hsum := sum_inv xs m hmf hn hadm
  unfold SumInv at hsum
  set s := sumShiftedWith Exp.expTable xs m with hsd
  set n := xs.size with hnd
  set T := ∑ j ∈ Finset.range n, computed xs[j]! m with hTd
  set S := ∑ j ∈ Finset.range n, shifted xs[j]! m with hSd
  have hfacts := fun j (hj : j < n) => term_facts xs[j]! m hmf (hadm j hj)
  have hT := sums_close xs m hmf hadm
  have hn1 : 1 ≤ n := by omega
  have hS1 : 1 ≤ S := by
    have hne : m.toBits ≠ 0xFFF0000000000000 := fun h => not_finite_inf.1 (h ▸ hmf)
    have h1 : shifted xs[jm]! m = 1 := by
      unfold shifted
      rw [← hjmeq, if_neg hne, sub_self, Real.exp_zero]
    rw [← h1]
    exact Finset.single_le_sum (f := fun j => shifted xs[j]! m)
      (fun j hj => (hfacts j (by simpa using hj)).2.2.1) (by simpa using hjm)
  have hSn : S ≤ n := by
    have := Finset.sum_le_sum (s := Finset.range n) (f := fun j => shifted xs[j]! m)
      (g := fun _ => (1 : ℝ)) (fun j hj => (hfacts j (by simpa using hj)).2.2.2.1)
    simpa using this
  have hsT : |value s.toBits - T| ≤ n * (1 + 1 / 2 ^ 28) / 2 ^ 53 * T := hsum.2
  -- the sum lies between `1/2` and `2 n + 2`
  have hnr : (n : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hn
  have hTl : 1 / 2 ≤ T := by
    have := (abs_le.mp hT).1
    have h3 : 3 * S / 2 ^ 53 ≤ 3 * n / 2 ^ 53 := by
      apply div_le_div_of_nonneg_right _ (by positivity); linarith
    have h4 : 3 * (n : ℝ) / 2 ^ 53 + 3 / 8 * n / 2 ^ 53 ≤ 1 / 2 := by
      have : 3 * (2 : ℝ) ^ 24 / 2 ^ 53 + 3 / 8 * 2 ^ 24 / 2 ^ 53 ≤ 1 / 2 := by norm_num
      have h5 : 3 * (n : ℝ) / 2 ^ 53 + 3 / 8 * n / 2 ^ 53 = n * (27 / 8 / 2 ^ 53) := by ring
      have h6 : 3 * (2 : ℝ) ^ 24 / 2 ^ 53 + 3 / 8 * 2 ^ 24 / 2 ^ 53 = 2 ^ 24 * (27 / 8 / 2 ^ 53) := by
        ring
      rw [h5]; rw [h6] at this
      nlinarith
    linarith
  have hTu : T ≤ 2 * n + 1 := by
    have := (abs_le.mp hT).2
    have h3 : 3 * S / 2 ^ 53 ≤ 3 * n / 2 ^ 53 := by
      apply div_le_div_of_nonneg_right _ (by positivity); linarith
    have h4 : 3 * (n : ℝ) / 2 ^ 53 + 3 / 8 * n / 2 ^ 53 ≤ 1 := by
      have h5 : 3 * (n : ℝ) / 2 ^ 53 + 3 / 8 * n / 2 ^ 53 = n * (27 / 8 / 2 ^ 53) := by ring
      rw [h5]
      have : (2 : ℝ) ^ 24 * (27 / 8 / 2 ^ 53) ≤ 1 := by norm_num
      nlinarith
    linarith
  have hk : (n : ℝ) * (1 + 1 / 2 ^ 28) / 2 ^ 53 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ 24 * (1 + 1 / 2 ^ 28) ≤ 1 / 4 * 2 ^ 53 := by norm_num
    nlinarith
  have hsl : 1 / 4 ≤ value s.toBits := by
    have := (abs_le.mp hsT).1
    have : (n : ℝ) * (1 + 1 / 2 ^ 28) / 2 ^ 53 * T ≤ 1 / 4 * T :=
      mul_le_mul_of_nonneg_right hk (by linarith)
    linarith
  have hsu : value s.toBits ≤ 4 * n + 2 := by
    have := (abs_le.mp hsT).2
    have : (n : ℝ) * (1 + 1 / 2 ^ 28) / 2 ^ 53 * T ≤ 1 / 4 * T :=
      mul_le_mul_of_nonneg_right hk (by linarith)
    linarith
  -- the logarithm
  have hlw := Log.LogTheorem.log_within_one s hsum.1 (by linarith)
  have hlogb : |Real.log (value s.toBits)| < 2 ^ 1023 := by
    rw [abs_lt]
    constructor
    · have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / value s.toBits by
        have : 0 < value s.toBits := by linarith
        positivity)
      rw [one_div, Real.log_inv] at h1
      have h2 : (value s.toBits)⁻¹ ≤ 4 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      linarith [(by norm_num : (4 : ℝ) < 2 ^ 1023)]
    · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < value s.toBits by linarith)
      have : 4 * (n : ℝ) + 2 < 2 ^ 1023 := by
        have : 4 * (2 : ℝ) ^ 24 + 2 < 2 ^ 1023 := by norm_num
        linarith
      linarith
  obtain ⟨hlf, hle'⟩ := within_one_error_signed _ hlogb _ hlw
  obtain ⟨-, hEl⟩ := log_part_bound n hn1 hn S T (value s.toBits) _ hS1 hSn hT hsT hle'
  set l := Log.log s with hld
  -- the reference
  have hL : logsumexpReal xs = value m.toBits + Real.log S := by
    unfold logsumexpReal
    have : ∑ j ∈ Finset.range n, termReal xs[j]! = Real.exp (value m.toBits) * S := by
      rw [hSd, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => termReal_eq _ _)
    rw [this, Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp]
  rw [hL]
  set L := value m.toBits + Real.log S with hLd
  set El := (9 / 5 * (n : ℝ) + 15 / 2) / 2 ^ 53 with hEld
  have hEl0 : El ≤ 1 := by
    rw [hEld, div_le_one (by positivity)]
    have : 9 / 5 * (2 : ℝ) ^ 24 + 15 / 2 ≤ 2 ^ 53 := by norm_num
    linarith
  have hlogS0 : 0 ≤ Real.log S := Real.log_nonneg hS1
  have hlogSn : Real.log S ≤ 2 ^ 24 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < S by linarith)
    linarith
  have hlabs : |value l.toBits| ≤ 2 ^ 24 + 1 := by
    have := abs_sub_abs_le_abs_sub (value l.toBits) (Real.log S)
    rw [abs_of_nonneg hlogS0] at this
    linarith
  have hfinal : (9 / 5 * (n : ℝ) + 15 / 2) / 2 ^ 53 * (1 + 1 / 2 ^ 53) ≤ (2 * n + 8) / 2 ^ 53 := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (9 / 5 * (n : ℝ) + 15 / 2) * (1 / 2 ^ 53) ≤ 1 / 5 * n + 1 / 2 := by
      have : (9 / 5 * (2 : ℝ) ^ 24 + 15 / 2) * (1 / 2 ^ 53) ≤ 1 / 2 := by norm_num
      have h2 : (9 / 5 * (n : ℝ) + 15 / 2) * (1 / 2 ^ 53) ≤ (9 / 5 * 2 ^ 24 + 15 / 2) * (1 / 2 ^ 53) :=
        mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
      have : (0 : ℝ) ≤ 1 / 5 * n := by positivity
      linarith
    nlinarith
  rcases le_or_gt |value m.toBits| (2 ^ 1000) with hsm | hbig
  · have hr := fapprox_add (approx_self m.toBits hmf) (approx_self l.toBits hlf)
      |value m.toBits + value l.toBits| (by simp) (by
        have := abs_add_le (value m.toBits) (value l.toBits)
        have : (2 : ℝ) ^ 1000 + (2 ^ 24 + 1) < 2 ^ 1023 := by norm_num
        linarith)
    have hre : |value (m + l).toBits - (value m.toBits + value l.toBits)| ≤
        |value m.toBits + value l.toBits| / 2 ^ 53 := by
      have := hr.2; simpa using this
    refine ⟨hr.1, ?_⟩
    have h1 := abs_sub_le (value (m + l).toBits) (value m.toBits + value l.toBits) L
    rw [show value m.toBits + value l.toBits - L = value l.toBits - Real.log S by rw [hLd]; ring]
      at h1
    have h2 : |value m.toBits + value l.toBits| ≤ |L| + |value l.toBits - Real.log S| := by
      have := abs_add_le L (value l.toBits - Real.log S)
      rwa [show L + (value l.toBits - Real.log S) = value m.toBits + value l.toBits by
        rw [hLd]; ring] at this
    have h3 : |value m.toBits + value l.toBits| / 2 ^ 53 ≤ |L| / 2 ^ 53 + El / 2 ^ 53 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h4 : El / 2 ^ 53 + El ≤ (2 * n + 8) / 2 ^ 53 := by
      have : El / 2 ^ 53 + El = El * (1 + 1 / 2 ^ 53) := by ring
      rw [this, hEld]
      exact hfinal
    linarith
  · -- `|m| > 2 ^ 1000`: the nearest rounding of `m + l` is no farther from it than `m`
    have hmax : |value m.toBits| ≤ 2 ^ 1024 - 2 ^ 971 := by
      rcases le_or_gt 0 (value m.toBits) with h | h
      · rw [abs_of_nonneg h]; exact Log1pexpTheorem.value_le_largest _ hmf
      · rw [abs_of_neg h]
        have hneg := F64Magnitude.negate_value m.toBits hmf
        have := Log1pexpTheorem.value_le_largest _ hneg.1
        rw [hneg.2] at this
        exact this
    have hS0 : value m.toBits + value l.toBits ≠ 0 := by
      intro h
      have : |value m.toBits| = |value l.toBits| := by
        rw [show value m.toBits = -value l.toBits by linarith, abs_neg]
      have : (2 : ℝ) ^ 24 + 1 < 2 ^ 1000 := by norm_num
      linarith
    have hR := F64TopTwoSum.add_rounded_top m.toBits l.toBits hmf hlf hS0 (by
      have := abs_add_le (value m.toBits) (value l.toBits)
      have : (2 : ℝ) ^ 24 + 1 < 2 ^ 970 := by norm_num
      have : (2 : ℝ) ^ 1024 - 2 ^ 971 + 2 ^ 970 = 2 ^ 1024 - 2 ^ 970 := by norm_num
      linarith)
    rw [← F64Bits.toBits_add] at hR
    obtain ⟨hcf, hneg, hpos, hnear⟩ := hR
    have hn' := hnear m.toBits
    have hclose : |value (m + l).toBits - (value m.toBits + value l.toBits)| ≤ |value l.toBits| := by
      rcases lt_or_gt_of_ne hS0 with hlt | hgt
      · have hsg := hneg hlt
        have hc0 : value (m + l).toBits ≤ 0 := (Log1p.Log1pTheorem.sign_value (m + l) hcf).1
          (by simpa [Wasm.IEEE64.sign] using hsg)
        have hm0 : value m.toBits < 0 := by
          by_contra hc; push Not at hc
          have : |value m.toBits| = value m.toBits := abs_of_nonneg hc
          have := (abs_le.mp (le_of_lt (lt_of_le_of_lt hlabs (by norm_num : (2 : ℝ) ^ 24 + 1 < 2 ^ 1000)))).1
          linarith
        rw [abs_of_nonpos hc0, abs_of_neg hlt, abs_of_neg hm0] at hn'
        rw [show -value m.toBits - -(value m.toBits + value l.toBits) = value l.toBits by ring] at hn'
        rw [show -value (m + l).toBits - -(value m.toBits + value l.toBits) =
          -(value (m + l).toBits - (value m.toBits + value l.toBits)) by ring, abs_neg] at hn'
        exact hn'
      · have hsg := hpos hgt
        have hc0 : 0 ≤ value (m + l).toBits := (Log1p.Log1pTheorem.sign_value (m + l) hcf).2
          (by simpa [Wasm.IEEE64.sign] using hsg)
        have hm0 : 0 < value m.toBits := by
          by_contra hc; push Not at hc
          have : |value m.toBits| = -value m.toBits := abs_of_nonpos hc
          have := (abs_le.mp (le_of_lt (lt_of_le_of_lt hlabs (by norm_num : (2 : ℝ) ^ 24 + 1 < 2 ^ 1000)))).2
          linarith
        rw [abs_of_nonneg hc0, abs_of_pos hgt, abs_of_pos hm0,
          show value m.toBits - (value m.toBits + value l.toBits) = -value l.toBits by ring,
          abs_neg] at hn'
        exact hn'
    refine ⟨hcf, ?_⟩
    have h1 := abs_sub_le (value (m + l).toBits) (value m.toBits + value l.toBits) L
    rw [show value m.toBits + value l.toBits - L = value l.toBits - Real.log S by rw [hLd]; ring]
      at h1
    have hLb : 2 ^ 999 ≤ |L| := by
      have := abs_sub_abs_le_abs_sub (value m.toBits) (-Real.log S)
      rw [show value m.toBits - -Real.log S = L by rw [hLd]; ring, abs_neg,
        abs_of_nonneg hlogS0] at this
      have : (2 : ℝ) ^ 999 + 2 ^ 24 ≤ 2 ^ 1000 := by norm_num
      linarith
    have h5 : (2 : ℝ) ^ 24 + 1 + 1 ≤ 2 ^ 999 / 2 ^ 53 := by norm_num
    have h6 : 2 ^ 999 / 2 ^ 53 ≤ |L| / 2 ^ 53 := div_le_div_of_nonneg_right hLb (by positivity)
    have h7 : (0 : ℝ) ≤ (2 * n + 8) / 2 ^ 53 := by positivity
    linarith

/-- `logsumexp xs` lies within two steps of `L` when `|L| ≥ 2 n + 8`. -/
theorem logsumexp_within (xs : Array Float) (hn : xs.size ≤ 2 ^ 24) (hd : FiniteDomain xs)
    (hL : 2 * xs.size + 8 ≤ |logsumexpReal xs|) :
    F64SignedRounding.WithinSteps 2 (logsumexpReal xs) (logsumexp xs).toBits := by
  obtain ⟨hf, he⟩ := logsumexp_error xs hn hd
  refine F64RelativeSteps.within_steps_relative 2 (by norm_num) (by norm_num) _ _ hf ?_ ?_
  · have : (17 / 16) / (2 : ℝ) ^ 1022 ≤ 8 := by norm_num
    have : (0 : ℝ) ≤ 2 * xs.size := by positivity
    linarith
  · rw [show unitRoundoff64 = 1 / 2 ^ 53 from rfl]
    have : (2 * (xs.size : ℝ) + 8) / 2 ^ 53 ≤ |logsumexpReal xs| / 2 ^ 53 :=
      div_le_div_of_nonneg_right hL (by positivity)
    have : (2 : ℝ) * (|logsumexpReal xs| / 2 ^ 53) ≤ (2 + 3 / 8) * (1 / 2 ^ 53) * |logsumexpReal xs| := by
      have : (0 : ℝ) ≤ |logsumexpReal xs| := abs_nonneg _
      nlinarith
    linarith

end Library.Numerics.Float64.LogSumExp.LogSumExpTheorem
