module

public import Demos.Pump.Command
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Rat.Floor
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Tactic

@[expose] public section

namespace Demos.Pump

theorem tables_normalized :
    (healthy.toList.map UInt64.toNat).sum = 100 ∧
    (leaking.toList.map UInt64.toNat).sum = 100 := by decide +kernel

theorem table_bounds (i : Nat) (hi : i < 8) :
    0 < healthy[i]!.toInt64.toInt ∧ healthy[i]!.toInt64.toInt ≤ 100 ∧
    0 < leaking[i]!.toInt64.toInt ∧ leaking[i]!.toInt64.toInt ≤ 100 := by
  interval_cases i <;> decide +kernel

theorem factor_pos {i : Nat} (hi : i < 8) : 0 < factor i := by
  obtain ⟨hg, _, hl, _⟩ := table_bounds i hi
  exact div_pos (by exact_mod_cast hl) (by exact_mod_cast hg)

theorem odds_pos (h : Histogram) {k : Nat} (hk : k ≤ 8) : 0 < odds h k := by
  induction k with
  | zero => norm_num [odds]
  | succ k ih =>
    exact mul_pos (ih (by omega)) (pow_pos (factor_pos (by omega)) _)

theorem frequency_eq (h : Histogram) (r : Pattern) :
    frequency h r.val = h[r.val] := by
  simp [frequency, Vector.getD, Array.getD, r.isLt, h.size_toArray]

theorem histogram_counts (xs : List Pattern) (h : Histogram) (r : Pattern) :
    (xs.foldl observe h)[r.val] = h[r.val] + xs.count r := by
  induction xs generalizing h with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons, ih, List.count_cons]
    by_cases ha : a = r
    · subst a
      simp [observe, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · have hn : a.val ≠ r.val := fun he => ha (Fin.ext he)
      simp [observe, ha, hn]

theorem histogram_perm {xs ys : List Pattern} (hp : xs.Perm ys) :
    xs.foldl observe empty = ys.foldl observe empty := by
  apply Vector.ext
  intro i hi
  have hc := hp.count_eq (⟨i, hi⟩ : Pattern)
  exact (histogram_counts xs empty ⟨i, hi⟩).trans
    ((congrArg (fun n => empty[i] + n) hc).trans (histogram_counts ys empty ⟨i, hi⟩).symm)

theorem odds_eq_product (h : Histogram) (k : Nat) :
    odds h k = 1 / 9 * ∏ i ∈ Finset.range k, factor i ^ frequency h i := by
  induction k with
  | zero => simp [odds]
  | succ k ih => rw [odds, ih, Finset.prod_range_succ, mul_assoc]

/-- Streaming the file has the same odds as applying Bayes' likelihood ratio to each row. -/
theorem odds_rows (xs : List Pattern) :
    odds (xs.foldl observe empty) 8 = 1 / 9 * (xs.map (fun r => factor r.val)).prod := by
  rw [odds_eq_product, ← Fin.prod_univ_eq_prod_range]
  congr 1
  simp only [frequency_eq, histogram_counts, empty, Vector.getElem_replicate, Nat.zero_add]
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.count_cons, List.map_cons, List.prod_cons]
    simp_rw [pow_add]
    have single : (∏ i : Pattern, factor i.val ^ (if a == i then 1 else 0 : Nat)) =
        factor a.val := by
      rw [Finset.prod_eq_single a]
      · simp
      · intro b _ hba
        simp [Ne.symm hba]
      · simp
    rw [Finset.prod_mul_distrib, ih, single, mul_comm]

/-- Probability of the ordered observations under one fixed pump condition. -/
def likelihood (table : Array UInt64) (xs : List Pattern) : ℚ :=
  (xs.map (fun r => (table[r.val]!.toInt64.toInt : ℚ) / 100)).prod

private theorem likelihood_pos (table : Array UInt64)
    (ht : ∀ r : Pattern, 0 < table[r.val]!.toInt64.toInt) (xs : List Pattern) :
    0 < likelihood table xs := by
  induction xs with
  | nil => simp [likelihood]
  | cons a xs ih =>
    exact mul_pos (div_pos (by exact_mod_cast ht a) (by norm_num)) ih

theorem posterior_bayes (xs : List Pattern) :
    exactPosterior (xs.foldl observe empty) =
      likelihood leaking xs / (9 * likelihood healthy xs + likelihood leaking xs) := by
  have hr (ys : List Pattern) : (ys.map (fun r => factor r.val)).prod =
      likelihood leaking ys / likelihood healthy ys := by
    induction ys with
    | nil => simp [likelihood]
    | cons a ys ih =>
      change factor a.val * (ys.map (fun r => factor r.val)).prod =
        (_ / 100 * likelihood leaking ys) / (_ / 100 * likelihood healthy ys)
      rw [ih, ← div_mul_div_comm]
      rw [div_div_div_comm (a := (leaking[a.val]!.toInt64.toInt : ℚ))
        (b := 100) (c := (healthy[a.val]!.toInt64.toInt : ℚ)) (d := 100)]
      norm_num [factor]
  rw [exactPosterior, odds_rows, hr]
  have g := likelihood_pos healthy (fun r => (table_bounds r.val r.isLt).1) xs
  have l := likelihood_pos leaking (fun r => (table_bounds r.val r.isLt).2.2.1) xs
  field_simp

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

/-- The two likelihood assumptions specify independent cycles given the condition.
The three readings within a cycle have the joint distribution in the table. -/
theorem posterior_conditional {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (fault seen : Set Ω)
    (hf : MeasurableSet fault) (hs : MeasurableSet seen) (xs : List Pattern)
    (prior : μ.real fault = 1 / 10)
    (leakLaw : μ[seen | fault].toReal = (likelihood leaking xs : ℝ))
    (healthyLaw : μ[seen | faultᶜ].toReal = (likelihood healthy xs : ℝ)) :
    (exactPosterior (xs.foldl observe empty) : ℝ) = μ[fault | seen].toReal := by
  have complement := probReal_compl_eq_one_sub (μ := μ) hf
  change (μ faultᶜ).toReal = 1 - (μ fault).toReal at complement
  change (μ fault).toReal = 1 / 10 at prior
  have total := congrArg ENNReal.toReal (cond_add_cond_compl_eq (t := seen) hf μ)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))] at total
  simp only [ENNReal.toReal_mul, leakLaw, healthyLaw, complement, prior] at total
  rw [posterior_bayes, cond_eq_inv_mul_cond_mul hs hf]
  simp only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat,
    ENNReal.toReal_mul, ENNReal.toReal_inv, leakLaw, prior, ← total]
  rw [show (likelihood leaking xs : ℝ) * (1 / 10) +
      (likelihood healthy xs : ℝ) * (1 - 1 / 10) =
      (9 * (likelihood healthy xs : ℝ) + (likelihood leaking xs : ℝ)) / 10 by ring, inv_div]
  ring

#print axioms posterior_conditional
#print axioms odds_rows

end Demos.Pump
