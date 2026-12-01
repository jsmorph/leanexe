module

public import Demos.Pump.Model
public import Library.Numerics.Float64.Exp.ExpTheorem
public import Library.Numerics.Interval.FunctionsProof
public import LeanExe.Dialect.Lemmas

@[expose] public section

namespace Demos.Pump

open Library.Numerics.Interval Library.Numerics.Float64
open CodeLib.IEEE64 (value)

private theorem score_sound (h : Histogram)
    (bound : ∀ k < 8, frequency h k ≤ 2 ^ 53) :
    Encloses (scoreWith Log.logTable Log.logTable2 healthy leaking (countWords h)) (Real.log (odds h 8 : ℝ)) := by
  unfold scoreWith
  apply LeanExe.Dialect.loop_induction
    (fun k acc => Encloses acc (Real.log (odds h k : ℝ)))
  · apply encloses_logI
    apply encloses_ratio' (m := 1) (k := 9) (by decide) (by decide) (by decide) (by decide)
    norm_num [odds]
  · intro k acc hk ih
    change k < 8 at hk
    have hk' : k < h.toArray.size := by simpa using hk
    have hf : frequency h k = h.toArray[k] := frequency_eq h ⟨k, hk⟩
    have hw : (countWords h)[k]!.toInt = (frequency h k : ℤ) := by
      rw [hf]
      simp only [countWords, getElem!_pos (h.toArray.map Int64.ofNat) k
        (by simpa only [Array.size_map] using hk'), Array.getElem_map]
      apply Int64.toInt_ofNat_of_lt
      have := bound k hk
      omega
    have hc : Encloses (ofInt (countWords h)[k]!) (frequency h k : ℝ) := by
      apply encloses_ofInt
      · simpa [hw] using bound k hk
      · simp [hw]
    obtain ⟨g0, g1, l0, l1⟩ := table_bounds k hk
    have hr : Encloses (ratio leaking[k]!.toInt64 healthy[k]!.toInt64) (factor k : ℝ) := by
      apply encloses_ratio
      · omega
      · omega
      · simp [factor]
    have hstep := encloses_add ih (encloses_mul hc (encloses_logI hr))
    have go : (0 : ℝ) < (odds h k : ℝ) := by exact_mod_cast odds_pos h hk.le
    have gr : (0 : ℝ) < (factor k : ℝ) := by exact_mod_cast factor_pos hk
    simpa only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show k < 2^64 by omega),
      odds, Rat.cast_mul, Rat.cast_pow, Real.log_mul go.ne' (pow_pos gr _).ne',
      Real.log_pow] using hstep

private theorem exp_encloses {a : Interval} {x : ℝ} (ha : Encloses a x) :
    Encloses (Conjunction.expI Exp.expTable a) (Real.exp x) := fun ok => by
  have accurate (t : Float) (ht : CodeLib.IEEE64.Finite t.toBits) :
      LeanExe.ProofKit.F64SignedRounding.WithinSteps 1 (Real.exp (value t.toBits))
        (Exp.expWith Exp.expTable t).toBits := by
    obtain ⟨h₁, h₂, h₃⟩ := Exp.ExpTheorem.exp_one_step t ht
    exact LeanExe.ProofKit.F64SignedRounding.within_of_nonneg 1 _ (Real.exp_pos _).le _ h₁ h₂ h₃
  obtain ⟨sa, incl⟩ := increasing_sound (f := Real.exp) ok
    (Real.exp_monotone.monotoneOn _) (accurate _) (accurate _)
  exact incl x (ha sa)

theorem posterior_sound (h : Histogram) (bound : ∀ k < 8, frequency h k ≤ 2 ^ 53) :
    Encloses (posterior (countWords h)) (exactPosterior h : ℝ) := by
  have one : Encloses (point 1.0) 1 := fun ok => by
    simpa only [one_value.2] using (point_sound ok).2
  have hz := score_sound h bound
  have ho : (0 : ℝ) < (odds h 8 : ℝ) := by exact_mod_cast odds_pos h (by decide : 8 ≤ 8)
  dsimp only [posterior, posteriorWith]
  split
  · have e := exp_encloses hz
    simpa [exactPosterior, Real.exp_log ho] using encloses_div e (encloses_add one e)
  · have e := exp_encloses (encloses_neg hz)
    have he := encloses_div one (encloses_add one e)
    rw [Real.exp_neg, Real.exp_log ho] at he
    convert he using 1
    push_cast [exactPosterior]
    field_simp
    ring

private theorem endpoint_value (x : Float) : (endpoint x : ℝ) = value x.toBits := by
  simp [endpoint, CodeLib.IEEE64.value]

private theorem round4_mono : Monotone round4 := by
  intro a b hab
  apply Int.toNat_le_toNat
  apply Int.floor_mono (R := ℚ)
  linarith

theorem digits_correct (h : Histogram) : digits h = round4 (exactPosterior h) := by
  by_cases hb : h.toArray.all (· ≤ 2 ^ 53) = true
  · simp only [digits, certifiedDigits, hb, ↓reduceIte]
    split_ifs with hp
    · obtain ⟨ok, same⟩ := Bool.and_eq_true_iff.mp hp
      have bound (k : Nat) (hk : k < 8) : frequency h k ≤ 2 ^ 53 := by
        have hi : k < h.toArray.size := by simpa using hk
        have v := Array.all_eq_true.mp hb k hi
        rw [show frequency h k = h[k] from frequency_eq h ⟨k, hk⟩]
        exact of_decide_eq_true v
      have c := posterior_sound h bound (beq_iff_eq.mp ok)
      have lo : endpoint (posterior (countWords h)).lo ≤ exactPosterior h := by
        rw [← Rat.cast_le (K := ℝ), endpoint_value]
        exact c.2.2.2.1
      have hi : exactPosterior h ≤ endpoint (posterior (countWords h)).hi := by
        rw [← Rat.cast_le (K := ℝ), endpoint_value]
        exact c.2.2.2.2
      exact le_antisymm (round4_mono lo) ((round4_mono hi).trans_eq (beq_iff_eq.mp same).symm)
    · rfl
  · simp only [digits, certifiedDigits, ite_eq_right hb]

/-- The line kernel emits the rounding of the exact posterior after including this row. -/
theorem step_correct {line : String} {r : Pattern} (hr : readPattern line = some r)
    (h : Histogram) : step h line = some (observe h r,
      decimal (round4 (exactPosterior (observe h r)))) := by
  simp [step, hr, digits_correct]

theorem posterior_perm {xs ys : List Pattern} (hp : xs.Perm ys) :
    posterior (countWords (xs.foldl observe empty)) = posterior (countWords (ys.foldl observe empty)) :=
  congrArg (fun h => posterior (countWords h)) (histogram_perm hp)

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

/-- The actual output digits for any prefix, rounded from mathlib's conditional probability. -/
theorem digits_conditional {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (fault seen : Set Ω)
    (hf : MeasurableSet fault) (hs : MeasurableSet seen) (xs : List Pattern)
    (prior : μ.real fault = 1 / 10)
    (leakLaw : μ[seen | fault].toReal = (likelihood leaking xs : ℝ))
    (healthyLaw : μ[seen | faultᶜ].toReal = (likelihood healthy xs : ℝ)) :
    digits (xs.foldl observe empty) = ⌊10000 * μ[fault | seen].toReal + 1/2⌋.toNat := by
  rw [digits_correct, ← posterior_conditional μ fault seen hf hs xs prior leakLaw healthyLaw]
  change (⌊10000 * exactPosterior (xs.foldl observe empty) + 1/2⌋ : ℤ).toNat = _
  rw [← Rat.floor_cast (α := ℝ) (10000 * exactPosterior (xs.foldl observe empty) + 1/2)]
  push_cast
  rfl

#print axioms posterior_sound
#print axioms digits_correct
#print axioms step_correct
#print axioms posterior_perm
#print axioms digits_conditional

end Demos.Pump
