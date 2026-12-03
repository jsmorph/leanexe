module

public import Library.Numerics.Float64.LogSumExp.LogSumExpTheorem
public import Library.Numerics.Float64.Log1p.Log1pTheoremSpecial

@[expose] public section

/-!
The programs meet their specifications.  The accuracy parts come from
`LogisticTheorem`, `Log1pexpTheorem`, and `LogSumExpTheorem`.  At an infinite `x`, `-|x|` is
negative infinity and the exponential returns 0, so the logistic function computes `1 / (1 + 0)`
or `0 / (1 + 0)` and `log1pexp` computes `x + log1p 0` or `log1p 0`; at a NaN every operation
returns the canonical NaN.  `logsumexp` returns the canonical NaN when `scan` reports a NaN, and
otherwise the largest element when that is an infinity.
-/

namespace Library.Numerics.Float64.LogSumExp.SpecTheorem

open CodeLib.IEEE64 LeanExe.ProofKit StepError LogSumExpLoops Spec

set_option exponentiation.threshold 4096

theorem neg_abs_inf (x : Float)
    (h : x.toBits = 0x7FF0000000000000 ∨ x.toBits = 0xFFF0000000000000) :
    (-x.abs).toBits = 0xFFF0000000000000 := by
  rw [F64Bits.toBits_neg, F64Bits.toBits_abs]
  rcases h with h | h <;> rw [h] <;> decide

theorem neg_abs_nan (x : Float) (h : Wasm.IEEE64.isNaN x.toBits = true) :
    Wasm.IEEE64.isNaN (-x.abs).toBits = true := by
  rw [F64Bits.toBits_neg, F64Sign.sub_negZero, F64Bits.toBits_abs]
  have ha : Wasm.IEEE64.isNaN (Wasm.IEEE64.abs x.toBits) = true := by
    obtain ⟨he, hf, -⟩ := F64Sign.fields_abs x.toBits
    unfold Wasm.IEEE64.isNaN at h ⊢
    rw [he, hf]; exact h
  rw [ha, ite_eq_left rfl]
  decide

theorem exp_inf (x : Float) (h : x.toBits = 0x7FF0000000000000 ∨ x.toBits = 0xFFF0000000000000) :
    Exp.exp (-x.abs) = 0.0 :=
  exp_neg_inf _ _ (neg_abs_inf x h)

theorem exp_nan' (x : Float) (h : Wasm.IEEE64.isNaN x.toBits = true) :
    (Exp.exp (-x.abs)).toBits = Wasm.IEEE64.canonicalNaN :=
  exp_nan _ _ (neg_abs_nan x h)

theorem logistic_spec (x : Float) : Logistic x (logistic x) := by
  refine ⟨LogisticTheorem.logistic_within x, LogisticTheorem.logistic_within_nonneg x,
    fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [LogisticTheorem.logistic_eq, exp_inf x (Or.inl h)]
    have hlt : ¬ x < 0.0 := by rw [F64Bits.lt_iff, h, zero_bits]; decide
    rw [ite_eq_right hlt, F64Bits.toBits_div, F64Bits.toBits_add, one_bits, zero_bits]
    decide +kernel
  · rw [LogisticTheorem.logistic_eq, exp_inf x (Or.inr h)]
    have hlt : x < 0.0 := by rw [F64Bits.lt_iff, h, zero_bits]; decide
    rw [ite_eq_left hlt, F64Bits.toBits_div, F64Bits.toBits_add, one_bits, zero_bits]
    decide +kernel
  · rw [LogisticTheorem.logistic_eq]
    have hlt : ¬ x < 0.0 := by
      rw [F64Bits.lt_iff]; simp [Wasm.IEEE64.lt, h]
    rw [ite_eq_right hlt, F64Bits.toBits_div, F64Bits.toBits_add, exp_nan' x h]
    simp [Wasm.IEEE64.add, Wasm.IEEE64.div, Wasm.IEEE64.canonicalNaN, Wasm.IEEE64.isNaN,
      Wasm.IEEE64.exponent, Wasm.IEEE64.fraction]

theorem log1pexp_spec (x : Float) : Log1pexp x (log1pexp x) := by
  have hl0 (h : x.toBits = 0x7FF0000000000000 ∨ x.toBits = 0xFFF0000000000000) :
      (Log1p.log1p (Exp.exp (-x.abs))).toBits = 0 := by
    rw [exp_inf x h]
    exact Log1p.Log1pTheoremSpecial.log1p_zero _ zero_bits
  refine ⟨Log1pexpTheorem.log1pexp_within x, Log1pexpTheorem.log1pexp_within_nonpos x,
    fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [Log1pexpTheorem.log1pexp_eq]
    have hle : ¬ x ≤ 0.0 := by rw [F64Bits.le_iff, h, zero_bits]; decide
    rw [ite_eq_right hle, F64Bits.toBits_add, hl0 (Or.inl h), h]
    decide
  · rw [Log1pexpTheorem.log1pexp_eq]
    have hle : x ≤ 0.0 := by rw [F64Bits.le_iff, h, zero_bits]; decide
    rw [ite_eq_left hle]
    exact hl0 (Or.inr h)
  · rw [Log1pexpTheorem.log1pexp_eq]
    have hle : ¬ x ≤ 0.0 := by
      rw [F64Bits.le_iff]; simp [Wasm.IEEE64.le, h]
    rw [ite_eq_right hle, F64Bits.toBits_add]
    simp [Wasm.IEEE64.add, h]

/-- A word that is neither a NaN nor finite is an infinity. -/
theorem infinite_cases (w : UInt64) (hn : Wasm.IEEE64.isNaN w = false) (hf : ¬ Finite w) :
    w = 0x7FF0000000000000 ∨ w = 0xFFF0000000000000 := by
  have hw := w.toNat_lt
  unfold CodeLib.IEEE64.Finite Wasm.IEEE64.isFinite at hf
  unfold Wasm.IEEE64.isNaN at hn
  simp only [Wasm.IEEE64.exponent, Wasm.IEEE64.fraction, bne_iff_ne, ne_eq, Decidable.not_not,
    Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hf hn
  rcases hn with hn | hn
  · exact absurd hf hn
  · have : w.toNat = 0x7FF0000000000000 ∨ w.toNat = 0xFFF0000000000000 := by omega
    rcases this with h | h
    · exact Or.inl (UInt64.toNat_inj.mp h)
    · exact Or.inr (UInt64.toNat_inj.mp h)

theorem logsumexp_special_all (xs : Array Float) (hn : xs.size < 2 ^ 64) :
    ((∃ j < xs.size, Wasm.IEEE64.isNaN xs[j]!.toBits = true) →
        (logsumexp xs).toBits = Wasm.IEEE64.canonicalNaN) ∧
      ((∀ j < xs.size, Wasm.IEEE64.isNaN xs[j]!.toBits = false) →
        (∃ j < xs.size, xs[j]!.toBits = 0x7FF0000000000000) →
          (logsumexp xs).toBits = 0x7FF0000000000000) ∧
      ((∀ j < xs.size, xs[j]!.toBits = 0xFFF0000000000000) →
        (logsumexp xs).toBits = 0xFFF0000000000000) := by
  obtain ⟨h1, h2⟩ := scan_inv xs hn
  have hnanb : (Float.ofBits 0x7FF8000000000000).toBits = Wasm.IEEE64.canonicalNaN := by
    rw [F64Bits.toBits_ofBits]; decide
  have hval (hno : ∀ j < xs.size, Wasm.IEEE64.isNaN xs[j]!.toBits = false)
      (hinf : (scan xs).1.toBits = 0xFFF0000000000000 ∨ (scan xs).1.toBits = 0x7FF0000000000000) :
      logsumexp xs = (scan xs).1 := by
    have hb : (scan xs).2 = false := by
      cases hc : (scan xs).2
      · rfl
      · obtain ⟨j, hj, hjn⟩ := h1.mp hc
        rw [hno j hj] at hjn
        exact absurd hjn (by simp)
    have hm1 : ((scan xs).1.toBits == 0xFFF0000000000000 ||
        (scan xs).1.toBits == 0x7FF0000000000000) = true := by
      rcases hinf with h | h <;> simp [h]
    simp only [logsumexp, logsumexpWith, hb, hm1, Bool.false_eq_true, ite_false, ite_true]
  refine ⟨fun h => ?_, fun hno hpos => ?_, fun hall => ?_⟩
  · have hb : (scan xs).2 = true := h1.mpr h
    simp only [logsumexp, logsumexpWith, hb, ite_true]
    exact hnanb
  · obtain ⟨ha, hor, hle⟩ := h2 hno
    obtain ⟨j, hj, hjp⟩ := hpos
    have hv := hle j hj
    rw [hjp, F64FullStep.infinity_value] at hv
    have hfin : ¬ Finite (scan xs).1.toBits := fun hf => by
      have := (abs_lt.mp (abs_value_lt _ hf)).2; linarith
    have hpinf : (scan xs).1.toBits = 0x7FF0000000000000 := by
      rcases infinite_cases _ ha hfin with h | h
      · exact h
      · rw [h, value_neg_inf] at hv
        have : (0 : ℝ) < 2 ^ 1024 := by positivity
        linarith
    rw [hval hno (Or.inr hpinf), hpinf]
  · have hno : ∀ j < xs.size, Wasm.IEEE64.isNaN xs[j]!.toBits = false := fun j hj => by
      rw [hall j hj]; decide
    obtain ⟨-, hor, -⟩ := h2 hno
    have hninf : (scan xs).1.toBits = 0xFFF0000000000000 := by
      rcases hor with h | ⟨j, hj, hje⟩
      · exact h
      · rw [hje]; exact hall j hj
    rw [hval hno (Or.inl hninf), hninf]

theorem logsumexp_spec (xs : Array Float) : LogSumExp xs (logsumexp xs) :=
  ⟨fun hn => LogSumExpTheorem.logsumexp_error xs hn, fun hn => LogSumExpTheorem.logsumexp_within xs hn,
    fun hn => (logsumexp_special_all xs hn).1, fun hn => (logsumexp_special_all xs hn).2.1,
    fun hn => (logsumexp_special_all xs hn).2.2⟩

end Library.Numerics.Float64.LogSumExp.SpecTheorem
