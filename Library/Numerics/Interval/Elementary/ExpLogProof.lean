module

public import Library.Numerics.Interval.Elementary.Accept
public import Library.Numerics.Float64.Exp.ExpTheorem
public import Library.Numerics.Float64.Exp2.Exp2Theorem
public import Library.Numerics.Float64.Exp2.Exp10Theorem
public import Library.Numerics.Float64.Tanh.Expm1Theorem
public import Library.Numerics.Float64.Log1p.Log1pTheorem
public import Library.Numerics.Float64.Log2.Log2Theorem
public import Library.Numerics.Float64.Log10.Log10Theorem

@[expose] public section

/-!
Enclosures of the exponentials and the logarithms.  Each `fI_sound` takes an accepted result and
gives the acceptance of the operand and, for every point `x` of the operand, that `x` lies in the
function's domain and that the result contains the function's value; `encloses_fI` states the
same with `Encloses`.  The exponentials increase on every real, `log (1 + x)` on `(-1, ∞)`, and
the base-2 and base-10 logarithms on `(0, ∞)`, and each result is `increasing` of the library's
values at the operand's ends, which their accuracy theorems place within one step of the
nearest-even rounding.
-/

namespace Library.Numerics.Interval

open LeanExe.ProofKit Library.Numerics.Bounds Library.Numerics.Float64
open CodeLib.IEEE64 (value Finite)

theorem exp_within (x : Float) (hx : Finite x.toBits) :
    F64SignedRounding.WithinSteps 1 (Real.exp (value x.toBits)) (Exp.exp x).toBits := by
  obtain ⟨h1, h2, h3⟩ := Exp.ExpTheorem.exp_one_step x hx
  exact F64SignedRounding.within_of_nonneg 1 _ (Real.exp_pos _).le _ h1 h2 h3

theorem expI_sound {a : Interval} (h : (expI a).status = 0) :
    a.status = 0 ∧ ∀ x, Contains a x → Contains (expI a) (Real.exp x) := by
  unfold expI expIWith at h ⊢
  exact increasing_sound h (Real.exp_monotone.monotoneOn _) (exp_within _) (exp_within _)

theorem encloses_expI {a : Interval} {x : ℝ} (ha : Encloses a x) :
    Encloses (expI a) (Real.exp x) := fun h => by
  obtain ⟨sa, hc⟩ := expI_sound h
  exact hc x (ha sa)

theorem expm1I_sound {a : Interval} (h : (expm1I a).status = 0) :
    a.status = 0 ∧ ∀ x, Contains a x → Contains (expm1I a) (Real.exp x - 1) := by
  unfold expm1I at h ⊢
  exact increasing_sound (f := fun x => Real.exp x - 1) h
    (fun _ _ _ _ hxy => by simp only; linarith [Real.exp_monotone hxy])
    (Tanh.Expm1Theorem.expm1_within_one _) (Tanh.Expm1Theorem.expm1_within_one _)

theorem encloses_expm1I {a : Interval} {x : ℝ} (ha : Encloses a x) :
    Encloses (expm1I a) (Real.exp x - 1) := fun h => by
  obtain ⟨sa, hc⟩ := expm1I_sound h
  exact hc x (ha sa)

theorem exp2I_sound {a : Interval} (h : (exp2I a).status = 0) :
    a.status = 0 ∧ ∀ x, Contains a x → Contains (exp2I a) ((2 : ℝ) ^ x) := by
  unfold exp2I exp2IWith at h ⊢
  exact increasing_sound (f := fun x => (2 : ℝ) ^ x) h
    (fun _ _ _ _ hxy => Real.rpow_le_rpow_of_exponent_le (by norm_num) hxy)
    (Exp2.Exp2Theorem.exp2_within _) (Exp2.Exp2Theorem.exp2_within _)

theorem encloses_exp2I {a : Interval} {x : ℝ} (ha : Encloses a x) :
    Encloses (exp2I a) ((2 : ℝ) ^ x) := fun h => by
  obtain ⟨sa, hc⟩ := exp2I_sound h
  exact hc x (ha sa)

theorem exp10I_sound {a : Interval} (h : (exp10I a).status = 0) :
    a.status = 0 ∧ ∀ x, Contains a x → Contains (exp10I a) ((10 : ℝ) ^ x) := by
  unfold exp10I exp10IWith at h ⊢
  exact increasing_sound (f := fun x => (10 : ℝ) ^ x) h
    (fun _ _ _ _ hxy => Real.rpow_le_rpow_of_exponent_le (by norm_num) hxy)
    (Exp2.Exp10Theorem.exp10_within _) (Exp2.Exp10Theorem.exp10_within _)

theorem encloses_exp10I {a : Interval} {x : ℝ} (ha : Encloses a x) :
    Encloses (exp10I a) ((10 : ℝ) ^ x) := fun h => by
  obtain ⟨sa, hc⟩ := exp10I_sound h
  exact hc x (ha sa)

/-- An accepted `log1pI` comes from an operand above -1. -/
theorem log1pI_sound {a : Interval} (h : (log1pI a).status = 0) :
    a.status = 0 ∧ ∀ x, Contains a x → -1 < x ∧ Contains (log1pI a) (Real.log (1 + x)) := by
  unfold log1pI at h ⊢
  by_cases hp : -1.0 < a.lo
  · rw [ite_eq_left hp] at h ⊢
    refine ⟨increasing_status h, fun x hx => ?_⟩
    obtain ⟨-, f1, -, x1, x2⟩ := id hx
    have lo1 : -1 < value a.lo.toBits := by
      rw [← neg_one_value.2]; exact (lt_iff_value neg_one_value.1 f1).mp hp
    have hi1 : -1 < value a.hi.toBits := by linarith
    refine ⟨by linarith, (increasing_sound (f := fun x => Real.log (1 + x)) h ?_
      (fun f => Log1p.Log1pTheorem.log1p_within_one _ f lo1)
      (fun f => Log1p.Log1pTheorem.log1p_within_one _ f hi1)).2 x hx⟩
    intro u hu v _ huv
    exact Real.log_le_log (by linarith [hu.1]) (by linarith)
  · rw [ite_eq_right hp] at h
    exact absurd h (by decide)

theorem encloses_log1pI {a : Interval} {x : ℝ} (ha : Encloses a x) :
    Encloses (log1pI a) (Real.log (1 + x)) := fun h => by
  obtain ⟨sa, hc⟩ := log1pI_sound h
  exact (hc x (ha sa)).2

/-- An accepted `log2I` comes from an operand above 0. -/
theorem log2I_sound {a : Interval} (h : (log2I a).status = 0) :
    a.status = 0 ∧ ∀ x, Contains a x → 0 < x ∧ Contains (log2I a) (Real.logb 2 x) := by
  unfold log2I log2IWith at h ⊢
  by_cases hp : 0 < a.lo
  · rw [ite_eq_left hp] at h ⊢
    refine ⟨increasing_status h, fun x hx => ?_⟩
    obtain ⟨-, f1, -, x1, x2⟩ := id hx
    have lo0 := pos_of_lo hp f1
    have hi0 : 0 < value a.hi.toBits := by linarith
    refine ⟨by linarith, (increasing_sound (f := Real.logb 2) h ?_
      (fun f => Log2.Log2Theorem.log2_within_one _ f lo0)
      (fun f => Log2.Log2Theorem.log2_within_one _ f hi0)).2 x hx⟩
    intro u hu v _ huv
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith [hu.1]) huv
  · rw [ite_eq_right hp] at h
    exact absurd h (by decide)

theorem encloses_log2I {a : Interval} {x : ℝ} (ha : Encloses a x) :
    Encloses (log2I a) (Real.logb 2 x) := fun h => by
  obtain ⟨sa, hc⟩ := log2I_sound h
  exact (hc x (ha sa)).2

/-- An accepted `log10I` comes from an operand above 0. -/
theorem log10I_sound {a : Interval} (h : (log10I a).status = 0) :
    a.status = 0 ∧ ∀ x, Contains a x → 0 < x ∧ Contains (log10I a) (Real.logb 10 x) := by
  unfold log10I at h ⊢
  by_cases hp : 0 < a.lo
  · rw [ite_eq_left hp] at h ⊢
    refine ⟨increasing_status h, fun x hx => ?_⟩
    obtain ⟨-, f1, -, x1, x2⟩ := id hx
    have lo0 := pos_of_lo hp f1
    have hi0 : 0 < value a.hi.toBits := by linarith
    refine ⟨by linarith, (increasing_sound (f := Real.logb 10) h ?_
      (fun f => Log10.Log10Theorem.log10_within_one _ f lo0)
      (fun f => Log10.Log10Theorem.log10_within_one _ f hi0)).2 x hx⟩
    intro u hu v _ huv
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith [hu.1]) huv
  · rw [ite_eq_right hp] at h
    exact absurd h (by decide)

theorem encloses_log10I {a : Interval} {x : ℝ} (ha : Encloses a x) :
    Encloses (log10I a) (Real.logb 10 x) := fun h => by
  obtain ⟨sa, hc⟩ := log10I_sound h
  exact (hc x (ha sa)).2

/-! ### Acceptance -/

/-- `expI` accepts an operand that contains a point and on which `exp` stays at most
`2 ^ 1023`. -/
theorem expI_accepted {a : Interval} {x : ℝ} (hx : Contains a x)
    (hb : ∀ t, value a.lo.toBits ≤ t → t ≤ value a.hi.toBits → |Real.exp t| ≤ 2 ^ 1023) :
    (expI a).status = 0 := by
  unfold expI expIWith
  exact increasing_accepted_on (f := Real.exp) hx (exp_within _) (exp_within _) hb

theorem expm1I_accepted {a : Interval} {x : ℝ} (hx : Contains a x)
    (hb : ∀ t, value a.lo.toBits ≤ t → t ≤ value a.hi.toBits → |Real.exp t - 1| ≤ 2 ^ 1023) :
    (expm1I a).status = 0 := by
  unfold expm1I
  exact increasing_accepted_on (f := fun t => Real.exp t - 1) hx
    (Tanh.Expm1Theorem.expm1_within_one _) (Tanh.Expm1Theorem.expm1_within_one _) hb

theorem exp2I_accepted {a : Interval} {x : ℝ} (hx : Contains a x)
    (hb : ∀ t, value a.lo.toBits ≤ t → t ≤ value a.hi.toBits → |(2 : ℝ) ^ t| ≤ 2 ^ 1023) :
    (exp2I a).status = 0 := by
  unfold exp2I exp2IWith
  exact increasing_accepted_on (f := fun t => (2 : ℝ) ^ t) hx
    (Exp2.Exp2Theorem.exp2_within _) (Exp2.Exp2Theorem.exp2_within _) hb

theorem exp10I_accepted {a : Interval} {x : ℝ} (hx : Contains a x)
    (hb : ∀ t, value a.lo.toBits ≤ t → t ≤ value a.hi.toBits → |(10 : ℝ) ^ t| ≤ 2 ^ 1023) :
    (exp10I a).status = 0 := by
  unfold exp10I exp10IWith
  exact increasing_accepted_on (f := fun t => (10 : ℝ) ^ t) hx
    (Exp2.Exp10Theorem.exp10_within _) (Exp2.Exp10Theorem.exp10_within _) hb

/-- `log1pI` accepts an operand above -1 that contains a point and on which `log (1 + x)` stays
at most `2 ^ 1023` in magnitude. -/
theorem log1pI_accepted {a : Interval} {x : ℝ} (hx : Contains a x) (hd : -1 < value a.lo.toBits)
    (hb : ∀ t, value a.lo.toBits ≤ t → t ≤ value a.hi.toBits → |Real.log (1 + t)| ≤ 2 ^ 1023) :
    (log1pI a).status = 0 := by
  have hp : -1.0 < a.lo :=
    (lt_iff_value neg_one_value.1 hx.2.1).mpr (by rw [neg_one_value.2]; exact hd)
  unfold log1pI
  rw [ite_eq_left hp]
  have hh : -1 < value a.hi.toBits := hd.trans_le (hx.2.2.2.1.trans hx.2.2.2.2)
  exact increasing_accepted_on (f := fun t => Real.log (1 + t)) hx
    (fun f => Log1p.Log1pTheorem.log1p_within_one _ f hd)
    (fun f => Log1p.Log1pTheorem.log1p_within_one _ f hh) hb

/-- `log2I` accepts an operand above 0 that contains a point and on which `logb 2` stays at most
`2 ^ 1023` in magnitude. -/
theorem log2I_accepted {a : Interval} {x : ℝ} (hx : Contains a x) (hd : 0 < value a.lo.toBits)
    (hb : ∀ t, value a.lo.toBits ≤ t → t ≤ value a.hi.toBits → |Real.logb 2 t| ≤ 2 ^ 1023) :
    (log2I a).status = 0 := by
  have hp : 0 < a.lo := (lt_iff_value zero_value.1 hx.2.1).mpr (by rw [zero_value.2]; exact hd)
  unfold log2I log2IWith
  rw [ite_eq_left hp]
  have hh : 0 < value a.hi.toBits := hd.trans_le (hx.2.2.2.1.trans hx.2.2.2.2)
  exact increasing_accepted_on (f := Real.logb 2) hx
    (fun f => Log2.Log2Theorem.log2_within_one _ f hd)
    (fun f => Log2.Log2Theorem.log2_within_one _ f hh) hb

theorem log10I_accepted {a : Interval} {x : ℝ} (hx : Contains a x) (hd : 0 < value a.lo.toBits)
    (hb : ∀ t, value a.lo.toBits ≤ t → t ≤ value a.hi.toBits → |Real.logb 10 t| ≤ 2 ^ 1023) :
    (log10I a).status = 0 := by
  have hp : 0 < a.lo := (lt_iff_value zero_value.1 hx.2.1).mpr (by rw [zero_value.2]; exact hd)
  unfold log10I
  rw [ite_eq_left hp]
  have hh : 0 < value a.hi.toBits := hd.trans_le (hx.2.2.2.1.trans hx.2.2.2.2)
  exact increasing_accepted_on (f := Real.logb 10) hx
    (fun f => Log10.Log10Theorem.log10_within_one _ f hd)
    (fun f => Log10.Log10Theorem.log10_within_one _ f hh) hb

/-! ### Statuses -/

/-- Each function returns status 0 or 1, never the status 2 of the empty set. -/
theorem expI_status (a : Interval) : (expI a).status = 0 ∨ (expI a).status = 1 := by
  unfold expI expIWith increasing; exact join_status_01 _ _ _

theorem expm1I_status (a : Interval) : (expm1I a).status = 0 ∨ (expm1I a).status = 1 := by
  unfold expm1I increasing; exact join_status_01 _ _ _

theorem exp2I_status (a : Interval) : (exp2I a).status = 0 ∨ (exp2I a).status = 1 := by
  unfold exp2I exp2IWith increasing; exact join_status_01 _ _ _

theorem exp10I_status (a : Interval) : (exp10I a).status = 0 ∨ (exp10I a).status = 1 := by
  unfold exp10I exp10IWith increasing; exact join_status_01 _ _ _

theorem log1pI_status (a : Interval) : (log1pI a).status = 0 ∨ (log1pI a).status = 1 := by
  unfold log1pI increasing; split_ifs
  · exact join_status_01 _ _ _
  · exact Or.inr rfl

theorem log2I_status (a : Interval) : (log2I a).status = 0 ∨ (log2I a).status = 1 := by
  unfold log2I log2IWith increasing; split_ifs
  · exact join_status_01 _ _ _
  · exact Or.inr rfl

theorem log10I_status (a : Interval) : (log10I a).status = 0 ∨ (log10I a).status = 1 := by
  unfold log10I increasing; split_ifs
  · exact join_status_01 _ _ _
  · exact Or.inr rfl

#print axioms expI_sound
#print axioms encloses_expI
#print axioms expm1I_sound
#print axioms encloses_expm1I
#print axioms exp2I_sound
#print axioms encloses_exp2I
#print axioms exp10I_sound
#print axioms encloses_exp10I
#print axioms log1pI_sound
#print axioms encloses_log1pI
#print axioms log2I_sound
#print axioms encloses_log2I
#print axioms log10I_sound
#print axioms encloses_log10I
#print axioms expI_accepted
#print axioms expm1I_accepted
#print axioms exp2I_accepted
#print axioms exp10I_accepted
#print axioms log1pI_accepted
#print axioms log2I_accepted
#print axioms log10I_accepted

end Library.Numerics.Interval
