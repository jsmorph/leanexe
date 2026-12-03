module

public import Library.Numerics.Interval.Elementary.Accept
public import Library.Numerics.Float64.Atan.AtanTheorem
public import Library.Numerics.Float64.Asin.AsinTheorem
public import Library.Numerics.Float64.Asin.AcosTheorem

@[expose] public section

/-!
Enclosures of the arctangent, the arcsine, and the arccosine.  The arctangent increases on every
real.  The arcsine increases and the arccosine decreases on `[-1, 1]`, and `asinI` and `acosI`
reject an operand that leaves it, so an accepted result gives `-1 ≤ x ≤ 1` for every point `x` of
the operand.
-/

namespace Library.Numerics.Interval

open LeanExe.ProofKit Library.Numerics.Bounds Library.Numerics.Float64
open CodeLib.IEEE64 (value Finite)

theorem atanI_sound {a : Interval} (h : (atanI a).status = 0) :
    a.status = 0 ∧ ∀ x, Contains a x → Contains (atanI a) (Real.arctan x) := by
  unfold atanI at h ⊢
  exact increasing_sound h (Real.arctan_strictMono.monotone.monotoneOn _)
    (Atan.AtanTheorem.atan_within_one _) (Atan.AtanTheorem.atan_within_one _)

theorem encloses_atanI {a : Interval} {x : ℝ} (ha : Encloses a x) :
    Encloses (atanI a) (Real.arctan x) := fun h => by
  obtain ⟨sa, hc⟩ := atanI_sound h
  exact hc x (ha sa)

/-- The ends of an operand that passes the test of `asinI` and `acosI` lie in `[-1, 1]` when it
contains a point. -/
theorem unit_ends {a : Interval} {x : ℝ} (hx : Contains a x)
    (hp : (-1.0 ≤ a.lo && a.hi ≤ 1.0) = true) :
    -1 ≤ value a.lo.toBits ∧ value a.hi.toBits ≤ 1 ∧ |value a.lo.toBits| ≤ 1 ∧
      |value a.hi.toBits| ≤ 1 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨-, f1, f2, x1, x2⟩ := hx
  have l : -1 ≤ value a.lo.toBits := by
    rw [← neg_one_value.2]; exact (le_iff_value neg_one_value.1 f1).mp hp.1
  have u : value a.hi.toBits ≤ 1 := by
    rw [← one_value.2]; exact (le_iff_value f2 one_value.1).mp hp.2
  exact ⟨l, u, abs_le.mpr ⟨l, by linarith⟩, abs_le.mpr ⟨by linarith, u⟩⟩

/-- An accepted `asinI` comes from an operand within `[-1, 1]`. -/
theorem asinI_sound {a : Interval} (h : (asinI a).status = 0) :
    a.status = 0 ∧ ∀ x, Contains a x → (-1 ≤ x ∧ x ≤ 1) ∧ Contains (asinI a) (Real.arcsin x) := by
  unfold asinI at h ⊢
  by_cases hp : (-1.0 ≤ a.lo && a.hi ≤ 1.0) = true
  · rw [ite_eq_left hp] at h ⊢
    refine ⟨increasing_status h, fun x hx => ?_⟩
    obtain ⟨l, u, al, au⟩ := unit_ends hx hp
    refine ⟨⟨l.trans hx.2.2.2.1, hx.2.2.2.2.trans u⟩, (increasing_sound h
      (Real.monotone_arcsin.monotoneOn _) (fun f => Asin.AsinTheorem.asin_within_one _ f al)
      (fun f => Asin.AsinTheorem.asin_within_one _ f au)).2 x hx⟩
  · rw [ite_eq_right hp] at h
    exact absurd h (by decide)

theorem encloses_asinI {a : Interval} {x : ℝ} (ha : Encloses a x) :
    Encloses (asinI a) (Real.arcsin x) := fun h => by
  obtain ⟨sa, hc⟩ := asinI_sound h
  exact (hc x (ha sa)).2

theorem arccos_antitone : Antitone Real.arccos := fun _ _ h => by
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_pi_div_two_sub_arcsin]
  linarith [Real.monotone_arcsin h]

/-- An accepted `acosI` comes from an operand within `[-1, 1]`. -/
theorem acosI_sound {a : Interval} (h : (acosI a).status = 0) :
    a.status = 0 ∧ ∀ x, Contains a x → (-1 ≤ x ∧ x ≤ 1) ∧ Contains (acosI a) (Real.arccos x) := by
  unfold acosI at h ⊢
  by_cases hp : (-1.0 ≤ a.lo && a.hi ≤ 1.0) = true
  · rw [ite_eq_left hp] at h ⊢
    refine ⟨decreasing_status h, fun x hx => ?_⟩
    obtain ⟨l, u, al, au⟩ := unit_ends hx hp
    refine ⟨⟨l.trans hx.2.2.2.1, hx.2.2.2.2.trans u⟩, (decreasing_sound h
      (arccos_antitone.antitoneOn _) (fun f => Asin.AcosTheorem.acos_within_one _ f al)
      (fun f => Asin.AcosTheorem.acos_within_one _ f au)).2 x hx⟩
  · rw [ite_eq_right hp] at h
    exact absurd h (by decide)

theorem encloses_acosI {a : Interval} {x : ℝ} (ha : Encloses a x) :
    Encloses (acosI a) (Real.arccos x) := fun h => by
  obtain ⟨sa, hc⟩ := acosI_sound h
  exact (hc x (ha sa)).2

/-! ### Acceptance -/

/-- `atanI` accepts every operand that contains a point. -/
theorem atanI_accepted {a : Interval} {x : ℝ} (hx : Contains a x) : (atanI a).status = 0 := by
  unfold atanI
  refine increasing_accepted_on (f := Real.arctan) hx (Atan.AtanTheorem.atan_within_one _)
    (Atan.AtanTheorem.atan_within_one _) fun t _ _ => small_le_top ?_
  have := Real.pi_le_four
  exact abs_le.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan t],
    by linarith [Real.arctan_lt_pi_div_two t]⟩

/-- `asinI` accepts every operand within `[-1, 1]` that contains a point. -/
theorem asinI_accepted {a : Interval} {x : ℝ} (hx : Contains a x)
    (hd : -1 ≤ value a.lo.toBits ∧ value a.hi.toBits ≤ 1) : (asinI a).status = 0 := by
  have hp : (-1.0 ≤ a.lo && a.hi ≤ 1.0) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(le_iff_value neg_one_value.1 hx.2.1).mpr (by rw [neg_one_value.2]; exact hd.1),
      (le_iff_value hx.2.2.1 one_value.1).mpr (by rw [one_value.2]; exact hd.2)⟩
  obtain ⟨-, -, al, au⟩ := unit_ends hx hp
  unfold asinI
  rw [ite_eq_left hp]
  refine increasing_accepted_on (f := Real.arcsin) hx
    (fun f => Asin.AsinTheorem.asin_within_one _ f al)
    (fun f => Asin.AsinTheorem.asin_within_one _ f au) fun t _ _ => small_le_top ?_
  have := Real.pi_le_four
  exact abs_le.mpr ⟨by linarith [Real.neg_pi_div_two_le_arcsin t],
    by linarith [Real.arcsin_le_pi_div_two t]⟩

/-- `acosI` accepts every operand within `[-1, 1]` that contains a point. -/
theorem acosI_accepted {a : Interval} {x : ℝ} (hx : Contains a x)
    (hd : -1 ≤ value a.lo.toBits ∧ value a.hi.toBits ≤ 1) : (acosI a).status = 0 := by
  have hp : (-1.0 ≤ a.lo && a.hi ≤ 1.0) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(le_iff_value neg_one_value.1 hx.2.1).mpr (by rw [neg_one_value.2]; exact hd.1),
      (le_iff_value hx.2.2.1 one_value.1).mpr (by rw [one_value.2]; exact hd.2)⟩
  obtain ⟨-, -, al, au⟩ := unit_ends hx hp
  unfold acosI
  rw [ite_eq_left hp]
  refine decreasing_accepted_on (f := Real.arccos) hx
    (fun f => Asin.AcosTheorem.acos_within_one _ f al)
    (fun f => Asin.AcosTheorem.acos_within_one _ f au) fun t _ _ => small_le_top ?_
  have := Real.pi_le_four
  exact abs_le.mpr ⟨by linarith [Real.arccos_nonneg t], by linarith [Real.arccos_le_pi t]⟩

/-! ### Statuses -/

theorem atanI_status (a : Interval) : (atanI a).status = 0 ∨ (atanI a).status = 1 := by
  unfold atanI increasing; exact join_status_01 _ _ _

theorem asinI_status (a : Interval) : (asinI a).status = 0 ∨ (asinI a).status = 1 := by
  unfold asinI increasing; split_ifs
  · exact join_status_01 _ _ _
  · exact Or.inr rfl

theorem acosI_status (a : Interval) : (acosI a).status = 0 ∨ (acosI a).status = 1 := by
  unfold acosI decreasing; split_ifs
  · exact join_status_01 _ _ _
  · exact Or.inr rfl

#print axioms atanI_sound
#print axioms encloses_atanI
#print axioms asinI_sound
#print axioms encloses_asinI
#print axioms acosI_sound
#print axioms encloses_acosI
#print axioms atanI_accepted
#print axioms asinI_accepted
#print axioms acosI_accepted

end Library.Numerics.Interval
