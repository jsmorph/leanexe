module

public import Library.Numerics.Interval.Elementary.Accept
public import Library.Numerics.Float64.Erf.ErfOdd
public import Library.Numerics.Float64.Erfc.ErfcTheorem

@[expose] public section

/-!
Enclosures of the error function, which increases, and of the complementary error function,
which decreases, on every real, with `LeanExe.ProofKit.RealErf.erf` and
`LeanExe.ProofKit.RealErf.erfc` as the real functions.
-/

namespace Library.Numerics.Interval

open LeanExe.ProofKit Library.Numerics.Bounds Library.Numerics.Float64
open CodeLib.IEEE64 (value Finite)

theorem erfc_antitone : Antitone RealErf.erfc := fun a b h => by
  unfold RealErf.erfc
  linarith [RealErf.erf_strictMono.monotone h]

theorem erfI_sound {a : Interval} (h : (erfI a).status = 0) :
    a.status = 0 ∧ ∀ x, Contains a x → Contains (erfI a) (RealErf.erf x) := by
  unfold erfI erfIWith at h ⊢
  exact increasing_sound h (RealErf.erf_strictMono.monotone.monotoneOn _)
    (Erf.ErfOdd.erfWith_within_one _) (Erf.ErfOdd.erfWith_within_one _)

theorem encloses_erfI {a : Interval} {x : ℝ} (ha : Encloses a x) :
    Encloses (erfI a) (RealErf.erf x) := fun h => by
  obtain ⟨sa, hc⟩ := erfI_sound h
  exact hc x (ha sa)

theorem erfcI_sound {a : Interval} (h : (erfcI a).status = 0) :
    a.status = 0 ∧ ∀ x, Contains a x → Contains (erfcI a) (RealErf.erfc x) := by
  unfold erfcI erfcIWith at h ⊢
  exact decreasing_sound h (erfc_antitone.antitoneOn _)
    (Erfc.ErfcTheorem.erfc_within_one _) (Erfc.ErfcTheorem.erfc_within_one _)

theorem encloses_erfcI {a : Interval} {x : ℝ} (ha : Encloses a x) :
    Encloses (erfcI a) (RealErf.erfc x) := fun h => by
  obtain ⟨sa, hc⟩ := erfcI_sound h
  exact hc x (ha sa)

/-! ### Acceptance -/

theorem abs_erf_le_one (t : ℝ) : |RealErf.erf t| ≤ 1 := by
  have h1 := RealErf.erf_lt_one t
  have h2 := RealErf.erf_lt_one (-t)
  rw [RealErf.erf_neg] at h2
  exact abs_le.mpr ⟨by linarith, h1.le⟩

/-- `erfI` accepts every operand that contains a point. -/
theorem erfI_accepted {a : Interval} {x : ℝ} (hx : Contains a x) : (erfI a).status = 0 := by
  unfold erfI erfIWith
  exact increasing_accepted_on (f := RealErf.erf) hx (Erf.ErfOdd.erfWith_within_one _)
    (Erf.ErfOdd.erfWith_within_one _)
    fun t _ _ => small_le_top ((abs_erf_le_one t).trans (by norm_num))

/-- `erfcI` accepts every operand that contains a point. -/
theorem erfcI_accepted {a : Interval} {x : ℝ} (hx : Contains a x) : (erfcI a).status = 0 := by
  unfold erfcI erfcIWith
  refine decreasing_accepted_on (f := RealErf.erfc) hx (Erfc.ErfcTheorem.erfc_within_one _)
    (Erfc.ErfcTheorem.erfc_within_one _) fun t _ _ => small_le_top ?_
  have := abs_le.mp (abs_erf_le_one t)
  unfold RealErf.erfc
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### Statuses -/

theorem erfI_status (a : Interval) : (erfI a).status = 0 ∨ (erfI a).status = 1 := by
  unfold erfI erfIWith increasing; exact join_status_01 _ _ _

theorem erfcI_status (a : Interval) : (erfcI a).status = 0 ∨ (erfcI a).status = 1 := by
  unfold erfcI erfcIWith decreasing; exact join_status_01 _ _ _

#print axioms erfI_sound
#print axioms encloses_erfI
#print axioms erfcI_sound
#print axioms encloses_erfcI
#print axioms erfI_accepted
#print axioms erfcI_accepted

end Library.Numerics.Interval
