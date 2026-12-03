module

public import Library.Numerics.Interval.Elementary.Outward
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

#print axioms erfI_sound
#print axioms encloses_erfI
#print axioms erfcI_sound
#print axioms encloses_erfcI

end Library.Numerics.Interval
