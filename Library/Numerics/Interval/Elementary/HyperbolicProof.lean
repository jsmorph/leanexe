module

public import Library.Numerics.Interval.Elementary.Outward
public import Library.Numerics.Float64.Sinh.SinhTheorem
public import Library.Numerics.Float64.Tanh.TanhMain
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
Enclosures of the hyperbolic sine and tangent, which increase on every real.  The accuracy
theorems of the library's `sinh` and `tanh` allow three steps, so `sinhI` and `tanhI` move each
value four steps outward with `increasing4`.
-/

namespace Library.Numerics.Interval

open LeanExe.ProofKit Library.Numerics.Bounds Library.Numerics.Float64
open CodeLib.IEEE64 (value Finite)

theorem tanh_monotone : Monotone Real.tanh := fun u v h => by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    div_le_div_iff₀ (Real.cosh_pos u) (Real.cosh_pos v)]
  have hs : 0 ≤ Real.sinh (v - u) := Real.sinh_nonneg_iff.mpr (by linarith)
  rw [Real.sinh_sub] at hs
  linarith

theorem sinhI_sound {a : Interval} (h : (sinhI a).status = 0) :
    a.status = 0 ∧ ∀ x, Contains a x → Contains (sinhI a) (Real.sinh x) := by
  unfold sinhI sinhIWith at h ⊢
  exact increasing4_sound h (Real.sinh_strictMono.monotone.monotoneOn _)
    (Sinh.SinhTheorem.sinh_within_three _) (Sinh.SinhTheorem.sinh_within_three _)

theorem encloses_sinhI {a : Interval} {x : ℝ} (ha : Encloses a x) :
    Encloses (sinhI a) (Real.sinh x) := fun h => by
  obtain ⟨sa, hc⟩ := sinhI_sound h
  exact hc x (ha sa)

theorem tanhI_sound {a : Interval} (h : (tanhI a).status = 0) :
    a.status = 0 ∧ ∀ x, Contains a x → Contains (tanhI a) (Real.tanh x) := by
  unfold tanhI at h ⊢
  exact increasing4_sound h (tanh_monotone.monotoneOn _)
    (Tanh.TanhMain.tanh_within_three _) (Tanh.TanhMain.tanh_within_three _)

theorem encloses_tanhI {a : Interval} {x : ℝ} (ha : Encloses a x) :
    Encloses (tanhI a) (Real.tanh x) := fun h => by
  obtain ⟨sa, hc⟩ := tanhI_sound h
  exact hc x (ha sa)

#print axioms sinhI_sound
#print axioms encloses_sinhI
#print axioms tanhI_sound
#print axioms encloses_tanhI

end Library.Numerics.Interval
