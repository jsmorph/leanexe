module

public import Library.Numerics.Interval.Elementary.Accept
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

/-! ### Acceptance -/

theorem abs_tanh_le_one (t : ℝ) : |Real.tanh t| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos t),
    div_le_one (Real.cosh_pos t)]
  have h := Real.cosh_sq t
  have hc := Real.cosh_pos t
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- `sinhI` accepts an operand that contains a point and on which `sinh` stays at most
`2 ^ 1023` in magnitude. -/
theorem sinhI_accepted {a : Interval} {x : ℝ} (hx : Contains a x)
    (hb : ∀ t, value a.lo.toBits ≤ t → t ≤ value a.hi.toBits → |Real.sinh t| ≤ 2 ^ 1023) :
    (sinhI a).status = 0 := by
  unfold sinhI sinhIWith
  exact increasing4_accepted_on (f := Real.sinh) hx (Sinh.SinhTheorem.sinh_within_three _)
    (Sinh.SinhTheorem.sinh_within_three _) hb

/-- `tanhI` accepts every operand that contains a point. -/
theorem tanhI_accepted {a : Interval} {x : ℝ} (hx : Contains a x) : (tanhI a).status = 0 := by
  unfold tanhI
  exact increasing4_accepted_on (f := Real.tanh) hx (Tanh.TanhMain.tanh_within_three _)
    (Tanh.TanhMain.tanh_within_three _)
    fun t _ _ => small_le_top ((abs_tanh_le_one t).trans (by norm_num))

/-! ### Statuses -/

theorem sinhI_status (a : Interval) : (sinhI a).status = 0 ∨ (sinhI a).status = 1 := by
  unfold sinhI sinhIWith increasing4; exact join_status_01 _ _ _

theorem tanhI_status (a : Interval) : (tanhI a).status = 0 ∨ (tanhI a).status = 1 := by
  unfold tanhI increasing4; exact join_status_01 _ _ _

#print axioms sinhI_sound
#print axioms encloses_sinhI
#print axioms tanhI_sound
#print axioms encloses_tanhI
#print axioms sinhI_accepted
#print axioms tanhI_accepted

end Library.Numerics.Interval
