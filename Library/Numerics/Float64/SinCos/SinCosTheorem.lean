module

public import Library.Numerics.Float64.SinCos.Program
public import Library.Numerics.Float64.Trig.TrigSinCos

@[expose] public section

/-!
`SinCos.sincos x` is `(Trig.sin x, Trig.cos x)`: both sides test the same high word, reduce the
same argument with `Trig.remPio2`, and select the same kernels from the quadrant, so the
equation holds by cases on the tests (`sincos_eq`).  The accuracy theorems of the Trig family then
apply to each component (`sincos_within`).
-/

namespace Library.Numerics.Float64.SinCos.SinCosTheorem

open CodeLib.IEEE64 LeanExe.ProofKit Library.Numerics.Float64

theorem sincos_eq (x : Float) : sincos x = (Trig.sin x, Trig.cos x) := by
  simp only [sincos, sincosWith, Trig.sin, Trig.cos, Trig.sinWith, Trig.cosWith]
  split_ifs <;> rfl

/-- Both components of `sincos x` lie within one step of the nearest-even roundings of `sin x`
and `cos x` for every finite `x`. -/
theorem sincos_within (x : Float) (hx : Finite x.toBits) :
    F64SignedRounding.WithinSteps 1 (Real.sin (value x.toBits)) (sincos x).1.toBits ∧
      F64SignedRounding.WithinSteps 1 (Real.cos (value x.toBits)) (sincos x).2.toBits := by
  rw [sincos_eq]
  exact ⟨Trig.TrigSinCos.sin_within x hx, Trig.TrigSinCos.cos_within x hx⟩

#print axioms sincos_eq
#print axioms sincos_within

end Library.Numerics.Float64.SinCos.SinCosTheorem
