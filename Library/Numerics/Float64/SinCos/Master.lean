module

public import Library.Numerics.Float64.SinCos.Compiled
public import Library.Numerics.Float64.SinCos.SinCosTheorem
public import Library.Numerics.Float64.Trig.TrigTheorem
public import Verified.Master

@[expose] public section

namespace Library.Numerics.Float64.SinCos

open CodeLib.IEEE64 (value Finite)
open LeanExe.ProofKit

theorem sincos_export :
    ({ name := "sincos", funcIdx := 14 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The export `sincos`, called on a float `x`, returns a pair of floats within one representable
step of the nearest-even roundings of `sin x` and `cos x` for finite `x`, and the pair of
canonical NaNs at every other `x`. -/
theorem sincos_master :
    Verified.Master compiled.module compiled.tables "sincos" compiled.sincos.bound (fun _ => True)
      (fun x (r : Float × Float) =>
        (Finite x.toBits →
          F64SignedRounding.WithinSteps 1 (Real.sin (value x.toBits)) r.1.toBits ∧
            F64SignedRounding.WithinSteps 1 (Real.cos (value x.toBits)) r.2.toBits) ∧
        (¬ Finite x.toBits →
          r.1.toBits = Wasm.IEEE64.canonicalNaN ∧ r.2.toBits = Wasm.IEEE64.canonicalNaN)) :=
  .of_trapFree compiled.sincos.trapFree (Verified.tables_at [0, 1] (by decide) rfl) sincos_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ x _ _ => ⟨SinCosTheorem.sincos_within x, fun h => by
      rw [SinCosTheorem.sincos_eq]
      exact ⟨Trig.TrigTheorem.sin_nonfinite x h, Trig.TrigTheorem.cos_nonfinite x h⟩⟩

#print axioms sincos_master

end Library.Numerics.Float64.SinCos
