module

public import Library.Numerics.Float64.Cbrt.Compiled
public import Library.Numerics.Float64.Cbrt.CbrtTheorem
public import Verified.Master

@[expose] public section

namespace Library.Numerics.Float64.Cbrt

theorem cbrt_export : ({ name := "cbrt", funcIdx := 27 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The export `cbrt`, called on a float `x`, returns a float within one representable step of the
nearest-even rounding of `sign x · |x| ^ (1/3)` for finite `x`, `x` for a zero or an infinity,
and the canonical NaN for a NaN. -/
theorem cbrt_master :
    Verified.Master compiled.module compiled.tables "cbrt" compiled.cbrt.bound (fun _ => True)
      (fun x (r : Float) => Spec.Cbrt x r) :=
  .of_trapFree compiled.cbrt.trapFree (Verified.tables_at [0, 1] (by decide) rfl) cbrt_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h) fun _ _ _ x _ _ => CbrtTheorem.cbrt_spec x

#print axioms cbrt_master

end Library.Numerics.Float64.Cbrt
