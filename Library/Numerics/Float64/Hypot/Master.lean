module

public import Library.Numerics.Float64.Hypot.Compiled
public import Library.Numerics.Float64.Hypot.HypotTheorem
public import Verified.Master

@[expose] public section

namespace Library.Numerics.Float64.Hypot

theorem hypot_export : ({ name := "hypot", funcIdx := 17 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- The export `hypot`, called on `(x, y)`, returns a float within one representable step of the
nearest-even rounding of `√(x² + y²)` for finite `x` and `y`, positive when that rounding is
nonzero and finite when `√(x² + y²) ≤ 2 ^ 1024 - 11 · 2 ^ 968`; `+∞` when an operand is infinite, the
canonical NaN when an operand is a NaN and neither is infinite, and `|x|` or `|y|` when the other
operand is a zero. -/
theorem hypot_master :
    Verified.Master compiled.module compiled.tables "hypot" compiled.hypot.bound (fun _ => True)
      (fun (p : Float × Float) (r : Float) => Spec.Hypot p.1 p.2 r) :=
  .of_trapFree (.ofA compiled.hypot.trapFree) nofun hypot_export (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) fun _ _ _ p _ _ => HypotTheorem.hypot_spec p.1 p.2

#print axioms hypot_master

end Library.Numerics.Float64.Hypot
