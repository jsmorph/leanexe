module

public import Library.Numerics.Float64.Remainder.Compiled
public import Library.Numerics.Float64.Remainder.RemainderTheorem
public import Verified.Master

@[expose] public section

/-! The master theorems of `fmod`, `remquo`, and `remainder`: each export meets the predicate of
`Spec` that its exact theorem states, on every pair of arguments. -/

namespace Library.Numerics.Float64.Remainder

theorem fmod_export : ({ name := "fmod", funcIdx := 11 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel
theorem remquo_export :
    ({ name := "remquo", funcIdx := 12 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel
theorem remainder_export :
    ({ name := "remainder", funcIdx := 13 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- The export `fmod`, called on `(x, y)`, returns `x - trunc (x / y) y` exactly, with the sign of
`x` for a zero result, for finite `x` and finite nonzero `y`; `x` for finite `x` and infinite `y`;
and the canonical NaN for an infinite `x`, a zero `y`, or a NaN operand. -/
theorem fmod_master :
    Verified.Master compiled.module compiled.tables "fmod" compiled.fmod.bound (fun _ => True)
      (fun (p : Float × Float) (r : Float) => Spec.Fmod p.1 p.2 r) :=
  .of_trapFree (.ofA compiled.fmod.trapFree) nofun fmod_export (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) fun _ _ _ p _ _ => RemainderTheorem.fmod_spec p.1 p.2

/-- The export `remquo`, called on `(x, y)`, returns the IEEE remainder `x - n y`, with `n` the
nearest integer to `x / y` and halfway cases to even, together with the low three bits of `|n|`
with the sign of `x / y`; the special values are those of `remainder` with the quotient 0. -/
theorem remquo_master :
    Verified.Master compiled.module compiled.tables "remquo" compiled.remquo.bound (fun _ => True)
      (fun (p : Float × Float) (r : Float × Int64) => Spec.Remquo p.1 p.2 r) :=
  .of_trapFree (.ofA compiled.remquo.trapFree) nofun remquo_export (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) fun _ _ _ p _ _ => RemainderTheorem.remquo_spec p.1 p.2

/-- The export `remainder`, called on `(x, y)`, returns the IEEE remainder `x - n y` exactly, with
`n` the nearest integer to `x / y` and halfway cases to even and the sign of `x` for a zero
result, for finite `x` and finite nonzero `y`; `x` for finite `x` and infinite `y`; and the
canonical NaN for an infinite `x`, a zero `y`, or a NaN operand. -/
theorem remainder_master :
    Verified.Master compiled.module compiled.tables "remainder" compiled.remainder.bound
      (fun _ => True) (fun (p : Float × Float) (r : Float) => Spec.Remainder p.1 p.2 r) :=
  .of_trapFree (.ofA compiled.remainder.trapFree) nofun remainder_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ p _ _ => RemainderTheorem.remainder_spec p.1 p.2

#print axioms fmod_master
#print axioms remquo_master
#print axioms remainder_master

end Library.Numerics.Float64.Remainder
