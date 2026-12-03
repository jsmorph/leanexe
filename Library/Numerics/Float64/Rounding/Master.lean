module

public import Library.Numerics.Float64.Rounding.Compiled
public import Library.Numerics.Float64.Rounding.RoundingTheorem
public import Library.Numerics.Float64.Rounding.ExponentTheorem
public import Library.Numerics.Float64.Rounding.ScaleTheorem
public import Verified.Master

@[expose] public section

/-! The master theorems of the rounding and exponent functions.  Each export meets the predicate
of `Spec` that its exact theorem states, on every argument. -/

namespace Library.Numerics.Float64.Rounding

open CodeLib.IEEE64 (value Finite)

theorem trunc_export : ({ name := "trunc", funcIdx := 11 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel
theorem floor_export : ({ name := "floor", funcIdx := 12 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel
theorem ceil_export : ({ name := "ceil", funcIdx := 13 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel
theorem round_export : ({ name := "round", funcIdx := 14 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel
theorem rint_export : ({ name := "rint", funcIdx := 15 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel
theorem frexp_export : ({ name := "frexp", funcIdx := 16 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel
theorem ilogb_export : ({ name := "ilogb", funcIdx := 17 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel
theorem logb_export : ({ name := "logb", funcIdx := 18 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel
theorem copysign_export :
    ({ name := "copysign", funcIdx := 19 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel
theorem ldexp_export : ({ name := "ldexp", funcIdx := 21 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel
theorem scalbn_export : ({ name := "scalbn", funcIdx := 22 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- The export `trunc` returns, for a finite `x`, the finite float of value `x` rounded toward zero
with the sign of `x`, and returns an infinity or a NaN `x` unchanged. -/
theorem trunc_master :
    Verified.Master compiled.module compiled.tables "trunc" compiled.trunc.bound (fun _ => True)
      (fun x (y : Float) => Spec.RoundsBy Spec.truncR x y) :=
  .of_trapFree (.ofA compiled.trunc.trapFree) nofun trunc_export (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) fun _ _ _ x _ _ => RoundingTheorem.trunc_spec x

/-- The export `floor` returns, for a finite `x`, the finite float of value `⌊x⌋` with the sign of
`x`, and returns an infinity or a NaN `x` unchanged. -/
theorem floor_master :
    Verified.Master compiled.module compiled.tables "floor" compiled.floor.bound (fun _ => True)
      (fun x (y : Float) => Spec.RoundsBy (fun v => ⌊v⌋) x y) :=
  .of_trapFree (.ofA compiled.floor.trapFree) nofun floor_export (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) fun _ _ _ x _ _ => RoundingTheorem.floor_spec x

/-- The export `ceil` returns, for a finite `x`, the finite float of value `⌈x⌉` with the sign of
`x`, and returns an infinity or a NaN `x` unchanged. -/
theorem ceil_master :
    Verified.Master compiled.module compiled.tables "ceil" compiled.ceil.bound (fun _ => True)
      (fun x (y : Float) => Spec.RoundsBy (fun v => ⌈v⌉) x y) :=
  .of_trapFree (.ofA compiled.ceil.trapFree) nofun ceil_export (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) fun _ _ _ x _ _ => RoundingTheorem.ceil_spec x

/-- The export `round` returns, for a finite `x`, the finite float of value `x` rounded to the
nearest integer with halfway cases away from zero, with the sign of `x`, and returns an infinity
or a NaN `x` unchanged. -/
theorem round_master :
    Verified.Master compiled.module compiled.tables "round" compiled.round.bound (fun _ => True)
      (fun x (y : Float) => Spec.RoundsBy Spec.roundAway x y) :=
  .of_trapFree (.ofA compiled.round.trapFree) nofun round_export (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) fun _ _ _ x _ _ => RoundingTheorem.round_spec x

/-- The export `rint` returns, for a finite `x`, the finite float of value `x` rounded to the
nearest integer with halfway cases to even, with the sign of `x`, and returns an infinity or a NaN
`x` unchanged. -/
theorem rint_master :
    Verified.Master compiled.module compiled.tables "rint" compiled.rint.bound (fun _ => True)
      (fun x (y : Float) => Spec.RoundsBy Spec.roundEven x y) :=
  .of_trapFree (.ofA compiled.rint.trapFree) nofun rint_export (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) fun _ _ _ x _ _ => RoundingTheorem.rint_spec x

/-- The export `frexp` returns, for a finite nonzero `x`, a significand `m` with `1/2 ≤ |m| < 1`
and the sign of `x` and an exponent `k` with `x = m · 2 ^ k`, and returns `(x, 0)` for a zero, an
infinity, or a NaN. -/
theorem frexp_master :
    Verified.Master compiled.module compiled.tables "frexp" compiled.frexp.bound (fun _ => True)
      (fun x (r : Float × Int64) => Spec.Frexp x r) :=
  .of_trapFree (.ofA compiled.frexp.trapFree) nofun frexp_export (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) fun _ _ _ x _ _ => ExponentTheorem.frexp_spec x

/-- The export `ilogb` returns `Int.log 2 |x|` for a finite nonzero `x`, `-2147483647` for a zero,
and `2147483647` for an infinity or a NaN. -/
theorem ilogb_master :
    Verified.Master compiled.module compiled.tables "ilogb" compiled.ilogb.bound (fun _ => True)
      (fun x (k : Int64) => Spec.Ilogb x k) :=
  .of_trapFree (.ofA compiled.ilogb.trapFree) nofun ilogb_export (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) fun _ _ _ x _ _ => ExponentTheorem.ilogb_spec x

/-- The export `logb` returns the float `Int.log 2 |x|` for a finite nonzero `x`, `-∞` for a zero,
`+∞` for an infinity, and the canonical NaN for a NaN. -/
theorem logb_master :
    Verified.Master compiled.module compiled.tables "logb" compiled.logb.bound (fun _ => True)
      (fun x (y : Float) => Spec.Logb x y) :=
  .of_trapFree (.ofA compiled.logb.trapFree) nofun logb_export (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) fun _ _ _ x _ _ => ExponentTheorem.logb_spec x

/-- The export `copysign`, called on `(x, y)`, returns the word with the exponent and fraction of
`x` and the sign of `y` when `x` is not a NaN, and the canonical NaN when it is. -/
theorem copysign_master :
    Verified.Master compiled.module compiled.tables "copysign" compiled.copysign.bound
      (fun _ => True) (fun (p : Float × Float) (z : Float) => Spec.Copysign p.1 p.2 z) :=
  .of_trapFree (.ofA compiled.copysign.trapFree) nofun copysign_export
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ p _ _ => ExponentTheorem.copysign_spec p.1 p.2

/-- The export `ldexp`, called on `(x, n)`, returns the nearest-even rounding of `x · 2 ^ n` for a
finite nonzero `x`, and `x` for a zero, an infinity, or a NaN. -/
theorem ldexp_master :
    Verified.Master compiled.module compiled.tables "ldexp" compiled.ldexp.bound (fun _ => True)
      (fun (p : Float × Int64) (y : Float) => Spec.Scales p.1 p.2 y) :=
  .of_trapFree (.ofA compiled.ldexp.trapFree) nofun ldexp_export (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) fun _ _ _ p _ _ => ScaleTheorem.ldexp_spec p.1 p.2

/-- The export `scalbn`, called on `(x, n)`, returns the nearest-even rounding of `x · 2 ^ n` for a
finite nonzero `x`, and `x` for a zero, an infinity, or a NaN. -/
theorem scalbn_master :
    Verified.Master compiled.module compiled.tables "scalbn" compiled.scalbn.bound (fun _ => True)
      (fun (p : Float × Int64) (y : Float) => Spec.Scales p.1 p.2 y) :=
  .of_trapFree (.ofA compiled.scalbn.trapFree) nofun scalbn_export (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ h => h) fun _ _ _ p _ _ => ScaleTheorem.scalbn_spec p.1 p.2

#print axioms trunc_master
#print axioms floor_master
#print axioms ceil_master
#print axioms round_master
#print axioms rint_master
#print axioms frexp_master
#print axioms ilogb_master
#print axioms logb_master
#print axioms copysign_master
#print axioms ldexp_master
#print axioms scalbn_master

end Library.Numerics.Float64.Rounding
