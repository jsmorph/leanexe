module

public import Library.Numerics.Float64.LogSumExp.Compiled
public import Library.Numerics.Float64.LogSumExp.SpecTheorem
public import Verified.Master

@[expose] public section

/-! The master theorems of the logistic function, `log1pexp`, and `logsumexp`: each export meets
the predicate of `Spec` on every argument. -/

namespace Library.Numerics.Float64.LogSumExp

theorem logistic_export :
    ({ name := "logistic", funcIdx := 15 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel
theorem log1pexp_export :
    ({ name := "log1pexp", funcIdx := 16 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel
theorem logsumexp_export :
    ({ name := "logsumexp", funcIdx := 17 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The export `logistic`, called on a float `x`, returns a float within five representable steps
of the nearest-even rounding of `1 / (1 + e ^ -x)` for finite `x` and within four for `x ≥ 0`, 1
at `+∞`, `+0` at `-∞`, and the canonical NaN at a NaN. -/
theorem logistic_master :
    Verified.Master compiled.module compiled.tables "logistic" compiled.logistic.bound
      (fun _ => True) (fun x (r : Float) => Spec.Logistic x r) :=
  .of_trapFree compiled.logistic.trapFree (Verified.tables_at [0] (by decide) rfl)
    logistic_export (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ x _ _ => SpecTheorem.logistic_spec x

set_option maxRecDepth 100000 in
/-- The export `log1pexp`, called on a float `x`, returns a float within seven representable steps
of the nearest-even rounding of `log (1 + e ^ x)` for finite `x` and within six for `x ≤ 0`, `+∞`
at `+∞`, `+0` at `-∞`, and the canonical NaN at a NaN. -/
theorem log1pexp_master :
    Verified.Master compiled.module compiled.tables "log1pexp" compiled.log1pexp.bound
      (fun _ => True) (fun x (r : Float) => Spec.Log1pexp x r) :=
  .of_trapFree compiled.log1pexp.trapFree (Verified.tables_at [0] (by decide) rfl)
    log1pexp_export (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ x _ _ => SpecTheorem.log1pexp_spec x

set_option maxRecDepth 100000 in
/-- The export `logsumexp`, called on an array of at most `2 ^ 24` floats that are finite or
negative infinity, at least one finite, returns a finite float within
`(2 n + 8) / 2 ^ 53 + |L| / 2 ^ 53` of `L = log Σ e ^ xs[j]`, and within two representable steps
of the nearest-even rounding of `L` where `|L| ≥ 2 n + 8`.  It returns the canonical NaN when an
element is a NaN, `+∞` when an element is `+∞` and none is a NaN, and `-∞` when every element is
`-∞`. -/
theorem logsumexp_master :
    Verified.Master compiled.module compiled.tables "logsumexp" compiled.logsumexp.bound
      (fun _ => True) (fun xs (r : Float) => Spec.LogSumExp xs r) :=
  .of_trapFree compiled.logsumexp.trapFree (Verified.tables_at [0, 1, 2] (by decide) rfl)
    logsumexp_export (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ h => h)
    fun _ _ _ xs _ _ => SpecTheorem.logsumexp_spec xs

#print axioms logistic_master
#print axioms log1pexp_master
#print axioms logsumexp_master

end Library.Numerics.Float64.LogSumExp
