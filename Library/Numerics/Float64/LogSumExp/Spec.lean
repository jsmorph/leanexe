module

public import LeanExe.ProofKit.F64SignedRounding
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
The specifications of the logistic function, `log1pexp`, and `logsumexp` against Mathlib's reals
and the value of a binary64 word, independent of the programs.  Each states the bound that its
proof gives.  The logistic function `1 / (1 + e ^ -x)` lies within five representable steps of
the nearest-even rounding for every finite `x` and within four for `x ≥ 0`.  `log1pexp x =
log (1 + e ^ x)` lies within seven steps for every finite `x` and within six for `x ≤ 0`.
`logsumexp` of an array of `n ≤ 2 ^ 24` elements that are finite or negative infinity, at least
one finite, lies within `(2 n + 8) / 2 ^ 53 + |L| / 2 ^ 53` of `L = log Σ e ^ xs[j]`, where
negative infinity contributes 0, and within two steps where `|L| ≥ 2 n + 8`; the absolute part
covers the cancellation in `m + log Σ e ^ (xs[j] - m)` near `L = 0`.  The special values follow
the limits: the logistic function gives 1 at positive infinity and `+0` at negative infinity,
`log1pexp` gives positive infinity and `+0`, and `logsumexp` gives positive infinity when an
element is positive infinity and negative infinity when every element is negative infinity or the
array is empty.  A NaN operand gives the canonical NaN.
-/

namespace Library.Numerics.Float64.LogSumExp.Spec

open CodeLib.IEEE64 LeanExe.ProofKit

/-- `1 / (1 + e ^ -v)`. -/
noncomputable def logisticReal (v : ℝ) : ℝ := 1 / (1 + Real.exp (-v))

/-- `log (1 + e ^ v)`. -/
noncomputable def log1pexpReal (v : ℝ) : ℝ := Real.log (1 + Real.exp v)

/-- The exponential of an element's value, 0 for negative infinity. -/
noncomputable def termReal (x : Float) : ℝ :=
  if x.toBits = 0xFFF0000000000000 then 0 else Real.exp (value x.toBits)

/-- The logarithm of the sum of `e ^ x` over the elements, with 0 for negative infinity. -/
noncomputable def logsumexpReal (xs : Array Float) : ℝ :=
  Real.log (∑ j ∈ Finset.range xs.size, termReal xs[j]!)

/-- Every element is finite or negative infinity, and some element is finite. -/
def FiniteDomain (xs : Array Float) : Prop :=
  (∀ j < xs.size, Finite xs[j]!.toBits ∨ xs[j]!.toBits = 0xFFF0000000000000) ∧
    ∃ j < xs.size, Finite xs[j]!.toBits

/-- The logistic function: within five steps of `1 / (1 + e ^ -x)` for finite `x` and within
four for `x ≥ 0`, 1 at positive infinity, `+0` at negative infinity, and the canonical NaN at a
NaN. -/
def Logistic (x r : Float) : Prop :=
  (Finite x.toBits →
      F64SignedRounding.WithinSteps 5 (logisticReal (value x.toBits)) r.toBits) ∧
    (Finite x.toBits → 0 ≤ value x.toBits →
      F64SignedRounding.WithinSteps 4 (logisticReal (value x.toBits)) r.toBits) ∧
    (x.toBits = 0x7FF0000000000000 → r.toBits = 0x3FF0000000000000) ∧
    (x.toBits = 0xFFF0000000000000 → r.toBits = 0) ∧
    (Wasm.IEEE64.isNaN x.toBits = true → r.toBits = Wasm.IEEE64.canonicalNaN)

/-- `log1pexp`: within seven steps of `log (1 + e ^ x)` for finite `x` and within six for
`x ≤ 0`, positive infinity at positive infinity, `+0` at negative infinity, and the canonical NaN
at a NaN. -/
def Log1pexp (x r : Float) : Prop :=
  (Finite x.toBits →
      F64SignedRounding.WithinSteps 7 (log1pexpReal (value x.toBits)) r.toBits) ∧
    (Finite x.toBits → value x.toBits ≤ 0 →
      F64SignedRounding.WithinSteps 6 (log1pexpReal (value x.toBits)) r.toBits) ∧
    (x.toBits = 0x7FF0000000000000 → r.toBits = 0x7FF0000000000000) ∧
    (x.toBits = 0xFFF0000000000000 → r.toBits = 0) ∧
    (Wasm.IEEE64.isNaN x.toBits = true → r.toBits = Wasm.IEEE64.canonicalNaN)

/-- `logsumexp`: for an array of at most `2 ^ 24` elements that are finite or negative infinity,
at least one finite, a finite result within `(2 n + 8) / 2 ^ 53 + |L| / 2 ^ 53` of `L`, and within
two steps of `L` where `|L| ≥ 2 n + 8`.  For an array of fewer than `2 ^ 64` elements, the count of
the program's loops, the canonical NaN when an element is a NaN; otherwise positive infinity when
an element is positive infinity, and negative infinity when every element is negative
infinity. -/
def LogSumExp (xs : Array Float) (r : Float) : Prop :=
  (xs.size ≤ 2 ^ 24 → FiniteDomain xs → Finite r.toBits ∧
      |value r.toBits - logsumexpReal xs| ≤
        (2 * xs.size + 8) / 2 ^ 53 + |logsumexpReal xs| / 2 ^ 53) ∧
    (xs.size ≤ 2 ^ 24 → FiniteDomain xs → 2 * xs.size + 8 ≤ |logsumexpReal xs| →
      F64SignedRounding.WithinSteps 2 (logsumexpReal xs) r.toBits) ∧
    (xs.size < 2 ^ 64 → (∃ j < xs.size, Wasm.IEEE64.isNaN xs[j]!.toBits = true) →
      r.toBits = Wasm.IEEE64.canonicalNaN) ∧
    (xs.size < 2 ^ 64 → (∀ j < xs.size, Wasm.IEEE64.isNaN xs[j]!.toBits = false) →
      (∃ j < xs.size, xs[j]!.toBits = 0x7FF0000000000000) → r.toBits = 0x7FF0000000000000) ∧
    (xs.size < 2 ^ 64 → (∀ j < xs.size, xs[j]!.toBits = 0xFFF0000000000000) →
      r.toBits = 0xFFF0000000000000)

end Library.Numerics.Float64.LogSumExp.Spec
