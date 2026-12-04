module

public import LeanExe.ProofKit.F64SignedRounding
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
The specification of `cbrt` against Mathlib's reals and the value of a binary64 word, independent
of the program.  C17 7.12.7.1 defines `cbrt x` as the real cube root of `x`.  Mathlib's
`Real.rpow` of a negative base is not the real cube root, so `cbrtR` applies it to `|x|` and
attaches the sign of `x`.  Annex F (F.10.4.1) gives `cbrt (±0) = ±0` and `cbrt (±∞) = ±∞`.  The
accuracy is one representable step from the nearest-even rounding of `cbrtR x`,
`F64SignedRounding.WithinSteps 1`, for every finite `x`.
-/

namespace Library.Numerics.Float64.Cbrt.Spec

open CodeLib.IEEE64

/-- The real cube root: `|v| ^ (1/3)` with the sign of `v`. -/
noncomputable def cbrtR (v : ℝ) : ℝ := (if v < 0 then -1 else 1) * |v| ^ ((1 : ℝ) / 3)

/-- C's `cbrt`: within one step of the nearest-even rounding of `cbrtR x` for a finite `x`, `x`
itself for a zero or an infinity, and the canonical NaN for a NaN. -/
def Cbrt (x r : Float) : Prop :=
  (Finite x.toBits →
      LeanExe.ProofKit.F64SignedRounding.WithinSteps 1 (cbrtR (value x.toBits)) r.toBits) ∧
    (Finite x.toBits → value x.toBits = 0 → r.toBits = x.toBits) ∧
    (Wasm.IEEE64.isInfinite x.toBits = true → r.toBits = x.toBits) ∧
    (Wasm.IEEE64.isNaN x.toBits = true → r.toBits = Wasm.IEEE64.canonicalNaN)

end Library.Numerics.Float64.Cbrt.Spec
