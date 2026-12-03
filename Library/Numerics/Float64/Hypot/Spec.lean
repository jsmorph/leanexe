module

public import LeanExe.ProofKit.F64SignedRounding

@[expose] public section

/-!
The specification of `hypot` against Mathlib's reals and the value of a binary64 word,
independent of the program.  C17 7.12.7.3 defines `hypot x y` as `√(x² + y²)` free of spurious
overflow and underflow, and Annex F (F.10.4.3) gives `+∞` for an infinite operand, even with a NaN
other operand, and makes `hypot x (±0)` equal to `fabs x`.  The accuracy is one representable step
from the nearest-even rounding of `Real.sqrt (x² + y²)`, `F64SignedRounding.WithinSteps 1`, for
all finite `x` and `y`.  The result is positive whenever that rounding is nonzero and finite
whenever that rounding is finite, so that it neither underflows to zero nor overflows to `+∞`
where the correctly rounded result does not.  One step alone would admit `+∞` where the rounding
is the largest finite double, for `√(x² + y²)` above `2 ^ 1024 - 3 · 2 ^ 970` and below the
overflow threshold `2 ^ 1024 - 2 ^ 970`, and `+0` where the rounding is the smallest subnormal.
-/

namespace Library.Numerics.Float64.Hypot.Spec

open CodeLib.IEEE64

/-- C's `hypot`: for finite operands, within one step of the nearest-even rounding of
`√(x² + y²)`, positive when that rounding is nonzero, and finite when that rounding is finite;
`+∞` when an operand is infinite; the canonical NaN when an operand is a NaN and neither is
infinite; and the bits of `|x|` when `y` is a zero, or of `|y|` when `x` is a zero. -/
def Hypot (x y r : Float) : Prop :=
  (Finite x.toBits → Finite y.toBits →
      LeanExe.ProofKit.F64SignedRounding.WithinSteps 1
        (Real.sqrt (value x.toBits ^ 2 + value y.toBits ^ 2)) r.toBits) ∧
    (Finite x.toBits → Finite y.toBits →
      LeanExe.ProofKit.F64SignedRounding.roundNearestEven
          (Real.sqrt (value x.toBits ^ 2 + value y.toBits ^ 2)) ≠ 0 →
        0 < value r.toBits) ∧
    (Finite x.toBits → Finite y.toBits →
      Finite (LeanExe.ProofKit.F64SignedRounding.roundNearestEven
          (Real.sqrt (value x.toBits ^ 2 + value y.toBits ^ 2))) →
        Finite r.toBits) ∧
    (Wasm.IEEE64.isInfinite x.toBits = true ∨ Wasm.IEEE64.isInfinite y.toBits = true →
      r.toBits = 0x7FF0000000000000) ∧
    (Wasm.IEEE64.isInfinite x.toBits = false → Wasm.IEEE64.isInfinite y.toBits = false →
      (Wasm.IEEE64.isNaN x.toBits = true ∨ Wasm.IEEE64.isNaN y.toBits = true) →
      r.toBits = Wasm.IEEE64.canonicalNaN) ∧
    (Finite y.toBits → value y.toBits = 0 → r.toBits = Wasm.IEEE64.abs x.toBits) ∧
    (Finite x.toBits → value x.toBits = 0 → r.toBits = Wasm.IEEE64.abs y.toBits)

end Library.Numerics.Float64.Hypot.Spec
