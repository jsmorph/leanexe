module

public import LeanExe.ProofKit.F64SignedRounding

@[expose] public section

/-!
The specification of `hypot` against Mathlib's reals and the value of a binary64 word,
independent of the program.  C17 7.12.7.3 defines `hypot x y` as `√(x² + y²)` without undue
overflow or underflow, and Annex F (F.10.4.3) gives `+∞` for an infinite operand, even with a NaN
other operand, and makes `hypot x (±0)` equal to `fabs x`.  The accuracy is one representable step
from the nearest-even rounding of `Real.sqrt (x² + y²)`, `F64SignedRounding.WithinSteps 1`, for
all finite `x` and `y`.  The result is positive whenever that rounding is nonzero, so the program
never underflows to zero spuriously.  The values above `2 ^ 1024 - 3 · 2 ^ 970` and below the overflow
threshold `2 ^ 1024 - 2 ^ 970`, the midpoints next to the largest finite double, round to the largest finite double, and on them one step admits
`+∞`.  The finiteness clause excludes `+∞` up to `2 ^ 1024 - 11 · 2 ^ 968`, the first eighth of
that interval; above it the statement admits `+∞`, and the program returns `+∞` on some operands
there.
-/

namespace Library.Numerics.Float64.Hypot.Spec

open CodeLib.IEEE64

/-- C's `hypot`: for finite operands, within one step of the nearest-even rounding of
`√(x² + y²)`, positive when that rounding is nonzero, and finite when
`√(x² + y²) ≤ 2 ^ 1024 - 11 · 2 ^ 968`; `+∞` when an operand is infinite; the
canonical NaN when an operand is a NaN and neither is infinite; and the bits of `|x|` when `y` is a
zero, or of `|y|` when `x` is a zero. -/
def Hypot (x y r : Float) : Prop :=
  (Finite x.toBits → Finite y.toBits →
      LeanExe.ProofKit.F64SignedRounding.WithinSteps 1
        (Real.sqrt (value x.toBits ^ 2 + value y.toBits ^ 2)) r.toBits) ∧
    (Finite x.toBits → Finite y.toBits →
      LeanExe.ProofKit.F64SignedRounding.roundNearestEven
          (Real.sqrt (value x.toBits ^ 2 + value y.toBits ^ 2)) ≠ 0 →
        0 < value r.toBits) ∧
    (Finite x.toBits → Finite y.toBits →
      Real.sqrt (value x.toBits ^ 2 + value y.toBits ^ 2) ≤ 2 ^ 1024 - 11 * 2 ^ 968 →
        Finite r.toBits) ∧
    (Wasm.IEEE64.isInfinite x.toBits = true ∨ Wasm.IEEE64.isInfinite y.toBits = true →
      r.toBits = 0x7FF0000000000000) ∧
    (Wasm.IEEE64.isInfinite x.toBits = false → Wasm.IEEE64.isInfinite y.toBits = false →
      (Wasm.IEEE64.isNaN x.toBits = true ∨ Wasm.IEEE64.isNaN y.toBits = true) →
      r.toBits = Wasm.IEEE64.canonicalNaN) ∧
    (Finite y.toBits → value y.toBits = 0 → r.toBits = Wasm.IEEE64.abs x.toBits) ∧
    (Finite x.toBits → value x.toBits = 0 → r.toBits = Wasm.IEEE64.abs y.toBits)

end Library.Numerics.Float64.Hypot.Spec
