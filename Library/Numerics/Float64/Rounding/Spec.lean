module

public import LeanExe.ProofKit.F64SignedRounding
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
The specification of the rounding and exponent functions, against Mathlib's reals and the value
and fields of a binary64 word, independent of the program.  C17 7.12.9 defines the rounding
functions by the integer they return: `floor` the greatest integer not above `x`, `ceil` the least
not below, `trunc` the nearest not larger in magnitude, `round` the nearest with halfway cases away
from zero, and `rint` in the default rounding mode the nearest with halfway cases to even.  Mathlib's
`round` rounds halfway cases up, so `roundAway` and `roundEven` state the two rules through
`Int.floor` and `Int.ceil`.  Annex F (F.10.6) adds that the result of each has the sign of `x`,
which fixes the sign of a zero result, and that each returns an infinity or a NaN operand.  IEEE
754-2019 5.3.3 defines `scaleB` as `x · 2 ^ n` rounded and `logB` as the exponent of `x`, which
`Int.log 2 |x|` states: the greatest `k` with `2 ^ k ≤ |x|`.
-/

namespace Library.Numerics.Float64.Rounding.Spec

open CodeLib.IEEE64

/-- C's `trunc` on the reals: toward zero. -/
noncomputable def truncR (v : ℝ) : ℤ := if 0 ≤ v then ⌊v⌋ else ⌈v⌉

/-- C's `round` on the reals: the nearest integer, halfway cases away from zero. -/
noncomputable def roundAway (v : ℝ) : ℤ := if 0 ≤ v then ⌊v + 1 / 2⌋ else ⌈v - 1 / 2⌉

/-- C's `rint` in the default rounding mode on the reals: the nearest integer, halfway cases to
the even one of `⌊v⌋` and `⌈v⌉`. -/
noncomputable def roundEven (v : ℝ) : ℤ :=
  if v - ⌊v⌋ < 1 / 2 then ⌊v⌋
  else if ⌈v⌉ - v < 1 / 2 then ⌈v⌉
  else if Even ⌊v⌋ then ⌊v⌋ else ⌈v⌉

/-- A rounding function of C17 7.12.9 with Annex F: for a finite `x` the result `y` is finite, its
value is the integer `R (value x)`, and its sign bit is that of `x`, so a zero result has the sign
of `x`; an infinity or a NaN `x` is returned, which for a NaN is the canonical NaN of a Lean
`Float`. -/
def RoundsBy (R : ℝ → ℤ) (x y : Float) : Prop :=
  (Finite x.toBits → Finite y.toBits ∧ value y.toBits = R (value x.toBits) ∧
      Wasm.IEEE64.sign y.toBits = Wasm.IEEE64.sign x.toBits) ∧
    (¬ Finite x.toBits → y.toBits = x.toBits)

/-- C's `frexp` (7.12.6.4, F.10.3.4): for a finite nonzero `x`, a significand `m` with
`1/2 ≤ |m| < 1` and the sign of `x`, and an exponent `k` with `x = m · 2 ^ k`; for a zero, an
infinity, or a NaN, `x` itself and the exponent 0, where C17 leaves the exponent of an infinity or
a NaN unspecified. -/
def Frexp (x : Float) (r : Float × Int64) : Prop :=
  (Finite x.toBits → value x.toBits ≠ 0 →
      Finite r.1.toBits ∧ 1 / 2 ≤ |value r.1.toBits| ∧ |value r.1.toBits| < 1 ∧
        Wasm.IEEE64.sign r.1.toBits = Wasm.IEEE64.sign x.toBits ∧
        value x.toBits = value r.1.toBits * 2 ^ r.2.toInt) ∧
    ((¬ Finite x.toBits ∨ value x.toBits = 0) → r.1.toBits = x.toBits ∧ r.2 = 0)

/-- C's `ilogb` (7.12.6.5, F.10.3.5): `Int.log 2 |x|` for a finite nonzero `x`, `FP_ILOGB0` for a
zero, `INT_MAX` for an infinity, and `FP_ILOGBNAN` for a NaN.  C17 7.12 lets `FP_ILOGB0` be
`INT_MIN` or `-INT_MAX` and `FP_ILOGBNAN` be `INT_MIN` or `INT_MAX`, and the values here are
those of the GNU C library on AArch64, `-INT_MAX` and `INT_MAX`, for a 32-bit `int`. -/
def Ilogb (x : Float) (k : Int64) : Prop :=
  (Finite x.toBits → value x.toBits ≠ 0 → k.toInt = Int.log 2 |value x.toBits|) ∧
    (Finite x.toBits → value x.toBits = 0 → k.toInt = -2147483647) ∧
    (¬ Finite x.toBits → k.toInt = 2147483647)

/-- C's `logb` (7.12.6.11, F.10.3.11): the exponent `Int.log 2 |x|` as a double for a finite
nonzero `x`, `+0` when that exponent is 0, `-∞` for a zero, `+∞` for an infinity, and the canonical
NaN for a NaN. -/
def Logb (x y : Float) : Prop :=
  (Finite x.toBits → value x.toBits ≠ 0 →
      Finite y.toBits ∧ value y.toBits = Int.log 2 |value x.toBits| ∧
        (Int.log 2 |value x.toBits| = 0 → y.toBits = 0)) ∧
    (Finite x.toBits → value x.toBits = 0 → y.toBits = 0xFFF0000000000000) ∧
    (Wasm.IEEE64.isInfinite x.toBits = true → y.toBits = 0x7FF0000000000000) ∧
    (Wasm.IEEE64.isNaN x.toBits = true → y.toBits = Wasm.IEEE64.canonicalNaN)

/-- C's `copysign` (7.12.11.1, F.10.8.1): for an `x` that is not a NaN, the word with the exponent
and fraction fields of `x` and the sign of `y`, so the value `|x|` with the sign of `y`; for a NaN
`x`, the canonical NaN, since a Lean `Float` has no other NaN. -/
def Copysign (x y z : Float) : Prop :=
  (Wasm.IEEE64.isNaN x.toBits = false →
      z.toBits = Wasm.IEEE64.copySign x.toBits y.toBits) ∧
    (Wasm.IEEE64.isNaN x.toBits = true → z.toBits = Wasm.IEEE64.canonicalNaN)

/-- C's `ldexp` and `scalbn` (7.12.6.6, 7.12.6.13, F.10.3.6, F.10.3.13) and IEEE 754's `scaleB`:
for a finite nonzero `x`, the nearest-even rounding of `x · 2 ^ n`, which is a zero of the sign of
`x` when the product underflows to zero and an infinity of that sign at overflow; for a zero, an
infinity, or a NaN, `x`. -/
def Scales (x : Float) (n : Int64) (y : Float) : Prop :=
  (Finite x.toBits → value x.toBits ≠ 0 →
      y.toBits = LeanExe.ProofKit.F64SignedRounding.roundNearestEven (value x.toBits * 2 ^ n.toInt)) ∧
    ((¬ Finite x.toBits ∨ value x.toBits = 0) → y.toBits = x.toBits)

end Library.Numerics.Float64.Rounding.Spec
