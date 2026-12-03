module

public import Library.Numerics.Float64.Rounding.Spec

@[expose] public section

/-!
The specification of `fmod`, `remainder`, and `remquo` against Mathlib's reals and the value of a
binary64 word, independent of the program.  C17 7.12.10.1 defines `fmod x y` as `x - n y` for the
integer `n` that makes the result have the sign of `x` and a magnitude below `|y|`, which is
`n = trunc(x / y)`.  IEEE 754-2019 5.3.1 defines `remainder x y` as `x - n y` for the integer `n`
nearest to `x / y`, the even one at a tie, and C17 7.12.10.2 takes that definition; 7.12.10.3 adds
that `remquo` stores an integer with the sign of `x / y` whose magnitude is congruent modulo `2 ^ k`,
`k ≥ 3`, to that of the integral quotient, here `k = 31`.  Each result is exact.  Annex F (F.10.7)
gives the special values: a NaN for a NaN operand, an infinite `x`, or a zero `y`, and `x` for a
finite `x` and an infinite `y`; IEEE 754-2019 5.3.1 gives a zero remainder the sign of `x`.
-/

namespace Library.Numerics.Float64.Remainder.Spec

open CodeLib.IEEE64 Library.Numerics.Float64.Rounding.Spec

/-- The operands for which C17 F.10.7 gives a NaN: a NaN operand, an infinite `x`, or a zero
`y`. -/
def Invalid (x y : Float) : Prop :=
  Wasm.IEEE64.isNaN x.toBits = true ∨ Wasm.IEEE64.isNaN y.toBits = true ∨
    Wasm.IEEE64.isInfinite x.toBits = true ∨ (Finite y.toBits ∧ value y.toBits = 0)

/-- C's `fmod`: for finite `x` and finite nonzero `y`, the exact value `x - trunc(x / y) · y` with
the sign of `x`; `x` for a finite `x` and an infinite `y`; the canonical NaN otherwise. -/
def Fmod (x y r : Float) : Prop :=
  (Finite x.toBits → Finite y.toBits → value y.toBits ≠ 0 →
      Finite r.toBits ∧
        value r.toBits = value x.toBits - truncR (value x.toBits / value y.toBits) * value y.toBits ∧
        Wasm.IEEE64.sign r.toBits = Wasm.IEEE64.sign x.toBits) ∧
    (Finite x.toBits → Wasm.IEEE64.isInfinite y.toBits = true → r.toBits = x.toBits) ∧
    (Invalid x y → r.toBits = Wasm.IEEE64.canonicalNaN)

/-- C's `remainder` and IEEE 754's `remainder`: for finite `x` and finite nonzero `y`, the exact
value `x - n · y` with `n` the integer nearest to `x / y`, the even one at a tie, and the sign of
`x` when it is zero; `x` for a finite `x` and an infinite `y`; the canonical NaN otherwise. -/
def Remainder (x y r : Float) : Prop :=
  (Finite x.toBits → Finite y.toBits → value y.toBits ≠ 0 →
      Finite r.toBits ∧
        value r.toBits =
          value x.toBits - roundEven (value x.toBits / value y.toBits) * value y.toBits ∧
        (value r.toBits = 0 → Wasm.IEEE64.sign r.toBits = Wasm.IEEE64.sign x.toBits)) ∧
    (Finite x.toBits → Wasm.IEEE64.isInfinite y.toBits = true → r.toBits = x.toBits) ∧
    (Invalid x y → r.toBits = Wasm.IEEE64.canonicalNaN)

/-- C's `remquo`: the remainder of `Remainder`, and an integer whose magnitude is that of the
quotient `n` of `Remainder` modulo `2 ^ 31` and whose sign is that of `x / y`, the product of the
signs of `x` and `y`; 0 when `y` is infinite and in the cases of `Invalid`, where C17 leaves the
integer unspecified. -/
def Remquo (x y : Float) (p : Float × Int64) : Prop :=
  Remainder x y p.1 ∧
    (Finite x.toBits → Finite y.toBits → value y.toBits ≠ 0 →
      p.2.toInt = (if Wasm.IEEE64.sign x.toBits = Wasm.IEEE64.sign y.toBits then 1 else -1) *
        ((roundEven (value x.toBits / value y.toBits)).natAbs % 2 ^ 31 : ℕ)) ∧
    (Finite x.toBits → Wasm.IEEE64.isInfinite y.toBits = true → p.2 = 0) ∧
    (Invalid x y → p.2 = 0)

end Library.Numerics.Float64.Remainder.Spec
