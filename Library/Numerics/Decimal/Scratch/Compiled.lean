module

public import Library.Numerics.Decimal.Scratch.Program
public import Verified.Reflect.Command

@[expose] public section

/-! The verified compiler's module of the forms in a scratch.  `parse64With` and
`print64EcmaWith` take the scratch as an owned parameter, which the caller moves, and return it,
so their generated bounds are 0: a call raises the allocator's `top` by nothing, whatever the
input. -/

namespace Library.Numerics.Decimal.Scratch

open Library.Numerics.Arithmetic.Uscale
open Library.Numerics.Decimal.ParseFloat
open Library.Numerics.Decimal.PrintFloat (nearest clamp startExp numDigits digitAt)

verified_compile compiled := [limb, wordBits, pow10Word, limbAt, mulSmallTo, shlTo, cmpStepAt,
  leAt, subAt, bitLenAt, divStepAt, divBitsAt, scaledQuotAt, mulPow10At, isDigitW, isHexW,
  hexValW, lowerW, span, matchLower, expDigits, expPart, digitPos, leadingZeros, anyNonzero,
  chunkVal, hexVal, roundUnits, hexParse, pow10Float, digitsValAt, decRoundAt, decParseAt,
  fastPathAt, parse64With, quotAtW, rangeW, foundW, nearest, clamp, startExp, searchW,
  shortestW, numDigits, digitAt, putDigits, putZeros, putFixed, ecmaLayoutAt, specialAt,
  print64EcmaWith]

/-- Function 36 of the module is its export `parse64With`. -/
theorem parse64With_export :
    ({ name := "parse64With", funcIdx := 36 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- Function 52 of the module is its export `print64EcmaWith`. -/
theorem print64EcmaWith_export :
    ({ name := "print64EcmaWith", funcIdx := 52 } : Wasm.Export) ∈ compiled.module.exports := by
  decide +kernel

/-- A call of `parse64With` allocates nothing. -/
theorem parse64With_bound (general : Bool) (x s : Array UInt64) :
    compiled.parse64With.bound (general, { val := x }, s) = 0 :=
  compiled.parse64With.bound_eq general x s

/-- A call of `print64EcmaWith` allocates nothing. -/
theorem print64EcmaWith_bound (x : Array UInt64) (w : UInt64) :
    compiled.print64EcmaWith.bound ({ val := x }, w) = 0 :=
  compiled.print64EcmaWith.bound_eq x w

#print axioms parse64With_export
#print axioms print64EcmaWith_export
#print axioms parse64With_bound
#print axioms print64EcmaWith_bound

end Library.Numerics.Decimal.Scratch
