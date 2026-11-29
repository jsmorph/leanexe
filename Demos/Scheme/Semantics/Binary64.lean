module

public import Demos.Scheme.Semantics.Numeric
public import Library.Numerics.Decimal.ParseFloat.Program
public import Library.Numerics.Decimal.PrintFloat.Program

@[expose] public section

/-! The inexact numbers of the reference semantics: binary64 values, Lean's `Float`, whose
arithmetic is Lean's model of IEEE 754 binary64 with rounding to nearest, ties to even, and one
NaN, the model that the verified compiler translates and that the library's theorems use.  This
module holds the exact value of a finite binary64 value, the exact comparison of an integer with a
binary64 value, the rounding to an integral value, the numeric procedures of §6.5.5 on arguments
of which at least one is inexact, and the external representation of binary64 values: the
numerals of §6.5.4 that `Library.Numerics.Decimal.ParseFloat.parse64` reads and the written form
that `Library.Numerics.Decimal.PrintFloat.print64Ecma` gives.  [The profile](../profile.md) states
the choices. -/

namespace Demos.Scheme.Semantics.Binary64

open Numeric

/-! ## Fields and exact values -/

/-- Whether the sign bit of `x` is set: `x` is negative, `-0`, or `-∞`. -/
def signBit (x : Float) : Bool := x.toBits >>> 63 == 1

/-- The biased exponent field of `x`. -/
def expField (x : Float) : Nat := ((x.toBits >>> 52) &&& 0x7FF).toNat

/-- The fraction field of `x`. -/
def fracField (x : Float) : Nat := (x.toBits &&& 0xFFFFFFFFFFFFF).toNat

/-- The significand `M` and the exponent `E` of a finite value, whose magnitude is `M · 2^E`. -/
def sigExp (x : Float) : Nat × Int :=
  if expField x == 0 then (fracField x, -1074)
  else (fracField x + 2 ^ 52, (expField x : Int) - 1075)

/-- Whether `x` is a finite value with an integral value. -/
def isIntegral (x : Float) : Bool :=
  x.isFinite &&
    let (m, e) := sigExp x
    decide (0 ≤ e) || m % 2 ^ (-e).toNat == 0

/-- The integer value of a finite value with an integral value. -/
def intValue (x : Float) : Int :=
  let (m, e) := sigExp x
  let mag : Int := if 0 ≤ e then (m * 2 ^ e.toNat : Nat) else (m / 2 ^ (-e).toNat : Nat)
  if signBit x then -mag else mag

/-- The binary64 value nearest to an integer, the even one at a tie (§6.5.5's `exact->inexact`),
or an infinity beyond the overflow threshold. -/
def ofInt (n : Int) : Float := Float.ofInt n

/-! ## Comparisons -/

/-- The outcome of comparing two numbers. -/
inductive Cmp where
  | lt | eq | gt | unordered
  deriving DecidableEq, Repr

def Cmp.flip : Cmp → Cmp
  | .lt => .gt
  | .gt => .lt
  | c => c

def cmpInt (a b : Int) : Cmp := if a < b then .lt else if a == b then .eq else .gt

/-- The exact comparison of the integer `n` with the value of `x`: a NaN is unordered, and the
infinities lie beyond every integer. -/
def cmpIntFlo (n : Int) (x : Float) : Cmp :=
  if x.isNaN then .unordered
  else if x.isInf then (if signBit x then .gt else .lt)
  else
    let (m, e) := sigExp x
    let v : Int := if signBit x then -(m : Int) else m
    if 0 ≤ e then cmpInt n (v * 2 ^ e.toNat) else cmpInt (n * 2 ^ (-e).toNat) v

/-- The comparison of two binary64 values by IEEE 754: `-0` equals `+0`, and a NaN is
unordered. -/
def cmpFlo (x y : Float) : Cmp :=
  if x.isNaN || y.isNaN then .unordered
  else if x < y then .lt else if x == y then .eq else .gt

/-- A number of the profile: an exact integer or a binary64 value. -/
inductive Num where
  | int (n : Int)
  | flo (x : Float)

/-- The binary64 value of a number: an exact integer converted by `ofInt`. -/
def Num.toFloat : Num → Float
  | .int n => ofInt n
  | .flo x => x

/-- The exact comparison of two numbers, which makes the chained comparisons of §6.5.5
transitive. -/
def cmp : Num → Num → Cmp
  | .int a, .int b => cmpInt a b
  | .int a, .flo y => cmpIntFlo a y
  | .flo x, .int b => (cmpIntFlo b x).flip
  | .flo x, .flo y => cmpFlo x y

/-- Whether every adjacent pair of the list meets `r`. -/
def chain (r : Cmp → Bool) : List Num → Bool
  | a :: b :: rest => r (cmp a b) && chain r (b :: rest)
  | _ => true

/-! ## Rounding to an integral value -/

/-- The roundings of §6.5.5's `floor`, `ceiling`, `truncate`, and `round`. -/
inductive Rounding where
  | floor | ceiling | truncate | round
  deriving DecidableEq, Repr

/-- The integral value that a rounding gives `x`, with the sign of `x` on a zero result, as IEEE
754's roundToIntegral operations give it: toward negative infinity, toward positive infinity,
toward zero, and to nearest with ties to even.  Infinities and NaNs are their own results. -/
def roundIntegral (mode : Rounding) (x : Float) : Float :=
  if !x.isFinite then x
  else
    let (m, e) := sigExp x
    if 0 ≤ e then x
    else
      let k := (-e).toNat
      let q := m / 2 ^ k
      let r := m % 2 ^ k
      let neg := signBit x
      let up : Bool := match mode with
        | .floor => neg && r != 0
        | .ceiling => !neg && r != 0
        | .truncate => false
        | .round => 2 * r > 2 ^ k || (2 * r == 2 ^ k && q % 2 == 1)
      let f := Float.ofNat (if up then q + 1 else q)
      if neg then -f else f

/-! ## Numeric procedures with inexact arguments -/

/-- The result of a numeric procedure on numbers. -/
inductive Result where
  | num (n : Num)
  | bool (b : Bool)
  | divideByZero
  | wrongType
  | restriction (r : Restriction)
  | arity

/-- The type predicates of §6.5.5 on a binary64 value: every value is a number, a complex, and a
real, a finite value is rational, and a finite value with an integral value is an integer. -/
def predicate (op : Op) (x : Float) : Bool :=
  match op with
  | .isRational => x.isFinite
  | .isInteger => isIntegral x
  | _ => true

/-- The integer of an integer argument, exact or inexact, that the profile represents. -/
def integerArg (P : Profile) : Num → Except Result Int
  | .int n => .ok n
  | .flo x =>
    if !isIntegral x then .error .wrongType
    else if P.representable (intValue x) then .ok (intValue x)
    else .error (.restriction .range)

/-- An inexact result from an exact integer result of `Numeric.eval`. -/
def inexactOf (P : Profile) : Numeric.Result → Result
  | .int n => if P.representable n then .num (.flo (ofInt n)) else .restriction .range
  | .bool b => .bool b
  | .divideByZero => .divideByZero
  | .notInteger => .restriction .notInteger
  | .arity => .arity

/-- The value of a numeric procedure other than a type predicate on numbers of which at least one
is inexact.  The comparisons are exact.  `max` and `min` convert every argument to binary64 and
take IEEE 754's maximum and minimum, which give a NaN for a NaN argument and order `-0` below
`+0`.  `+` and `*` convert every argument and combine them from the first to the last, `-` and
`/` convert theirs, and every result is inexact, as §6.5.2 asks.  `quotient`, `remainder`,
`modulo`, `gcd`, and `lcm` take integers, exact or inexact, compute exactly, and return the
binary64 value of the exact result.  `odd?` and `even?` take integers. -/
def eval (P : Profile) (op : Op) (xs : List Num) : Result :=
  let fs := xs.map Num.toFloat
  let fold (f : Float → Float → Float) : Result :=
    match fs with
    | x :: rest => .num (.flo (rest.foldl f x))
    | [] => .arity
  let ints : Except Result (List Int) := xs.mapM (integerArg P)
  match op, xs with
  | .isExact, _ => .bool false
  | .isInexact, _ => .bool true
  | .eq, _ => .bool (chain (· == .eq) xs)
  | .lt, _ => .bool (chain (· == .lt) xs)
  | .gt, _ => .bool (chain (· == .gt) xs)
  | .le, _ => .bool (chain (fun c => c == .lt || c == .eq) xs)
  | .ge, _ => .bool (chain (fun c => c == .gt || c == .eq) xs)
  | .isZero, [x] => .bool (cmp x (.int 0) == .eq)
  | .isPositive, [x] => .bool (cmp x (.int 0) == .gt)
  | .isNegative, [x] => .bool (cmp x (.int 0) == .lt)
  | .isOdd, [.flo x] => if isIntegral x then .bool (intValue x % 2 != 0) else .wrongType
  | .isEven, [.flo x] => if isIntegral x then .bool (intValue x % 2 == 0) else .wrongType
  | .max, _ => fold max
  | .min, _ => fold min
  | .add, _ => fold (· + ·)
  | .mul, _ => fold (· * ·)
  | .sub, [a] => .num (.flo (-a.toFloat))
  | .sub, [a, b] => .num (.flo (a.toFloat - b.toFloat))
  | .div, [a] => .num (.flo (Float.ofNat 1 / a.toFloat))
  | .div, [a, b] => .num (.flo (a.toFloat / b.toFloat))
  | .abs, [a] => .num (.flo a.toFloat.abs)
  | .quotient, _ | .remainder, _ | .modulo, _ | .gcd, _ | .lcm, _ =>
    match ints with
    | .ok ns => inexactOf P (Numeric.eval op ns)
    | .error r => r
  | .floor, [a] => .num (.flo (roundIntegral .floor a.toFloat))
  | .ceiling, [a] => .num (.flo (roundIntegral .ceiling a.toFloat))
  | .truncate, [a] => .num (.flo (roundIntegral .truncate a.toFloat))
  | .round, [a] => .num (.flo (roundIntegral .round a.toFloat))
  | _, _ => .arity

/-! ## External representation -/

/-- The byte with an upper-case ASCII letter folded to lower case. -/
def foldByte (c : UInt8) : UInt8 := if 65 ≤ c && c ≤ 90 then c + 32 else c

/-- Whether a byte is an exponent marker of §7.1.1, `e s f d l`, in either case. -/
def isMarker (c : UInt8) : Bool :=
  let k := foldByte c
  k == 101 || k == 115 || k == 102 || k == 100 || k == 108

/-- One transition of the automaton that recognizes the bodies of `<decimal 10>` (§7.1.1) after
the sign, and the bodies of `<uinteger 10>` with `#` in place of digits.  The states are 0 at the
start, 1 in the digits, 2 in the `#`s after them, 3 in the digits after a point that follows
digits, 4 in the `#`s after a point, 5 after a leading point, 6 in the digits after it, 7 after an
exponent marker, 8 after the exponent's sign, 9 in the exponent's digits, and 10 after a byte that
no numeral of this form has. -/
def decimalStep (s : Nat) (c : UInt8) : Nat :=
  let digit := 48 ≤ c && c ≤ 57
  let hash := c == 35
  let point := c == 46
  let marker := isMarker c
  let sign := c == 43 || c == 45
  match s with
  | 0 => if digit then 1 else if point then 5 else 10
  | 1 => if digit then 1 else if hash then 2 else if point then 3 else if marker then 7 else 10
  | 2 => if hash then 2 else if point then 4 else if marker then 7 else 10
  | 3 => if digit then 3 else if hash then 4 else if marker then 7 else 10
  | 4 => if hash then 4 else if marker then 7 else 10
  | 5 => if digit then 6 else 10
  | 6 => if digit then 6 else if hash then 4 else if marker then 7 else 10
  | 7 => if sign then 8 else if digit then 9 else 10
  | 8 => if digit then 9 else 10
  | 9 => if digit then 9 else 10
  | _ => 10

/-- Whether the automaton ends in an accepting state. -/
def decimalAccepts (s : Nat) : Bool :=
  s == 1 || s == 2 || s == 3 || s == 4 || s == 6 || s == 9

/-- Whether `body`, a sign and the rest, is a decimal numeral of radix 10. -/
def isDecimal (body : List UInt8) : Bool :=
  let rest := match body with
    | 43 :: r | 45 :: r => r
    | r => r
  decimalAccepts (rest.foldl decimalStep 0)

/-- The bytes of a decimal numeral in `parse64`'s grammar: each `#` in place of a digit becomes
`0` and each exponent marker `e`, with the same length. -/
def normalizeByte (c : UInt8) : UInt8 := if c == 35 then 48 else if isMarker c then 101 else c

/-- The binary64 value of a decimal numeral: `parse64` of its normalized bytes, one byte per
word. -/
def decimalValue (body : List UInt8) : Float :=
  Float.ofBits (Library.Numerics.Decimal.ParseFloat.parse64 true
    (body.map fun c => (normalizeByte c).toUInt64).toArray).2

/-- The value of a list of decimal digits, the most significant first. -/
def digitsNat (ds : List Nat) : Nat := ds.foldl (fun a d => 10 * a + d) 0

/-- The parts of a decimal numeral that `isDecimal` accepts: its sign, the digits of its
significand with `0` for each `#`, the number of those digits after its point, and its
exponent. -/
def decimalParts (body : List UInt8) : Bool × List Nat × Nat × Int :=
  let (neg, rest) := match body with
    | 45 :: r => (true, r)
    | 43 :: r => (false, r)
    | r => (false, r)
  let mant := rest.takeWhile fun c => !isMarker c
  let expo := (rest.dropWhile fun c => !isMarker c).drop 1
  let digit (c : UInt8) : Nat := if c == 35 then 0 else (c - 48).toNat
  let ds := (mant.filter (· != 46)).map digit
  let frac := ((mant.dropWhile (· != 46)).drop 1).length
  let e : Int := match expo with
    | 45 :: d => -((digitsNat (d.map digit) : Nat) : Int)
    | 43 :: d => digitsNat (d.map digit)
    | d => digitsNat (d.map digit)
  (neg, ds, frac, e)

/-- The exact integer that a decimal numeral denotes, as `#e` before it asks (§6.5.4): the
restriction for a value that is no integer, and the restriction of the range for an integer of more
than 19 digits, which no fixnum has.  The significand's digits without its leading and trailing
zeros and the exponent with the trailing zeros added decide both without a power of ten of the
exponent's size. -/
def exactDecimal (body : List UInt8) : Except Restriction Int :=
  let (neg, ds, frac, e) := decimalParts body
  let sig := ds.dropWhile (· == 0)
  if sig.isEmpty then .ok 0
  else
    let z := (sig.reverse.takeWhile (· == 0)).length
    let core := sig.take (sig.length - z)
    let q : Int := e - frac + z
    if q < 0 then .error .notInteger
    else if core.length + q.toNat > 19 then .error .range
    else
      let n : Int := (digitsNat core * 10 ^ q.toNat : Nat)
      .ok (if neg then -n else n)

/-- The value of `+inf.0`, `-inf.0`, `+nan.0`, and `-nan.0`, the names of R6RS and R7RS, in any
case. -/
def infNan (body : List UInt8) : Option Float :=
  match body.map foldByte with
  | [43, 105, 110, 102, 46, 48] => some (Float.ofBits 0x7FF0000000000000)
  | [45, 105, 110, 102, 46, 48] => some (Float.ofBits 0xFFF0000000000000)
  | [43, 110, 97, 110, 46, 48] | [45, 110, 97, 110, 46, 48] => some (Float.ofBits 0x7FF8000000000000)
  | _ => none

/-- The binary64 value of the body of a numeral of radix `r` after its prefixes that denotes no
exact integer: a special value, or a decimal numeral of radix 10. -/
def readInexact (r : Nat) (body : List UInt8) : Option Float :=
  match infNan body with
  | some x => some x
  | none => if r == 10 && isDecimal body then some (decimalValue body) else none

/-- The written form of a binary64 value (§6.10.3): `+inf.0`, `-inf.0`, `+nan.0`, or the
shortest decimal that reads back as the value, in the layout of ECMA-262's Number::toString that
`print64Ecma` writes, followed by `.0` when that layout has neither a point nor an exponent, so
that `1.0`, `100.0`, `1.5e-7`, `1e+21`, and `-0.0` read back as inexact numbers. -/
def write (x : Float) : List UInt8 :=
  if x.isNaN then [43, 110, 97, 110, 46, 48]
  else if x.isInf then (if signBit x then 45 else 43) :: [105, 110, 102, 46, 48]
  else
    let t := (Library.Numerics.Decimal.PrintFloat.print64Ecma x.toBits).toList.map (·.toUInt8)
    if t.contains 46 || t.contains 101 then t else t ++ [46, 48]

end Demos.Scheme.Semantics.Binary64
