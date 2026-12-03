module

public import Library.Numerics.Float64.Rounding.Program
public import Library.Numerics.Float64.Remainder.Program
public import Library.Numerics.Float64.Hypot.Program
public import Library.Numerics.Float64.Cbrt.Program
public import Library.Numerics.Float64.SinCos.Program
public import Library.Numerics.Float64.LogSumExp.Program
public import TestSupport.Host

@[expose] public section

/-! Module cases of the rounding and exponent functions, the remainders, `hypot`, `cbrt`,
`sincos`, the logistic function, `log1pexp`, and `logsumexp`: each export at the special values
of C17 Annex F, both zeros, subnormals, the largest finite double, the halfway cases of the
rounding functions, the ends of the exponent range for `ldexp`, `scalbn`, `frexp`, and `ilogb`,
quotients near ties and near overflow for the remainders, operands of `hypot` whose squares
overflow or underflow, and arrays of `logsumexp` whose differences overflow.  The expected values
come from native Lean. -/

namespace TestSupport.Numerics.Float64Cases

open TestSupport.Host Library.Numerics.Float64

def bits (w : UInt64) : Float := Float.ofBits w

/-- Both zeros, subnormals, the smallest normal, the largest finite, small and large magnitudes
of each sign, both infinities, and NaN. -/
def specials : List Float :=
  [0.0, -0.0, bits 1, bits 0x8000000000000001, bits 0x000FFFFFFFFFFFFF, bits 0x0010000000000000,
    bits 0x7FEFFFFFFFFFFFFF, bits 0xFFEFFFFFFFFFFFFF, 1e-300, -1e-300, 1e-20, 0.5, -0.5, 1.0,
    -1.0, 2.0, -3.25, 10.0, 100.0, 1e300, -1e300, inf, -inf, nan]

/-- Halfway cases and near-halfway cases of the rounding functions, and the ends of exact
integers. -/
def halves : List Float :=
  [1.5, 2.5, -1.5, -2.5, 3.5, -0.5, 0.49999999999999994, -0.49999999999999994,
    4503599627370495.5, -4503599627370495.5, 4503599627370496.0, 9007199254740991.0,
    9007199254740992.0, 0.9999999999999999, 1.0000000000000002, 123.456, -123.456]

def sweep (a d : Float) (n : Nat) : List Float := (List.range n).map fun i => a + i.toFloat * d

def pairs (xs ys : List Float) : List (Float × Float) := xs.flatMap fun x => ys.map (x, ·)

def unary (m name : String) (f : Float → Float) (xs : List Float) : IO Unit :=
  for x in xs do
    line m name "f64" [fl x] s!"{(f x).toBits}"

def binary (m name : String) (f : Float → Float → Float) (xs : List (Float × Float)) : IO Unit :=
  for (x, y) in xs do
    line m name "f64" [fl x, fl y] s!"{(f x y).toBits}"

/-- Exponents at the ends of the binary64 range and of `Int64`. -/
def exponents : List Int64 :=
  [0, 1, -1, 52, -52, 53, 1023, 1024, -1022, -1023, -1074, -1075, -1076, 2046, -2046, 2098,
    -2098, 2147483647, -2147483648, 9223372036854775807, -9223372036854775808]

def roundingCases : IO Unit := do
  let xs := specials ++ halves ++ sweep (-6.0) 0.25 49
  for (name, f) in [("trunc", Rounding.trunc), ("floor", Rounding.floor), ("ceil", Rounding.ceil),
      ("round", Rounding.round), ("rint", Rounding.rint), ("logb", Rounding.logb)] do
    unary "rounding" name f xs
  for x in xs do
    let r := Rounding.frexp x
    line "rounding" "frexp" "list:f64,i64" [fl x] s!"{r.1.toBits} {r.2.toUInt64}"
    line "rounding" "ilogb" "i64" [fl x] s!"{(Rounding.ilogb x).toUInt64}"
  binary "rounding" "copysign" Rounding.copysign
    (pairs [0.0, -0.0, 1.5, -1.5, bits 1, inf, -inf, nan] [0.0, -0.0, 2.0, -2.0, inf, -inf, nan])
  for x in [0.0, -0.0, bits 1, bits 0x8000000000000001, bits 0x000FFFFFFFFFFFFF,
      bits 0x0010000000000000, bits 0x7FEFFFFFFFFFFFFF, 1.0, -1.0, 0.75, 1.5, 3.0,
      bits 0x0000000000000003, bits 0x001FFFFFFFFFFFFF, inf, -inf, nan] do
    for n in exponents do
      line "rounding" "ldexp" "f64" [fl x, u n.toUInt64] s!"{(Rounding.ldexp x n).toBits}"
      line "rounding" "scalbn" "f64" [fl x, u n.toUInt64] s!"{(Rounding.scalbn x n).toBits}"

def remainderCases : IO Unit := do
  let ops := pairs [0.0, -0.0, 1.0, -1.0, 5.5, -5.5, 7.0, 1e300, -1e300, bits 1, bits 0x7FEFFFFFFFFFFFFF,
      bits 0x000FFFFFFFFFFFFF, inf, -inf, nan]
    [0.0, -0.0, 1.0, -1.0, 2.0, 3.0, -3.0, 0.1, bits 1, bits 0x0010000000000000, 1e-300,
      bits 0x7FEFFFFFFFFFFFFF, inf, -inf, nan]
  -- quotients near halfway cases and near the end of the exponent range
  let ties := [(2.5, 1.0), (3.5, 1.0), (-2.5, 1.0), (-3.5, -1.0), (5.0, 2.0), (7.0, 2.0),
    (6.0, 4.0), (10.0, 4.0), (0.75, 0.5), (1.25, 0.5), (bits 0x7FEFFFFFFFFFFFFF, bits 1),
    (bits 0x7FEFFFFFFFFFFFFF, 3.0), (bits 0x7FEFFFFFFFFFFFFF, 0.75), (1e308, 1e-308),
    (bits 0x0010000000000001, bits 0x0000000000000002), (9007199254740993.0, 2.0),
    (9007199254740995.0, 2.0), (4503599627370497.0, 2.0)]
  binary "remainder" "fmod" Remainder.fmod (ops ++ ties)
  binary "remainder" "remainder" Remainder.remainder (ops ++ ties)
  for (x, y) in ops ++ ties do
    let r := Remainder.remquo x y
    line "remainder" "remquo" "list:f64,i64" [fl x, fl y] s!"{r.1.toBits} {r.2.toUInt64}"

def hypotCases : IO Unit := do
  let xs := [0.0, -0.0, bits 1, bits 0x000FFFFFFFFFFFFF, bits 0x0010000000000000, 1e-300,
    1e-160, 3.0, -4.0, 1.0, 1e150, 1e154, 1e300, bits 0x7FEFFFFFFFFFFFFF, inf, -inf, nan]
  binary "hypot" "hypot" Hypot.hypot (pairs xs xs ++
    [(3.0, 4.0), (5.0, 12.0), (1e308, 1e308), (bits 0x7FEFFFFFFFFFFFFF, bits 0x7FEFFFFFFFFFFFFF),
      (1e-308, 1e-308), (bits 1, bits 1), (1.0, 1e-8), (1.0, 1e-9), (1.0, 7.450580596923828e-9),
      (6.0e153, 6.0e153), (1.5e-154, 1.5e-154),
      (bits 0x7FEFFFFFFFFFFF72, bits 0x7E87CA6EE3299D81),
      (bits 0x7E87CA6EE3299D81, bits 0x7FEFFFFFFFFFFF72)])

def cbrtCases : IO Unit :=
  unary "cbrt" "cbrt" Cbrt.cbrt (specials ++ [27.0, -8.0, 3.0, 1e-310, -1e-310, 0.001, 1e30,
    bits 0x7FEFFFFFFFFFFFFF, 0.125, 64.0, 1000.0] ++ sweep (-50.0) 3.7 30)

def sincosCases : IO Unit :=
  for x in specials ++ [0.785398163397448, 1.5707963267948966, 3.141592653589793, 1e6, 1e22,
      -1e22, 7.450580596923828e-9] ++ sweep (-8.0) 0.55 30 do
    let r := SinCos.sincos x
    line "sincos" "sincos" "list:f64,f64" [fl x] s!"{r.1.toBits} {r.2.toBits}"

def logsumexpCases : IO Unit := do
  let xs := specials ++ [-745.0, -744.0, -709.0, -708.0, -40.0, -37.0, 36.0, 37.0, 40.0, 709.0,
    710.0, 745.0, 1e-17, -1e-17] ++ sweep (-30.0) 1.7 36
  unary "logsumexp" "logistic" LogSumExp.logistic xs
  unary "logsumexp" "log1pexp" LogSumExp.log1pexp xs
  let top := bits 0x7FEFFFFFFFFFFFFF
  let arrays : List (List Float) :=
    [[], [-inf], [-inf, -inf], [nan], [1.0, nan], [inf], [inf, -inf], [inf, nan], [nan, inf],
      [0.0], [0.0, 0.0], [-0.6931471805599453, -0.6931471805599453], [1e308, 1e308],
      [-1e308, 1e308], [top, -top], [-top, -top], [-745.0, 0.0], [1000.0, 1000.5], [-inf, 2.0],
      [1.0, 2.0, 3.0], [-1.0, -2.0, -3.0, -inf], [bits 1, -(bits 1)], [700.0, -700.0]] ++
      floatArrays
  for a in arrays do
    line "logsumexp" "logsumexp" "f64" [arrF a] s!"{(LogSumExp.logsumexp a.toArray).toBits}"

def cases : IO Unit := do
  roundingCases
  remainderCases
  hypotCases
  cbrtCases
  sincosCases
  logsumexpCases

end TestSupport.Numerics.Float64Cases
