module

public import Library.Numerics.Arithmetic.Fma.Program

@[expose] public section

/-! A program of the verified compiler: the rounding and exponent functions of the C library for
binary64, C17 7.12.9 and 7.12.6 with Annex F, written on the words of the operands.  `floor`,
`ceil`, `trunc`, `round` (ties away from zero), and `rint` (ties to even) round the magnitude of
a finite operand of biased exponent `e ≤ 1074` to an integer: below `1/2` (`e < 1022`) directly,
and otherwise by a shift of the significand by `1075 - e` bits and a test of the bits that the
shift drops.  The integer converts exactly to a double, and the operand's sign bit is ORed into
the result, so a zero result keeps the operand's sign.  An operand of biased exponent 1075 or more
is an integer, an infinity, or a NaN, and the functions return it.  `frexp`, `ilogb`, and `logb`
read the exponent field, and for a subnormal operand the position of the significand's highest
bit, `Fma.msb64`.  `ldexp` and `scalbn` pass the significand and the exponent of its last bit, with
`n` added, to `Fma.roundPack`, which rounds the product to the nearest double, ties to even, and
gives a zero or an infinity of the operand's sign when the product underflows or overflows.  The
program is the repository's own, and the dialect has no floating-point flags, so the functions
raise none. -/

namespace Library.Numerics.Float64.Rounding

open Library.Numerics.Arithmetic

/-- The magnitude of the finite word `w` of biased exponent at most 1074, rounded to an integer in
mode `mode`: 0 rounds toward zero, 1 away from zero, 2 to nearest with ties away from zero, and 3 to
nearest with ties to even.  Below `1/2` the result is 0, or 1 away from zero for a nonzero
magnitude.  Otherwise the magnitude is the significand `m` over `2 ^ s`, `s = 1075 - e`, with the
integer part `q` and the remainder `r` below `2 ^ s`. -/
def roundMag (mode w : UInt64) : UInt64 :=
  let e := (w >>> 52) &&& 0x7FF
  if e < 1022 then
    if mode == 1 && w <<< 1 != 0 then 1 else 0
  else
    let s := 1075 - e
    let m := (w &&& 0xFFFFFFFFFFFFF) ||| 0x10000000000000
    let q := m >>> s
    let r := m - (q <<< s)
    let half := (1 : UInt64) <<< (s - 1)
    if mode == 0 then q
    else if mode == 1 then (if r == 0 then q else q + 1)
    else if mode == 2 then (if r < half then q else q + 1)
    else if r < half || (r == half && q &&& 1 == 0) then q else q + 1

/-- `x` rounded to an integer in mode `mode` on its magnitude, with the sign of `x`: `x` itself
when its biased exponent is 1075 or more, so for integers from `2 ^ 52` on, infinities, and NaNs. -/
def roundWith (mode : UInt64) (x : Float) : Float :=
  let w := x.toBits
  if (w >>> 52) &&& 0x7FF ≥ 1075 then x
  else Float.ofBits ((roundMag mode w).toFloat.toBits ||| (w &&& 0x8000000000000000))

/-- C's `trunc`: `x` rounded toward zero. -/
def trunc (x : Float) : Float := roundWith 0 x

/-- C's `floor`: the greatest integer not above `x`, which rounds the magnitude of a negative `x`
away from zero. -/
def floor (x : Float) : Float := roundWith (x.toBits >>> 63) x

/-- C's `ceil`: the least integer not below `x`, which rounds the magnitude of a positive `x` away
from zero. -/
def ceil (x : Float) : Float := roundWith ((x.toBits >>> 63) ^^^ 1) x

/-- C's `round`: the integer nearest to `x`, halfway cases away from zero. -/
def round (x : Float) : Float := roundWith 2 x

/-- C's `rint` in the default rounding mode: the integer nearest to `x`, halfway cases to even. -/
def rint (x : Float) : Float := roundWith 3 x

/-- C's `frexp`: a significand `m` with `1/2 ≤ |m| < 1` and an exponent `k` with `x = m 2 ^ k`, for
a finite nonzero `x`, and `(x, 0)` for a zero, an infinity, or a NaN.  The significand keeps the
sign and the fraction field of `x` under the exponent field 1022 of `[1/2, 1)`; a subnormal
fraction is first shifted until its highest bit reaches bit 52, which the field drops. -/
def frexp (x : Float) : Float × Int64 :=
  let w := x.toBits
  let e := (w >>> 52) &&& 0x7FF
  let f := w &&& 0xFFFFFFFFFFFFF
  if e == 0x7FF || w <<< 1 == 0 then (x, 0)
  else
    let sh := if e == 0 then 52 - Fma.msb64 f else 0
    let k := if e == 0 then (0 : Int64) - 1021 - sh.toInt64 else e.toInt64 - 1022
    (Float.ofBits ((w &&& 0x8000000000000000) ||| 0x3FE0000000000000 |||
      ((f <<< sh) &&& 0xFFFFFFFFFFFFF)), k)

/-- C's `ilogb`: the exponent `k` of `2 ^ k ≤ |x| < 2 ^ (k + 1)` for a finite nonzero `x`, and
`FP_ILOGB0 = -2147483647` for a zero, `INT_MAX = 2147483647` for an infinity, and
`FP_ILOGBNAN = 2147483647` for a NaN, the values of the GNU C library on AArch64. -/
def ilogb (x : Float) : Int64 :=
  let w := x.toBits
  let e := (w >>> 52) &&& 0x7FF
  let f := w &&& 0xFFFFFFFFFFFFF
  if e == 0x7FF then 2147483647
  else if e == 0 then (if f == 0 then -2147483647 else (Fma.msb64 f).toInt64 - 1074)
  else e.toInt64 - 1023

/-- C's `logb`: the exponent of `ilogb` as a double for a finite nonzero `x`, `-∞` for a zero,
`+∞` for an infinity, and NaN for a NaN. -/
def logb (x : Float) : Float :=
  let w := x.toBits
  if (w >>> 52) &&& 0x7FF == 0x7FF then x.abs
  else if w <<< 1 == 0 then Float.ofBits 0xFFF0000000000000
  else (ilogb x).toFloat

/-- C's `copysign`: the magnitude of `x` with the sign of `y`.  `Float.ofBits` gives the canonical
NaN for a NaN `x`. -/
def copysign (x y : Float) : Float :=
  Float.ofBits ((x.toBits &&& 0x7FFFFFFFFFFFFFFF) ||| (y.toBits &&& 0x8000000000000000))

/-- The bits of the double nearest to `(-1) ^ s · m · 2 ^ k`, ties to even, for a sign `s` of 0 or
1 and a nonzero `m`: the zero of sign `s` when `k < -1140`, where the product lies below
`2 ^ -1076`, the infinity of sign `s` when `k > 1023`, where it reaches `2 ^ 1024`, and otherwise
`Fma.roundPack` with the exponent offset 2400 that it takes. -/
def scaleBits (s m : UInt64) (k : Int64) : UInt64 :=
  if k < -1140 then s <<< 63
  else if k > 1023 then (s <<< 63) ||| 0x7FF0000000000000
  else Fma.roundPack s (k + 2400).toUInt64 0 m

/-- C's `ldexp`: `x · 2 ^ n` rounded to the nearest double, ties to even, and `x` itself for a
zero, an infinity, or a NaN.  A finite `x` is `m · 2 ^ (max e 1 - 1075)` for its significand `m`
and biased exponent `e`, and `n` is first clamped to `[-3000, 3000]`, which changes no result and
keeps the sum of exponents in range. -/
def ldexp (x : Float) (n : Int64) : Float :=
  let w := x.toBits
  let e := (w >>> 52) &&& 0x7FF
  if e == 0x7FF || w <<< 1 == 0 then x
  else
    let f := w &&& 0xFFFFFFFFFFFFF
    let m := if e == 0 then f else f ||| 0x10000000000000
    let e1 := if e == 0 then (1 : UInt64) else e
    let k := e1.toInt64 - 1075 + max (-3000) (min 3000 n)
    Float.ofBits (scaleBits (w >>> 63) m k)

/-- C's `scalbn`, which equals `ldexp` for a binary format. -/
def scalbn (x : Float) (n : Int64) : Float := ldexp x n

end Library.Numerics.Float64.Rounding
