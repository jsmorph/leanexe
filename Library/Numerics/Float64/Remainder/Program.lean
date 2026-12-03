module

public import Library.Numerics.Arithmetic.Fma.Program
public import LeanExe.Dialect.Loop

@[expose] public section

/-! A program of the verified compiler: the remainder functions of the C library for binary64,
C17 7.12.10 with Annex F (F.10.7).  `fmod x y` is `x - trunc(x / y) · y` and `remainder x y` is
`x - n · y` for the integer `n` nearest to `x / y`, ties to even, the remainder of IEEE 754-2019
5.3.1; `remquo` returns the remainder and the low 31 bits of `|n|` with the sign of `x / y`.  Each
result is exact.  A finite nonzero operand is `m · 2 ^ (e - 1075)` with its significand
`m < 2 ^ 53` and grid exponent `e = max E 1` of its biased exponent `E`.  When `e_x ≥ e_y`, the
remainder of `m_x · 2 ^ (e_x - e_y)` by `m_y` takes one division of words and then 11 bits of the
shift at a time, each step a division of a word below `2 ^ 64` by `m_y`, and the step's quotient
shifts into the quotient's low word.  When `e_x < e_y` the quotient is 0.  The remainder `r`, below
`2 ^ 53` at the grid exponent of the smaller operand, packs into a word without rounding.  The
program is the repository's own, and the dialect has no floating-point flags, so the functions
raise none. -/

namespace Library.Numerics.Float64.Remainder

open Library.Numerics.Arithmetic

/-- The significand of a finite word: its fraction field, with the hidden bit for a nonzero
exponent field. -/
def sig (w : UInt64) : UInt64 :=
  if (w >>> 52) &&& 0x7FF == 0 then w &&& 0xFFFFFFFFFFFFF
  else (w &&& 0xFFFFFFFFFFFFF) ||| 0x10000000000000

/-- The grid exponent of a finite word: its exponent field, or 1 for a subnormal word. -/
def gexp (w : UInt64) : UInt64 :=
  if (w >>> 52) &&& 0x7FF == 0 then 1 else (w >>> 52) &&& 0x7FF

/-- `(r · 2 ^ k) mod y` and the low word of `q · 2 ^ k + (r · 2 ^ k) / y`, for `r < y < 2 ^ 53` and
`k ≤ 11`. -/
def shiftStep (y k : UInt64) (s : UInt64 × UInt64) : UInt64 × UInt64 :=
  let t := s.1 <<< k
  (t % y, (s.2 <<< k) + t / y)

/-- `(x · 2 ^ d) mod y` and the low word of `(x · 2 ^ d) / y`, for `0 < y < 2 ^ 53`: one division,
then `d / 11` steps of 11 bits and one of `d % 11` bits. -/
def shiftRem (x y d : UInt64) : UInt64 × UInt64 :=
  let s := LeanExe.loop (d / 11) (x % y, x / y) fun _ s => shiftStep y 11 s
  shiftStep y (d % 11) s

/-- The bits of `(-1) ^ s · r · 2 ^ (e - 1075)` for a sign `s` of 0 or 1, `r < 2 ^ 53`, and
`1 ≤ e ≤ 2046`, which binary64 represents exactly: the zero of sign `s` for `r = 0`, a subnormal
word when `r · 2 ^ (e - 1) < 2 ^ 52`, and otherwise the normal word whose significand is `r`
shifted until its highest bit `p` reaches bit 52, with the exponent field `e + p - 52`. -/
def packExact (s r e : UInt64) : UInt64 :=
  if r == 0 then s <<< 63
  else
    let p := Fma.msb64 r
    if e + p ≥ 53 then
      (s <<< 63) ||| ((e + p - 52) <<< 52) ||| ((r <<< (52 - p)) &&& 0xFFFFFFFFFFFFF)
    else (s <<< 63) ||| (r <<< (e - 1))

/-- The exact division of the magnitudes of finite nonzero `x` and `y`: `(r, q, b, e)` with
`|x| = (Q b + r) 2 ^ (e - 1075)`, `|y| = b 2 ^ (e - 1075)`, `r < b`, and `q` the low word of the
integer `Q`, when `e_x + 1 ≥ e_y`.  For `e_x ≥ e_y` the grid is that of `y`, and for
`e_x + 1 = e_y` it is that of `x`, with `Q = 0` and `b = 2 m_y`. -/
def divRem (wx wy : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let ex := gexp wx
  let ey := gexp wy
  if ex ≥ ey then
    let rq := shiftRem (sig wx) (sig wy) (ex - ey)
    (rq.1, rq.2, sig wy, ey)
  else (sig wx, 0, sig wy <<< 1, ex)

/-- The case of `fmod`, `remainder`, and `remquo` that C17 F.10.7 makes a NaN: a NaN operand, an
infinite `x`, or a zero `y`. -/
def invalid (wx wy : UInt64) : Bool :=
  (wx >>> 52) &&& 0x7FF == 0x7FF || ((wy >>> 52) &&& 0x7FF == 0x7FF && wy &&& 0xFFFFFFFFFFFFF != 0) ||
    wy <<< 1 == 0

/-- The case in which the three functions return `x`: an infinite `y`, a zero `x`, or a grid
exponent of `x` below that of `y` by 2 or more, where `|x| < |y| / 2`. -/
def keeps (wx wy : UInt64) : Bool :=
  (wy >>> 52) &&& 0x7FF == 0x7FF || wx <<< 1 == 0 || gexp wx + 1 < gexp wy

/-- C's `fmod`: `x - trunc(x / y) · y`, exact, with the sign of `x`; NaN for a NaN operand, an
infinite `x`, or a zero `y`, and `x` for an infinite `y`. -/
def fmod (x y : Float) : Float :=
  let wx := x.toBits
  let wy := y.toBits
  if invalid wx wy then Float.ofBits 0x7FF8000000000000
  else if keeps wx wy then x
  else
    let d := divRem wx wy
    Float.ofBits (packExact (wx >>> 63) d.1 d.2.2.2)

/-- C's `remquo`: the IEEE remainder `x - n · y` with `n` the integer nearest to `x / y`, ties to
even, and the low 31 bits of `|n|` with the sign of `x / y`; for the cases of `invalid`, NaN and 0,
and for an infinite `y`, `x` and 0. -/
def remquo (x y : Float) : Float × Int64 :=
  let wx := x.toBits
  let wy := y.toBits
  if invalid wx wy then (Float.ofBits 0x7FF8000000000000, 0)
  else if keeps wx wy then (x, 0)
  else
    let d := divRem wx wy
    let r := d.1
    let q := d.2.1
    let b := d.2.2.1
    let up := r + r > b || (r + r == b && q &&& 1 == 1)
    let r' := if up then b - r else r
    let n := (if up then q + 1 else q) &&& 0x7FFFFFFF
    let s := if up then (wx >>> 63) ^^^ 1 else wx >>> 63
    (Float.ofBits (packExact s r' d.2.2.2),
      if ((wx ^^^ wy) >>> 63) == 1 then 0 - n.toInt64 else n.toInt64)

/-- C's `remainder`: the IEEE remainder of `remquo`. -/
def remainder (x y : Float) : Float := (remquo x y).1

end Library.Numerics.Float64.Remainder
