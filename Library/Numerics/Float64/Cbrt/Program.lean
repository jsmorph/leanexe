module

public import Library.Numerics.Arithmetic.Fma.Program
public import Library.Numerics.Float64.Pow.Program

@[expose] public section

/-! A program of the verified compiler: `cbrt x`, the real cube root of a binary64 number.  A
finite nonzero `|x|` is `m · 2 ^ (3 q)` with `1 ≤ m < 8`: the significand, shifted to bit 52 when
`x` is subnormal, and the exponent `e` of its leading bit, written `e + 2097 = 3 Q + r` with
`r < 3`, give `m` the exponent field `1023 + r` and `q = Q - 699`.  The first approximation is
`y = pow(m, 1/3)` with the library's `pow`, whose theorem bounds it within one step of `m ^ (1/3)`
rounded, so within `2 ^ -49` of the cube root.  One Newton step `y - (y³ - m) / (3 y²)` corrects
it: the residual `y³ - m` is `fma(y, y · y, -m) + y · fma(y, y, -(y · y))`, nearly exact, so the
corrected value lies within `2 ^ -90` relative of the cube root before its last rounding.  The
result is `y 2 ^ q - c 2 ^ q` for the correction `c`, with the sign of `x`.  This method stands in
for CORE-MATH's correctly rounded `cbrt` because its proof rests on the existing theorems of
`pow` and of the software `fma`; its bound is one step, where CORE-MATH's is correct rounding.
Zeros, infinities, and NaN return `x + x`, which keeps the sign of a zero or an infinity, as C17
F.10.4.1 states.  The program is the repository's own, and the dialect has no floating-point
flags, so it raises none. -/

namespace Library.Numerics.Float64.Cbrt

open Library.Numerics.Arithmetic Library.Numerics.Float64

/-- The cube root of `m` in `[1, 8)` before the scaling, corrected by one Newton step: `y` and the
correction `c` with `y - c` close to `m ^ (1/3)`, with the tables of `pow`. -/
def cbrtCoreWith (logTab expTab : Array UInt64) (m : Float) : Float × Float :=
  let y := Pow.powWith logTab expTab m (Float.ofBits 0x3FD5555555555555)  -- 1/3 rounded down
  let p := y * y
  let e2 := Fma.fma y y (-p)
  let res := Fma.fma y p (-m) + y * e2
  (y, res / (3.0 * p))

/-- C's `cbrt`, with the tables of `pow`. -/
def cbrtWith (logTab expTab : Array UInt64) (x : Float) : Float :=
  let w := x.toBits
  let e := (w >>> 52) &&& 0x7FF
  if e == 0x7FF || w <<< 1 == 0 then x + x
  else
    let f := w &&& 0xFFFFFFFFFFFFF
    let sh := if e == 0 then 52 - Fma.msb64 f else 0
    let n := if e == 0 then f <<< sh else f ||| 0x10000000000000
    let t := if e == 0 then 1075 - sh else e + 1074
    let m := Float.ofBits (((1023 + t % 3) <<< 52) ||| (n &&& 0xFFFFFFFFFFFFF))
    let s := Float.ofBits ((t / 3 + 324) <<< 52)
    let yc := cbrtCoreWith logTab expTab m
    let v := yc.1 * s - yc.2 * s
    if w >>> 63 == 1 then -v else v

/-- C's `cbrt`, from the tables `Pow.powLogTable` and `Exp.expTable`. -/
def cbrt (x : Float) : Float := cbrtWith Pow.powLogTable Exp.expTable x

end Library.Numerics.Float64.Cbrt
