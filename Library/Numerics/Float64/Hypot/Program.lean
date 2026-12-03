module

public import Library.Numerics.Arithmetic.Fma.Program

@[expose] public section

/-! A program of the verified compiler: `hypot x y`, `√(x² + y²)` without spurious overflow or
underflow, by Borges's corrected algorithm (C. F. Borges, Algorithm 1014, ACM TOMS 47(1), 2021,
arXiv:1904.09481).  With `a ≥ b` the magnitudes of the operands, `a` is returned when
`2 ^ 27 b ≤ a`, since then `a ≤ √(a² + b²) ≤ a (1 + 2 ^ -55)`.  Otherwise `a` and `b` are scaled
by `2 ^ -600` when `a > 2 ^ 499` and by `2 ^ 600` when `b < 2 ^ -500`, which is exact and leaves
`2 ^ -500 ≤ b ≤ a ≤ 2 ^ 499`, so that no square and no error of a square overflows or underflows.
Then `h = √(fma(a, a, b · b))`, the residual `h² - a² - b²` is
`fma(-b, b, h · h - a · a) + fma(h, h, -(h · h)) - fma(a, a, -(a · a))`, and one Newton step
`h - r / (2 h)` corrects `h` before the result is scaled back.  The fused multiply-adds are the
library's software `fma`, `Library.Numerics.Arithmetic.Fma.fma`, which rounds once and whose
correctness `FmaTheorem.fma_toBits` proves, since WebAssembly has no scalar fused multiply-add.
When the scaled result overflows, an exact comparison of `a² + b²` with the square of the
overflow threshold, on the significands in 128-bit words (`belowTop`), returns the largest finite
double where `√(a² + b²)` lies below the threshold, since the corrected root's error, about
`0.27 · 2 ^ -53` relative, cannot decide the last rounding there.  An infinite operand gives `+∞`,
a NaN one otherwise gives NaN, as C17 F.10.4.3 states.  The program is the repository's own, and the dialect has no floating-point flags, so it raises none. -/

namespace Library.Numerics.Float64.Hypot

open Library.Numerics.Arithmetic

/-- Borges's corrected `√(a² + b²)` for `0 < b ≤ a < 2 ^ 27 b`: the scaling by `2 ^ ∓600` of a
large or a small pair, `h` and its residual, the Newton step, and the scaling back. -/
def hypotCore (a b : Float) : Float :=
  let big : Bool := a > Float.ofBits 0x5F20000000000000  -- 2 ^ 499
  let small : Bool := b < Float.ofBits 0x20B0000000000000  -- 2 ^ -500
  let s := if big then Float.ofBits 0x1A70000000000000  -- 2 ^ -600
    else if small then Float.ofBits 0x6570000000000000  -- 2 ^ 600
    else 1.0
  let a1 := a * s
  let b1 := b * s
  let h := (Fma.fma a1 a1 (b1 * b1)).sqrt
  let hsq := h * h
  let asq := a1 * a1
  let r := (Fma.fma (-b1) b1 (hsq - asq) + Fma.fma h h (-hsq)) - Fma.fma a1 a1 (-asq)
  let h1 := h - r / (2.0 * h)
  let t := if big then Float.ofBits 0x6570000000000000
    else if small then Float.ofBits 0x1A70000000000000
    else 1.0
  h1 * t

/-- Whether `a² + b² < (2 ^ 1024 - 2 ^ 970)²`, exactly, for positive `a` of biased exponent 2046
and `b` of biased exponent from 2019 to 2046, where `2 ^ 1024 - 2 ^ 970` is the overflow
threshold, the midpoint between the largest finite double and `2 ^ 1024`.  With the significands
`ma` and `mb` and the biased exponent `eb` of `b`, the squares are `4 ma² · 2 ^ 1940` and
`mb² · 2 ^ (2 eb - 2150)` and the threshold's square is `(2 ^ 54 - 1)² · 2 ^ 1940`, so the test
compares `mb² · 2 ^ (2 eb - 4090)` with `(2 ^ 54 - 1)² - 4 ma²` in 128-bit words, with the floor
of the quotient for `eb < 2045`. -/
def belowTop (a b : Float) : Bool :=
  let wa := a.toBits
  let wb := b.toBits
  let ma := if (wa >>> 52) &&& 0x7FF == 0 then wa &&& 0xFFFFFFFFFFFFF
    else (wa &&& 0xFFFFFFFFFFFFF) ||| 0x10000000000000
  let mb := if (wb >>> 52) &&& 0x7FF == 0 then wb &&& 0xFFFFFFFFFFFFF
    else (wb &&& 0xFFFFFFFFFFFFF) ||| 0x10000000000000
  let eb := (wb >>> 52) &&& 0x7FF
  let sa := Fma.mul128 ma ma
  let fa := Fma.shl128 sa.1 sa.2 2
  let sb := Fma.mul128 mb mb
  -- `(2 ^ 54 - 1)² = 0xFFFFFFFFFFF · 2 ^ 64 + 0xFF80000000000001`
  if Fma.lt128 fa.1 fa.2 0xFFFFFFFFFFF 0xFF80000000000001 then
    let d := Fma.sub128 0xFFFFFFFFFFF 0xFF80000000000001 fa.1 fa.2
    if eb ≥ 2045 then
      let v := Fma.shl128 sb.1 sb.2 (2 * eb - 4090)
      Fma.lt128 v.1 v.2 d.1 d.2
    else
      let q := Fma.shr128 sb.1 sb.2 (4090 - 2 * eb)
      Fma.lt128 q.1 q.2 d.1 d.2
  else false

/-- C's `hypot`: `+∞` for an infinite operand, NaN for a NaN operand otherwise, the larger
magnitude `a` when `2 ^ 27 b ≤ a` for the smaller `b`, and `hypotCore a b` otherwise.  When
`hypotCore a b` overflows, the largest finite double replaces `+∞` exactly when
`a² + b² < (2 ^ 1024 - 2 ^ 970)²`, where the nearest-even rounding of `√(a² + b²)` is finite. -/
def hypot (x y : Float) : Float :=
  let ax := x.abs
  let ay := y.abs
  let wa := ax.toBits
  let wb := ay.toBits
  if wa == 0x7FF0000000000000 || wb == 0x7FF0000000000000 then Float.ofBits 0x7FF0000000000000
  else if wa > 0x7FF0000000000000 || wb > 0x7FF0000000000000 then Float.ofBits 0x7FF8000000000000
  else
    let a := if wa < wb then ay else ax
    let b := if wa < wb then ax else ay
    if b * Float.ofBits 0x41A0000000000000 ≤ a then a  -- 2 ^ 27
    else
      let r := hypotCore a b
      if r.toBits == 0x7FF0000000000000 && belowTop a b then Float.ofBits 0x7FEFFFFFFFFFFFFF
      else r

end Library.Numerics.Float64.Hypot
