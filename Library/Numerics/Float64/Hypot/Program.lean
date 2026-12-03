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
An infinite operand gives `+∞`, a NaN one otherwise gives NaN, as C17 F.10.4.3 states.  The
program is the repository's own, and the dialect has no floating-point flags, so it raises none. -/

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

/-- C's `hypot`: `+∞` for an infinite operand, NaN for a NaN operand otherwise, the larger
magnitude `a` when `2 ^ 27 b ≤ a` for the smaller `b`, and `hypotCore a b` otherwise. -/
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
    else hypotCore a b

end Library.Numerics.Float64.Hypot
