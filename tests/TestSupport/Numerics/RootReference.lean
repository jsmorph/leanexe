module

public import TestSupport.Numerics.Reference

@[expose] public section

/-! References for the checks of `hypot`, `cbrt`, and the logistic family: integer square and cube
roots, and quotients of integers, rounded to the nearest double.  A root or quotient `r` that is
not exact becomes `2 r + 1` at one more bit of scale, which lies strictly between `r` and `r + 1`,
so that rounding it to 53 bits gives the nearest double of the exact value when `r` has at least
55 bits. -/

namespace TestSupport.Numerics.RootReference

open Reference

/-- `⌊√n⌋`, by Newton's iteration from a value above the root. -/
def isqrt (n : Nat) : Nat := Id.run do
  if n == 0 then return 0
  let mut x := 2 ^ (Nat.log2 n / 2 + 1)
  for _ in [0:4096] do
    let y := (x + n / x) / 2
    if y ≥ x then break
    x := y
  return x

/-- `⌊∛n⌋`, by Newton's iteration from a value above the root. -/
def icbrt (n : Nat) : Nat := Id.run do
  if n == 0 then return 0
  let mut x := 2 ^ (Nat.log2 n / 3 + 1)
  for _ in [0:4096] do
    let y := (2 * x + n / (x * x)) / 3
    if y ≥ x then break
    x := y
  -- the iteration stops at the root or one above it
  while x * x * x > n do x := x - 1
  return x

/-- The double nearest to `v · 2 ^ s`, where `v` is the floor of the exact value scaled by `2 ^ -s`
and `exact` tells whether it equals it. -/
def sticky (negative : Bool) (v : Nat) (exact : Bool) (s : Int) : Float :=
  let w : Int := 2 * v + if exact then 0 else 1
  toFloat (if negative then -w else w) (s - 1)

/-- The double nearest to `num / den · 2 ^ s` for `den > 0`. -/
def quotient (negative : Bool) (num den : Nat) (s : Int) : Float :=
  if num == 0 then (if negative then -0.0 else 0.0)
  else
    let k : Nat := (66 + Nat.log2 den - Nat.log2 num : Int).toNat
    let q := num * 2 ^ k / den
    sticky negative q (q * den == num * 2 ^ k) (s - k)

end TestSupport.Numerics.RootReference
