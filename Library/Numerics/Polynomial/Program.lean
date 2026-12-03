module

public import Library.Numerics.Interval.Program
public import Library.Numerics.ErrorFree.Program
public import LeanExe.Dialect.Loop

@[expose] public section

/-!
Evaluation of polynomials and Chebyshev series in binary64.  An array `a` of `n + 1` coefficients
holds `a[i]`, the coefficient of `x^i`, and an array `c` holds `c[k]`, the coefficient of the
Chebyshev polynomial `T_k`, with weight 1 for `c[0]`.  The empty array is the zero polynomial.
-/

namespace Library.Numerics.Polynomial

open Library.Numerics.Interval

/-- Horner's rule, TAOCP §4.6.4: `p ← aₙ`, then `p ← x p + aᵢ` for `i` from `n - 1` down to 0. -/
def horner (a : Array Float) (x : Float) : Float :=
  let n := a.size.toUInt64
  if n == 0 then 0.0
  else LeanExe.loop (n - 1) a[(n - 1).toNat]! fun i p => x * p + a[(n - 2 - i).toNat]!

/-- The value and the derivative by the paired recurrence: `d ← x d + p` with the `p` of the
previous step, then `p ← x p + aᵢ`, from `p = aₙ` and `d = 0`. -/
def hornerDeriv (a : Array Float) (x : Float) : Float × Float :=
  let n := a.size.toUInt64
  if n == 0 then (0.0, 0.0)
  else LeanExe.loop (n - 1) (a[(n - 1).toNat]!, 0.0) fun i s =>
    (x * s.1 + a[(n - 2 - i).toNat]!, x * s.2 + s.1)

/-- Horner's rule in the outward-rounded interval arithmetic, rejected when `X` is rejected. -/
def hornerI (a : Array Float) (X : Interval) : Interval :=
  let n := a.size.toUInt64
  if X.status == 0 then
    if n == 0 then point 0.0
    else LeanExe.loop (n - 1) (point a[(n - 1).toNat]!) fun i p =>
      add (mul X p) (point a[(n - 2 - i).toNat]!)
  else rejected

/-- The paired recurrence in interval arithmetic: intervals of the values and of the derivatives
of the polynomial on `X`. -/
def hornerDerivI (a : Array Float) (X : Interval) : Interval × Interval :=
  let n := a.size.toUInt64
  if X.status == 0 then
    if n == 0 then (point 0.0, point 0.0)
    else LeanExe.loop (n - 1) (point a[(n - 1).toNat]!, point 0.0) fun i s =>
      (add (mul X s.1) (point a[(n - 2 - i).toNat]!), add (mul X s.2) s.1)
  else (rejected, rejected)

/-- A binary64 point of `X`: the rounded midpoint, moved into `[X.lo, X.hi]`. -/
def center (X : Interval) : Float :=
  fmin (fmax X.lo (0.5 * X.lo + 0.5 * X.hi)) X.hi

/-- The centered form `p(c) + p'(X) (X - c)` at the point `c = center X`. -/
def centered (a : Array Float) (X : Interval) : Interval :=
  let c := point (center X)
  add (hornerI a c) (mul (hornerDerivI a X).2 (sub X c))

/-- Clenshaw's recurrence: `bₖ = 2 x bₖ₊₁ - bₖ₊₂ + cₖ` for `k` from `n` down to 1, from
`bₙ₊₁ = bₙ₊₂ = 0`, then `x b₁ - b₂ + c₀`, the series `Σₖ cₖ Tₖ(x)` with weight 1 for `c₀`. -/
def clenshaw (c : Array Float) (x : Float) : Float :=
  let n := c.size.toUInt64
  if n == 0 then 0.0
  else
    let t := x + x
    let s := LeanExe.loop (n - 1) ((0.0 : Float), (0.0 : Float)) fun i s =>
      (t * s.1 - s.2 + c[(n - 1 - i).toNat]!, s.1)
    x * s.1 - s.2 + c[(0 : UInt64).toNat]!

/-- Compensated Horner of Graillat, Langlois, and Louvet: Horner's rule with each product by
Dekker's TwoProduct and each sum by Knuth's TwoSum, whose errors `π` and `σ` form the coefficients
`π + σ` of a correction that Horner's rule evaluates in the same loop, added to the value at the
end. -/
def compHorner (a : Array Float) (x : Float) : Float :=
  let n := a.size.toUInt64
  if n == 0 then 0.0
  else
    let s := LeanExe.loop (n - 1) (a[(n - 1).toNat]!, (0.0 : Float)) fun i st =>
      let (p, pe) := Library.Numerics.ErrorFree.twoProduct x st.1
      let (h, se) := Library.Numerics.ErrorFree.twoSum p a[(n - 2 - i).toNat]!
      (h, x * st.2 + (pe + se))
    s.1 + s.2

end Library.Numerics.Polynomial
