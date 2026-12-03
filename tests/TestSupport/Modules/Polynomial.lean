module

public import Library.Numerics.Polynomial.Program
public import TestSupport.Host

@[expose] public section

/-! The inputs of the verified compiler's cases of the polynomial family, and the case lines that
native Lean computes for them. -/

namespace Library.Numerics.Polynomial.Cases

open TestSupport.Host Library.Numerics.Interval

/-- The binomial coefficient by Pascal's rule. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- The coefficients of `(x - 1)^n`, from the constant term up. -/
def binomialRoot (n : Nat) : List Float :=
  (List.range (n + 1)).map fun i =>
    let b := (binom n i).toUInt64.toFloat
    if (n - i) % 2 == 0 then b else -b

/-- `len` arbitrary coefficients between -10 and 10. -/
def arbitrary (len seed : Nat) : List Float :=
  (List.range len).map fun i => small (seed + 7 * i)

/-- The polynomials of the cases: the empty array, constants, `(x - 1)^n` expanded for several
`n`, arbitrary coefficients of degrees 1 to 20, coefficients near the ends of the binary64 range,
and arrays with an infinite or NaN coefficient, which the programs carry into their results. -/
def polys : List (List Float) :=
  [[], [3.0], [-0.0], [1.0, -2.0, 1.0]] ++
    ([3, 5, 8, 12].map binomialRoot) ++
    ((List.range 6).map fun k => arbitrary (k * 4 + 2) (31 * k)) ++
    [[1e300, -1e300, 1e300], [5e-324, 5e-324, 5e-324, 5e-324], [1.0, inf, 1.0], [nan, 2.0],
      [1.0, 2.0, nan]]

/-- The points of the cases: zeros of both signs, ones, points near the root 1 of `(x - 1)^n`,
larger points, a subnormal, a point near the overflow of the powers, and the nonfinite values. -/
def points : List Float :=
  [0.0, -0.0, 1.0, -1.0, 0.5, 1.0000001, 0.99999, 1.00000095367431640625, 0.9999990463256836,
    2.0, -3.5, 1e10, 1e-310, 1e300, inf, -inf, nan]

/-- The intervals of the cases: points, narrow and wide intervals around 1, intervals that hold
zero, wide intervals, a rejected interval, and records with a NaN or infinite end or with
`lo > hi`, which only a caller that skips `make` can build. -/
def intervals : List Interval :=
  [⟨0, 1.0, 1.0⟩, ⟨0, 0.999, 1.001⟩, ⟨0, 0.9, 1.1⟩, ⟨0, -1.0, 1.0⟩, ⟨0, 2.0, 3.0⟩,
    ⟨0, -0.5, 0.25⟩, ⟨0, -1e300, 1e300⟩, ⟨0, 5e-324, 1e-300⟩, ⟨1, 0.0, 0.0⟩, ⟨0, nan, 1.0⟩,
    ⟨0, 1.0, inf⟩, ⟨0, 2.0, 1.0⟩]

/-- The Chebyshev series of the cases: the empty array, one coefficient, coefficients that decay
geometrically and that do not decay, arbitrary coefficients of degrees up to 30, and a NaN
coefficient. -/
def series : List (List Float) :=
  [[], [2.5], [1.0, 0.5], (List.range 12).map fun k => (0.5 : Float) ^ k.toUInt64.toFloat,
    (List.range 12).map fun _ => 1.0, (List.range 20).map fun k => if k % 2 == 0 then 1.0 else -1.0,
    arbitrary 31 5, arbitrary 9 77, [1.0, nan, 1.0]]

/-- The points of the Chebyshev cases: the ends of `[-1, 1]`, interior points, zeros, a subnormal,
and points outside `[-1, 1]` and nonfinite, where no theorem applies and the cases compare the
module with native Lean. -/
def chebPoints : List Float :=
  [-1.0, 1.0, 0.0, -0.0, 0.5, -0.7, 0.9999999, 1e-310, 2.0, inf, nan]

def iv (X : Interval) : List String := [u X.status, fl X.lo, fl X.hi]

def ivOut (X : Interval) : String := s!"{X.status} {X.lo.toBits} {X.hi.toBits}"

/-- The case lines of the module `polynomial`. -/
def lines : IO Unit := do
  for a in polys do
    for x in points do
      line "polynomial" "horner" "f64" [arrF a, fl x] s!"{(horner a.toArray x).toBits}|1|1"
      let d := hornerDeriv a.toArray x
      line "polynomial" "hornerDeriv" "list:f64,f64" [arrF a, fl x]
        s!"{d.1.toBits} {d.2.toBits}|1|1"
      line "polynomial" "compHorner" "f64" [arrF a, fl x] s!"{(compHorner a.toArray x).toBits}|1|1"
    for X in intervals do
      line "polynomial" "hornerI" "list:i64,f64,f64" ([arrF a] ++ iv X)
        s!"{ivOut (hornerI a.toArray X)}|1|1"
      let d := hornerDerivI a.toArray X
      line "polynomial" "hornerDerivI" "list:i64,f64,f64,i64,f64,f64" ([arrF a] ++ iv X)
        s!"{ivOut d.1} {ivOut d.2}|1|1"
      line "polynomial" "centered" "list:i64,f64,f64" ([arrF a] ++ iv X)
        s!"{ivOut (centered a.toArray X)}|1|1"
  for c in series do
    for x in chebPoints do
      line "polynomial" "clenshaw" "f64" [arrF c, fl x] s!"{(clenshaw c.toArray x).toBits}|1|1"

end Library.Numerics.Polynomial.Cases
