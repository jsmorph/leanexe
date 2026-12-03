module

public import Library.Numerics.Float64.Hypot.Program
public import TestSupport.Numerics.RootReference
public meta import Library.Numerics.Float64.Hypot.Program
public meta import TestSupport.Numerics.RootReference

@[expose] public section

/-! A native check of `Library.Numerics.Float64.Hypot.hypot` against `√(x² + y²)` computed with
Lean's integers: the integer square root of `x² + y²` scaled to at least 124 bits, rounded to the
nearest double with a sticky bit.  The proved bound is one representable step, and the check
exits with an error at the first result further than one unit from the reference.  The arguments
are hashed pairs over all exponents, pairs of one binade, pairs whose ratio passes the
algorithm's threshold `2 ^ 27`, pairs whose squares overflow or underflow, pairs next to the
overflow threshold, where `hypotCore` overflows and the correctly rounded result may be the
largest finite double, subnormal pairs, and the special values.  The pair
`(0x7FEFFFFFFFFFFF72, 0x7E87CA6EE3299D81)` and its reverse, on which `hypot` returned `+∞` before
the exact comparison `belowTop`, round to the largest finite double.  The check counts the
results that are `+∞` where the reference is finite, and the pairs within a few binades on which
the naive `√(x · x + y · y)` differs from the reference.  Run with `lake env lean --run`. -/

namespace TestSupport.Numerics.HypotAccuracy

open TestSupport.Numerics Reference RootReference

def inf : Float := Float.ofBits 0x7FF0000000000000

def reference (x y : Float) : Float :=
  if x.isInf || y.isInf then inf
  else if x.isNaN || y.isNaN then Float.ofBits 0x7FF8000000000000
  else
    let (mx, ex) := exactValue x
    let (my, ey) := exactValue y
    if mx == 0 && my == 0 then 0.0
    else
      let e0 := min ex ey
      let a := mx.natAbs * 2 ^ (ex - e0).toNat
      let b := my.natAbs * 2 ^ (ey - e0).toNat
      let n := a * a + b * b
      let k := (63 - (Nat.log2 n / 2 : Nat) : Int).toNat + 1
      let m := n * 4 ^ k
      let r := isqrt m
      sticky false r (r * r == m) (e0 - k)

/-- Pairs whose `√(x² + y²)` lies just below or above the overflow threshold
`M = 2 ^ 1024 - 2 ^ 970`, the midpoint between the largest finite double and `2 ^ 1024`: for each
`x` within 3,000 steps of the largest finite double, the doubles `y` next to `√(M² - x²)`. -/
def nearTop : Array (Float × Float) :=
  let m2 : Int := ((2 ^ 54 - 1) * 2 ^ 970 : Int) ^ 2
  (Array.range 3000).flatMap fun k =>
    let x := Float.ofBits (0x7FEFFFFFFFFFFFFF - UInt64.ofNat k)
    let (mx, ex) := exactValue x
    let d := m2 - mx ^ 2 * 2 ^ (2 * ex.toNat)
    let yb := (toFloat (isqrt d.toNat) 0).toBits
    #[yb - 1, yb, yb + 1].map fun w => (x, Float.ofBits w)

/-- Pairs whose exponents lie within a few binades of each other. -/
def close : Array (Float × Float) :=
  (Array.range 40000).map fun i =>
    let a := hashed 1 (UInt64.ofNat (2 * i + 101)) 1000 40
    let b := hashed 1 (UInt64.ofNat (2 * i + 102)) 1000 40
    (a[0]!, b[0]!)

def pairs : Array (Float × Float) :=
  let hashedPairs := (Array.range 60000).map fun i =>
    let a := hashed 1 (UInt64.ofNat (2 * i + 11)) 0 2047
    let b := hashed 1 (UInt64.ofNat (2 * i + 12)) 0 2047
    (a[0]!, b[0]!)
  let ratios := (Array.range 2000).flatMap fun i =>
    let x := 1.0 + (UInt64.ofNat i).toFloat / 2000.0
    #[(x, x * Float.ofBits 0x3E40000000000000), (x, x * Float.ofBits 0x3E3FFFFFFFFFFFFF),
      (x, x * Float.ofBits 0x3E40000000000001), (x * 1e300, x * 1e300), (x * 1e-300, x * 1e-300),
      (x * Float.ofBits 0x5F20000000000000, x), (x * 1e-160, x * 3e-160)]
  let edges : Array (Float × Float) :=
    #[(3.0, 4.0), (Float.ofBits 0x7FEFFFFFFFFFFFFF, Float.ofBits 0x7FEFFFFFFFFFFFFF),
      (Float.ofBits 1, Float.ofBits 1), (Float.ofBits 0x000FFFFFFFFFFFFF, Float.ofBits 1),
      (Float.ofBits 0x0010000000000000, Float.ofBits 0x0010000000000000), (0.0, -0.0),
      (-0.0, 5.0), (inf, Float.ofBits 0x7FF8000000000000), (Float.ofBits 0x7FF8000000000000, -inf),
      (Float.ofBits 0x7FF8000000000000, 1.0), (1e308, 1e308), (1.5e-154, 1.5e-154),
      (Float.ofBits 0x7FEFFFFFFFFFFF72, Float.ofBits 0x7E87CA6EE3299D81),
      (Float.ofBits 0x7E87CA6EE3299D81, Float.ofBits 0x7FEFFFFFFFFFFF72)]
  hashedPairs ++ close ++ ratios ++ edges ++ nearTop


end TestSupport.Numerics.HypotAccuracy

open TestSupport.Numerics TestSupport.Numerics.Reference TestSupport.Numerics.HypotAccuracy in
def main : IO UInt32 := do
  let mut ours : Tally := {}
  let mut spurious := 0
  for (x, y) in pairs do
    let ref := reference x y
    let r := Library.Numerics.Float64.Hypot.hypot x y
    unless (distance r ref).any (· ≤ 1) do
      IO.eprintln s!"fail: hypot at bits {x.toBits} {y.toBits}: {r.toBits}, the reference {ref.toBits}"
      return 1
    if r.isInf && !ref.isInf then spurious := spurious + 1
    ours := ours.add r ref
  let naive := close.foldl (init := 0) fun n (x, y) =>
    if ((x * x + y * y).sqrt).toBits != (reference x y).toBits then n + 1 else n
  IO.println s!"hypot accuracy: {pairs.size} results lie within {units ours.worst} of the \
    reference, {ours.unequal} of them unequal; {spurious} are +∞ where the reference is finite"
  IO.println s!"the naive √(x · x + y · y) differs from the reference on {naive} of the \
    {close.size} pairs within a few binades"
  return 0
