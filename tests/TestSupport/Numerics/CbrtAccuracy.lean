module

public import Library.Numerics.Float64.Cbrt.Program
public import TestSupport.Numerics.RootReference
public meta import Library.Numerics.Float64.Cbrt.Program
public meta import TestSupport.Numerics.RootReference

@[expose] public section

/-! A native check of `Library.Numerics.Float64.Cbrt.cbrt` against the cube root computed with
Lean's integers: for `x = m · 2 ^ e` with `e = 3 t + j`, the integer cube root of `|m| 2 ^ j`
scaled to at least 189 bits, rounded to the nearest double with a sticky bit.  The proved bound is
one representable step, and the check exits with an error at the first result further than one
unit from the reference.  It also reports, for information, the distance of the C library's
`cbrt`.  The arguments are hashed doubles over all exponents, evenly spaced values from -10 to
10, the perfect cubes `k ^ 3` and their neighbours, subnormals, and the special values.  Run with
`lake env lean --run`. -/

namespace TestSupport.Numerics.CbrtAccuracy

open TestSupport.Numerics Reference RootReference

def reference (x : Float) : Float :=
  if x.isNaN then Float.ofBits 0x7FF8000000000000
  else if x.isInf || x == 0.0 then x
  else
    let (m, e) := exactValue x
    let j := e.emod 3
    let t := (e - j) / 3
    let n := m.natAbs * 2 ^ j.toNat
    let k := (64 - (Nat.log2 n / 3 : Nat) : Int).toNat + 1
    let p := n * 8 ^ k
    let r := icbrt p
    sticky (m < 0) r (r * r * r == p) (t - k)

def args : Array Float :=
  let cubes := (Array.range 3000).flatMap fun k =>
    let f := (UInt64.ofNat (k + 1)).toFloat
    let c := (f * f * f).toBits
    #[c - 1, c, c + 1].map Float.ofBits
  let special : Array Float :=
    #[0.0, -0.0, Float.ofBits 1, Float.ofBits 0x8000000000000001, Float.ofBits 0x000FFFFFFFFFFFFF,
      Float.ofBits 0x0010000000000000, Float.ofBits 0x7FEFFFFFFFFFFFFF, Float.ofBits 0x7FF0000000000000,
      Float.ofBits 0xFFF0000000000000, Float.ofBits 0x7FF8000000000000, 27.0, -8.0, 1e-310]
  hashed 150000 59 0 2047 ++ evenly 50000 (-10.0) 10.0 ++ cubes ++ cubes.map (- ·) ++ special

end TestSupport.Numerics.CbrtAccuracy

open TestSupport.Numerics TestSupport.Numerics.Reference TestSupport.Numerics.CbrtAccuracy in
def main : IO UInt32 := do
  let mut ours : Tally := {}
  let mut library : Tally := {}
  for x in args do
    let ref := reference x
    let r := Library.Numerics.Float64.Cbrt.cbrt x
    unless (distance r ref).any (· ≤ 1) do
      IO.eprintln s!"fail: cbrt at bits {x.toBits}: {r.toBits}, the reference {ref.toBits}"
      return 1
    ours := ours.add r ref
    library := library.add (Float.cbrt x) ref
  IO.println s!"cbrt accuracy: {args.size} results lie within {units ours.worst} of the \
    reference, {ours.unequal} of them unequal"
  IO.println s!"cbrt accuracy: the C library's results lie within {units library.worst} of the \
    reference, {library.unequal} of them unequal{library.unorderedNote}"
  return 0
