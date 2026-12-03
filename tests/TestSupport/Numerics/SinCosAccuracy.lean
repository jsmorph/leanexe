module

public import Library.Numerics.Float64.SinCos.Program
public import TestSupport.Numerics.Reference
public meta import Library.Numerics.Float64.SinCos.Program
public meta import TestSupport.Numerics.Reference

@[expose] public section

/-! A native check of `Library.Numerics.Float64.SinCos.sincos`: each pair equals the words of
`Trig.sin x` and `Trig.cos x`, and each lies within one unit of `Reference.sinCos` at 300 bits
rounded to the nearest double, the bound of the Trig family.  The arguments are hashed doubles
of magnitude from `2 ^ -30` to the largest finite, evenly spaced values from 0 to 100, the
doubles next to multiples of `π/2`, and the special values.  It exits with an error at the first
pair that differs from the Trig functions or lies further than one unit from the reference.  Run
with `lake env lean --run`. -/

namespace TestSupport.Numerics.SinCosAccuracy

open TestSupport.Numerics Reference

def args : Array Float :=
  let multiples := (Array.range 5000).flatMap fun k =>
    let b := ((UInt64.ofNat (k + 1)).toFloat * 1.5707963267948966).toBits
    #[b - 1, b, b + 1].map Float.ofBits
  let special : Array Float :=
    #[0.0, -0.0, Float.ofBits 1, 7.450580596923828e-9, 0.7853981633974483, 1e22, 1e300,
      Float.ofBits 0x7FEFFFFFFFFFFFFF, Float.ofBits 0x7FF0000000000000,
      Float.ofBits 0xFFF0000000000000, Float.ofBits 0x7FF8000000000000]
  hashed 50000 31 993 1054 ++ evenly 20000 0.0 100.0 ++ multiples ++ special

end TestSupport.Numerics.SinCosAccuracy

open TestSupport.Numerics TestSupport.Numerics.Reference TestSupport.Numerics.SinCosAccuracy in
def main : IO UInt32 := do
  let mut ours : Tally := {}
  for x in args do
    let (s, c) := Library.Numerics.Float64.SinCos.sincos x
    unless s.toBits == (Library.Numerics.Float64.Trig.sin x).toBits &&
        c.toBits == (Library.Numerics.Float64.Trig.cos x).toBits do
      IO.eprintln s!"fail: sincos at bits {x.toBits} differs from Trig.sin and Trig.cos"
      return 1
    if x.isNaN || x.isInf then continue
    let (rs, rc) := sinCos x 300
    for (y, ref) in [(s, toFloat rs (-300)), (c, toFloat rc (-300))] do
      unless (distance y ref).any (· ≤ 1) do
        IO.eprintln s!"fail: sincos at bits {x.toBits}: {y.toBits}, the reference {ref.toBits}"
        return 1
      ours := ours.add y ref
  IO.println s!"sincos accuracy: {args.size} pairs equal those of Trig.sin and Trig.cos, and \
    their {2 * args.size} values lie within {units ours.worst} of the reference, {ours.unequal} \
    of them unequal{ours.unorderedNote}"
  return 0
