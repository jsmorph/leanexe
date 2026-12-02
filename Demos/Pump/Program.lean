module

public import Demos.Conjunction.Program
public import Library.Numerics.Interval.Functions

@[expose] public section

namespace Demos.Pump

open Library.Numerics.Interval Library.Numerics.Float64

/-- Counts out of 100 cycles. The index is 4·lowFlow + 2·slowPressure + oddPower. -/
def healthy : Array UInt64 := #[60, 9, 8, 2, 10, 4, 4, 3]
def leaking : Array UInt64 := #[15, 5, 4, 4, 20, 8, 8, 36]

/-- Evaluate in pattern order so that the result depends only on the histogram. -/
def scoreWith (logT logT2 good bad : Array UInt64) (counts : Array Int64) : Interval :=
  let prior := logI logT logT2 (ratio 1 9)
  LeanExe.loop 8 prior fun i acc =>
    let n := counts[i.toNat]!
    let factor := ratio bad[i.toNat]!.toInt64 good[i.toNat]!.toInt64
    add acc (mul (ofInt n) (logI logT logT2 factor))

/-- The two forms of the logistic function avoid exponentiating a large positive score. -/
def posteriorWith (logT logT2 expT good bad : Array UInt64) (counts : Array Int64) : Interval :=
  let z := scoreWith logT logT2 good bad counts
  let one := point 1.0
  if z.hi < 0.0 then
    let e := Conjunction.expI expT z
    div e (add one e)
  else
    div one (add one (Conjunction.expI expT (neg z)))

def posterior (counts : Array Int64) : Interval :=
  posteriorWith Log.logTable Log.logTable2 Exp.expTable healthy leaking counts

end Demos.Pump
