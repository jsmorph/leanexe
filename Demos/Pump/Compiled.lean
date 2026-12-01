module

public import Demos.Pump.Program
public import Library.Numerics.Interval.Encoding
public import Verified.Reflect.Command
public meta import Demos.Pump.Program
public meta import Library.Numerics.Float64.Log.Program
public meta import Library.Numerics.Float64.Exp.Program

@[expose] public section

namespace Demos.Pump

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 2000000 in
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Float64 in
verified_compile compiled := [
  Log.logNear1, Log.logCore, Log.logWith, Exp.specialCase, Exp.expCore, Exp.expWith,
  absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, outDiv,
  fmin, fmax, point, join, add, neg, extreme, mulEnd, mul, divEnd, divCore, div,
  outward2, increasing, ofInt, ratio, logI, Conjunction.expI, scoreWith, posteriorWith, posterior]

#print axioms compiled.posterior.implements

end Demos.Pump
