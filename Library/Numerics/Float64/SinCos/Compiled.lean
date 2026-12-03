module

public import Library.Numerics.Float64.SinCos.Program
public import Verified.Reflect.Command
public meta import Library.Numerics.Float64.Trig.Program

@[expose] public section

namespace Library.Numerics.Float64.SinCos

open Library.Numerics.Float64

verified_compile (exports := [sincos]) compiled := [Trig.kernelSin, Trig.kernelCos, Trig.remSmall,
  Trig.remMedium, Trig.mul64, Trig.clz64, Trig.window, Trig.mulTop, Trig.shiftTop, Trig.remLarge,
  Trig.remPio2, sincosWith, sincos]

end Library.Numerics.Float64.SinCos
