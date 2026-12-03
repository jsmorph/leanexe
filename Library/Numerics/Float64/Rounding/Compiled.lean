module

public import Library.Numerics.Float64.Rounding.Program
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.Float64.Rounding

verified_compile (exports := [trunc, floor, ceil, round, rint, frexp, ilogb, logb, copysign,
  ldexp, scalbn]) compiled := [Library.Numerics.Arithmetic.Fma.msb64,
  Library.Numerics.Arithmetic.Fma.msb128, Library.Numerics.Arithmetic.Fma.shl128,
  Library.Numerics.Arithmetic.Fma.shr128, Library.Numerics.Arithmetic.Fma.lowBits128,
  Library.Numerics.Arithmetic.Fma.bit128, Library.Numerics.Arithmetic.Fma.roundPack, roundMag,
  roundWith, trunc, floor, ceil, round, rint, frexp, ilogb, logb, copysign, scaleBits, ldexp,
  scalbn]

end Library.Numerics.Float64.Rounding
