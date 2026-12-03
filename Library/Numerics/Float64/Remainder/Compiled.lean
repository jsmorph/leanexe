module

public import Library.Numerics.Float64.Remainder.Program
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.Float64.Remainder

verified_compile (exports := [fmod, remquo, remainder]) compiled :=
  [Library.Numerics.Arithmetic.Fma.msb64, sig, gexp, shiftStep, shiftRem, packExact, divRem,
  invalid, keeps, fmod, remquo, remainder]

end Library.Numerics.Float64.Remainder
