module

public import Library.Numerics.Polynomial.Program
public import Library.Numerics.Interval.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.Polynomial

open Library.Numerics.Bounds Library.Numerics.Interval in
verified_compile (exports := [horner, hornerDeriv, hornerI, hornerDerivI, centered, clenshaw])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, fmin,
    fmax, point, join, add, sub, extreme, mulEnd, mul, horner, hornerDeriv, hornerI, hornerDerivI,
    center, centered, clenshaw]

end Library.Numerics.Polynomial
