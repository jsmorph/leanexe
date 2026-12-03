module

public import Library.Numerics.Polynomial.Program
public import Library.Numerics.Interval.Encoding
public import Verified.Reflect.Command

@[expose] public section

namespace Library.Numerics.Polynomial

open Library.Numerics.Bounds Library.Numerics.Interval in
verified_compile
  (exports := [horner, hornerDeriv, hornerI, hornerDerivI, centered, clenshaw, compHorner])
  compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub, outMul, fmin,
    fmax, point, join, add, sub, extreme, mulEnd, mul, horner, hornerDeriv, hornerI, hornerDerivI,
    center, centered, clenshaw, Library.Numerics.ErrorFree.twoSum, Library.Numerics.ErrorFree.split,
    Library.Numerics.ErrorFree.twoProduct, compHorner]

end Library.Numerics.Polynomial
