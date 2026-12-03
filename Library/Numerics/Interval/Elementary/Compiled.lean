module

public import Library.Numerics.Interval.Elementary.Program
public import Verified.Reflect.Command
public import Library.Numerics.Interval.Encoding
public meta import Library.Numerics.Float64.Exp.Program
public meta import Library.Numerics.Float64.Log2.Program
public meta import Library.Numerics.Float64.Pow.Program
public meta import Library.Numerics.Float64.Erfc.Program
public meta import Library.Numerics.Float64.Trig.Program

@[expose] public section

/-! The interval elementary functions compiled with the binary64 functions that they call.  The
wrappers `expI`, `exp2I`, `exp10I`, `log2I`, `sinhI`, `coshI`, `erfI`, `erfcI`, `pownI`, `powI`,
and `tanI` pass the library's tables, which the module holds in data segments. -/

namespace Library.Numerics.Interval.Elementary

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
open Library.Numerics.Bounds Library.Numerics.Interval Library.Numerics.Float64
  Library.Numerics.Arithmetic.Fma in
verified_compile compiled := [absBits, finite, nextUpBits, nextDownBits, endpoint, outAdd, outSub,
  outMul, outDiv, outSqrt, fmin, fmax, make, point, join, add, sub, extreme, mulEnd, mul,
  Library.Numerics.Interval.sqrt, Library.Numerics.Interval.abs, clamp, outward2, increasing,
  decreasing, Library.Numerics.Interval.sq, outward4,
  Exp.specialCase, Exp.expCore, Exp.expWith,
  Exp2.exp2SpecialCase, Exp2.exp2Core, Exp2.exp2With, Exp2.exp10Core, Exp2.exp10With,
  Tanh.expm1Kernel, Tanh.expm1, Tanh.tanh,
  Log1p.log1pTail, Log1p.log1p,
  Log2.log2Near1, Log2.log2Core, Log2.log2With,
  Log10.kLog1p, Log10.log10,
  Atan.atan, Atan.atan2,
  Asin.asinRatio, Asin.asin, Asin.acos,
  Sinh.frexpExp, Sinh.ldexpExp, Sinh.sinhWith, Sinh.coshWith,
  Erf.erfSmall, Erf.erfMiddle, Erf.erfTail, Erf.erfExp, Erf.erfWith,
  msb64, msb128, mul128, shl128, shr128, lowBits128, sticky128, bit128, lt128, add128, sub128,
  roundPack, fmaBits, fma,
  Erfc.entry, Erfc.roundEven, Erfc.floorF, Erfc.toWord, Erfc.sar, Erfc.pow2, Erfc.ldexp,
  Erfc.fastTwoSum, Erfc.twoSum, Erfc.aMul, Erfc.sMul, Erfc.dMul, Erfc.fastSum, Erfc.erfFastTiny,
  Erfc.erfFastMain, Erfc.erfFast, Erfc.mulZ2, Erfc.tinyCoeff, Erfc.erfAccurateTiny,
  Erfc.erfAccurate, Erfc.q1, Erfc.exp1, Erfc.expAccurate, Erfc.asymptIndex, Erfc.erfcAsymptFast,
  Erfc.erfcFast, Erfc.hardCase, Erfc.asymptAccIndex, Erfc.asymptAccurate,
  Erfc.erfcAsymptAccurate, Erfc.erfcAccurate, Erfc.erfcMain, Erfc.erfcWith,
  Pow.checkint, Pow.zeroinfnan, Pow.issignaling, Pow.powLog, Pow.powSpecialCase, Pow.powExpCore,
  Pow.powExp, Pow.powMain, Pow.powWith,
  Trig.remSmall, Trig.remMedium, Trig.mul64, Trig.clz64, Trig.window, Trig.mulTop, Trig.shiftTop,
  Trig.remLarge, Trig.remPio2, Tan.kernelTan, Tan.tanWith,
  hull, intersection, meet, outward3, increasing4, expIWith, expI, expm1I, exp2IWith, exp2I,
  exp10IWith, exp10I, log1pI, log2IWith, log2I, log10I, atanI, asinI, acosI, sinhIWith, sinhI,
  tanhI, erfIWith, erfI, erfcIWith, erfcI, coshIWith, coshI, pownSmall, sq2048, pownIWith, pownI,
  powIWith, powI, tanIWith, tanI, atan2I, hypotCore, hypotI]

end Library.Numerics.Interval.Elementary
