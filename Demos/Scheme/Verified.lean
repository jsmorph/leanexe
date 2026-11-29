module

public import Demos.Scheme.Flat
public meta import Demos.Scheme.Machine.Names
public meta import Library.Numerics.Float64.Exp.Program
public meta import Library.Numerics.Float64.Log.Program
public meta import Library.Numerics.Float64.Pow.Program
public meta import Library.Numerics.Float64.Trig.Program
public meta import Library.Numerics.Float64.Log2.Program
public meta import Library.Numerics.Float64.Bessel.Program
public import Verified.Reflect.Command

@[expose] public section

/-! The executable interpreter of `Demos/Scheme/Machine/`, compiled by the verified compiler.  The
list puts each definition after the definitions it calls, with a comment line for each family of
procedures where its listed functions go, and the wrapper `run` passes the table of names to
`runWith`, so the export `run mode cap outCap fuel src` takes the arguments of the profile's ABI.
The limit of heartbeats, which the reflector allows each definition afresh, stops the command at a
definition whose reflection takes about five minutes, and the trace lists the heartbeats of each
definition.  The library's limb arithmetic, `parse64`, and `print64Ecma` precede the reader and the
printer, which call them, and the library's elementary functions precede the floating-point
family's functions.  `run` also passes the tables of `exp`, `log`, `pow`, the reduction of sine,
cosine, and tangent, `log2`, and the Bessel functions, which the modules of the library define and
the compile evaluates through their `public meta import`s. -/

namespace Demos.Scheme.Machine

/-- The export: the run of at most `fuel` steps on the program `src` in mode `mode`, with an arena
of `cap` slots and an output buffer of `outCap` bytes. -/
def run (mode cap outCap fuel : UInt64) (src : LeanExe.Bytes) : LeanExe.Bytes :=
  runTables names Library.Numerics.Float64.Exp.expTable Library.Numerics.Float64.Log.logTable
    Library.Numerics.Float64.Log.logTable2 Library.Numerics.Float64.Pow.powLogTable
    Library.Numerics.Float64.Trig.invPi Library.Numerics.Float64.Trig.halfPi
    Library.Numerics.Float64.Log2.log2Table Library.Numerics.Float64.Log2.log2Table2
    Library.Numerics.Float64.Bessel.j0Table Library.Numerics.Float64.Bessel.j1Table mode cap outCap
    fuel src

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
set_option trace.Verified.reflect true in
open Numeric Library.Numerics Library.Numerics.Float64 in
verified_compile compiled := [fail, allocSlot, pushFrame, setA, setB, setC, setD, tokenEnd,
  firstBadByte, skipAtmosphere, allSubsequent, allNumeral, stringByte, stringWord, sourceWord,
  spellingString, spellingMatches, tableEntry, intern, listToVector, vectorRef,
  -- the library's limb arithmetic, parse64, and print64Ecma, and the texts of binary64 values
  Arithmetic.Uscale.limb, Arithmetic.Uscale.mulSmall, Arithmetic.Uscale.shl,
  Arithmetic.Uscale.cmpStep, Arithmetic.Uscale.le, Arithmetic.Uscale.sub,
  Arithmetic.Uscale.wordBits, Arithmetic.Uscale.bitLen, Arithmetic.Uscale.divStep,
  Arithmetic.Uscale.divBits, Arithmetic.Uscale.scaledQuot, Arithmetic.Uscale.pow10Word,
  Arithmetic.Uscale.mulPow10, Decimal.ParseFloat.isDigitW, Decimal.ParseFloat.isHexW,
  Decimal.ParseFloat.hexValW, Decimal.ParseFloat.lowerW, Decimal.ParseFloat.span,
  Decimal.ParseFloat.matchLower, Decimal.ParseFloat.expDigits, Decimal.ParseFloat.expPart,
  Decimal.ParseFloat.digitPos, Decimal.ParseFloat.leadingZeros, Decimal.ParseFloat.anyNonzero,
  Decimal.ParseFloat.chunkVal, Decimal.ParseFloat.digitsVal, Decimal.ParseFloat.hexVal,
  Decimal.ParseFloat.roundUnits, Decimal.ParseFloat.decRound, Decimal.ParseFloat.decParse,
  Decimal.ParseFloat.hexParse, Decimal.ParseFloat.pow10Float, Decimal.ParseFloat.fastPath,
  Decimal.ParseFloat.parse64, Decimal.PrintFloat.limbsOf, Decimal.PrintFloat.quotAt,
  Decimal.PrintFloat.range, Decimal.PrintFloat.found, Decimal.PrintFloat.nearest,
  Decimal.PrintFloat.clamp, Decimal.PrintFloat.startExp, Decimal.PrintFloat.shortest,
  Decimal.PrintFloat.numDigits, Decimal.PrintFloat.digitAt, Decimal.PrintFloat.digitsFrom,
  Decimal.PrintFloat.byte1, Decimal.PrintFloat.noBytes, Decimal.PrintFloat.zeros,
  Decimal.PrintFloat.sciLayoutW, Decimal.PrintFloat.ecmaLayoutW, Decimal.PrintFloat.fixed,
  Decimal.PrintFloat.special, Decimal.PrintFloat.print64With, Decimal.PrintFloat.print64Ecma,
  Flonum.isDecimalB, Flonum.decimalBits, Flonum.exactDecimalB, Flonum.infNan,
  Flonum.hasPointOrExp, Flonum.finiteText,
  readNumeral,
  allNumbers, chainHolds, gcdWord, sum, product, divide, compute, Numeric.apply, appendElem,
  deliver, readString, readHash, readChar, readAtom, readClose, readStep, emit, emitEntry, emitInt,
  emitString, emitFlonum, emitAtom, printStep, printFrame, chain2, callPrim2, callPrim1, beginCore, twoTempLet,
  orCore, andCore, pushFrameN, popFrame, expanded, setCount, lookupScope, varCode, listLength,
  scopeWithBindings, firstDuplicate, startList, startBody, listNext, startBindings, bindNext,
  bindingPrefix, parseFormals, formalAt, expandLambda, lambdaDone, expandIf, expandSet, expandLet,
  expandLetrec, memList, isProperList, inLaterClauses, caseDuplicate, expandCase, expandForm,
  expandStep, expandOrAnd, expandCondStep, caseClause, caseBody, expandQQ, retAppOp, retLet,
  retLetrec, retCondIf, retCase, retQQPair, retTopDef, expandReturn, allDefinitions, topExpand,
  topWalk, prefixList, convStep, convReturn, m1Next, returnVal, enterBody, evalStep, reverseOnto,
  applyClosure, carsAndCdrs, mapNext,
  -- the listed functions of Demos/Scheme/Machine/Strings.lean
  -- the listed functions of Demos/Scheme/Machine/Float.lean
  Exp.specialCase, Exp.expCore, Exp.expWith, Log.logNear1, Log.logCore, Log.logWith,
  Trig.kernelSin, Trig.kernelCos, Trig.remSmall, Trig.remMedium, Trig.mul64, Trig.clz64,
  Trig.window, Trig.mulTop, Trig.shiftTop, Trig.remLarge, Trig.remPio2, Trig.sinWith, Trig.cosWith,
  Tan.kernelTan, Tan.tanWith, Asin.asinRatio, Asin.asin, Asin.acos, Atan.atan, Atan.atan2,
  Pow.checkint, Pow.zeroinfnan, Pow.issignaling, Pow.powLog, Pow.powSpecialCase, Pow.powExpCore,
  Pow.powExp, Pow.powMain, Pow.powWith, Exp2.exp2SpecialCase, Exp2.exp2Core, Exp2.exp2With,
  Exp2.exp10Core, Exp2.exp10With, Tanh.expm1Kernel, Tanh.expm1, Tanh.tanh, Log2.log2Near1,
  Log2.log2Core, Log2.log2With, Log10.kLog1p, Log10.log10, Log1p.log1pTail, Log1p.log1p,
  Sinpi.toSingle, Sinpi.piProduct, Sinpi.kernelSinpi, Sinpi.kernelCospi, Sinpi.kernelTanpi,
  Sinpi.piTiny, Sinpi.ffloor, Sinpi.oddPart, Sinpi.sinpi, Sinpi.cospi, Sinpi.tanpi, Sinh.frexpExp,
  Sinh.ldexpExp, Sinh.sinhWith, Sinh.coshWith, Asinh.asinhWith, Asinh.acoshWith, Asinh.atanh,
  Erf.erfSmall, Erf.erfMiddle, Erf.erfTail, Erf.erfExp, Erf.erfWith, Bessel.entry, Bessel.rangeOf,
  Bessel.pAsym, Bessel.qRatio, Bessel.invsqrtpi, Bessel.tpi, Bessel.asym0, Bessel.j0With,
  Bessel.y0With, Bessel.asym1, Bessel.j1With, Bessel.y1With, Bessel.order, Bessel.phaseCos,
  Bessel.phaseSin, Bessel.jnBackward, Bessel.jnWith, Bessel.ynWith, Flonum.eqvWord, Flonum.boxRet,
  Flonum.cmpFixFlo, Flonum.cmpWords, Flonum.chainCmp, Flonum.roundBits, Flonum.exactOf, Flonum.oddBits,
  Flonum.exactOp, Flonum.allNums, Flonum.anyFlo, Flonum.foldArgs, Flonum.inexact, Flonum.numeric,
  Flonum.isqrtWord, Flonum.exptFix, Flonum.applyFlonum, Flonum.callStep,
  -- the listed functions of Demos/Scheme/Machine/Ports.lean
  primArity, properLength, memFind, assFind, allPairs, cxrWalk,
  appendLists, applySimple, applyPrim, applyStep, returnStep, topRun, startEval, initMachine,
  topStep, topExpandNext, topCode, step, renderOutcome, finish, runTables, run]

end Demos.Scheme.Machine
