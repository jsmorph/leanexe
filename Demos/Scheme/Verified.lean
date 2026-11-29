module

public import Demos.Scheme.Flat
public meta import Demos.Scheme.Machine.Names
public import Verified.Reflect.Command

@[expose] public section

/-! The executable interpreter of `Demos/Scheme/Machine/`, compiled by the verified compiler.  The
list puts each definition after the definitions it calls, with a comment line for each family of
procedures where its listed functions go, and the wrapper `run` passes the table of names to
`runWith`, so the export `run mode cap outCap fuel src` takes the arguments of the profile's ABI.
The limit of heartbeats, which the reflector allows each definition afresh, stops the command at a
definition whose reflection takes about five minutes, and the trace lists the heartbeats of each
definition. -/

namespace Demos.Scheme.Machine

/-- The export: the run of at most `fuel` steps on the program `src` in mode `mode`, with an arena
of `cap` slots and an output buffer of `outCap` bytes. -/
def run (mode cap outCap fuel : UInt64) (src : LeanExe.Bytes) : LeanExe.Bytes :=
  runWith names mode cap outCap fuel src

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
set_option trace.Verified.reflect true in
open Numeric in
verified_compile compiled := [fail, allocSlot, pushFrame, setA, setB, setC, setD, tokenEnd,
  firstBadByte, skipAtmosphere, allSubsequent, allNumeral, stringByte, stringWord, sourceWord,
  spellingString, spellingMatches, tableEntry, intern, listToVector, vectorRef, readNumeral,
  allNumbers, chainHolds, gcdWord, sum, product, divide, compute, Numeric.apply, appendElem,
  deliver, readString, readHash, readChar, readAtom, readClose, readStep, emit, emitEntry, emitInt,
  emitString, emitAtom, printStep, printFrame, chain2, callPrim2, callPrim1, beginCore, twoTempLet,
  orCore, andCore, pushFrameN, popFrame, expanded, setCount, lookupScope, varCode, listLength,
  scopeWithBindings, firstDuplicate, startList, startBody, listNext, startBindings, bindNext,
  bindingPrefix, parseFormals, formalAt, expandLambda, lambdaDone, expandIf, expandSet, expandLet,
  expandLetrec, memList, isProperList, inLaterClauses, caseDuplicate, expandCase, expandForm,
  expandStep, expandOrAnd, expandCondStep, caseClause, caseBody, expandQQ, retAppOp, retLet,
  retLetrec, retCondIf, retCase, retQQPair, retTopDef, expandReturn, allDefinitions, topExpand,
  topWalk, prefixList, convStep, convReturn, m1Next, returnVal, enterBody, evalStep, reverseOnto,
  applyClosure, carsAndCdrs, mapNext,
  -- the listed functions of Demos/Scheme/Machine/Strings.lean
  Strings.newString, Strings.setChunkByte, Strings.copyBytes, Strings.compareStrings,
  Strings.reverseList, Strings.equalChildren, Strings.memberNext, Strings.applySymbols,
  Strings.applyChars, Strings.applyStringReads, Strings.applyStringBuilds, Strings.applyVectors,
  Strings.stringsApply,
  -- the listed functions of Demos/Scheme/Machine/Float.lean
  -- the listed functions of Demos/Scheme/Machine/Ports.lean
  primArity, properLength, memFind, assFind, allPairs, cxrWalk,
  appendLists, applySimple, applyPrim, applyStep, returnStep, topRun, startEval, initMachine,
  topStep, topExpandNext, topCode, step, renderOutcome, finish, runWith, run]

end Demos.Scheme.Machine
