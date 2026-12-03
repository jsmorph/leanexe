module

public import Demos.Scheme.Flat
public import Demos.Scheme.Machine.Engine
public meta import Demos.Scheme.Machine.Names
public import Verified.Reflect.Command

@[expose] public section

/-! The executable interpreter of `Demos/Scheme/Machine/`, compiled by the verified compiler.  The
list puts each definition after the definitions it calls, with a comment line for each family of
procedures where its listed functions go, and the wrapper `run` passes the table of names to
`runWith`, so the export `run mode cap outCap fuel src` takes the arguments of the profile's ABI.
The exports `init`, `runFor`, `resume`, and `nextForm` of `Demos/Scheme/Machine/Engine.lean` drive
the sessions of a host, and `runFor` passes the table to `runForWith`.
The limit of heartbeats, which the reflector allows each definition afresh, stops the command at a
definition whose reflection takes about five minutes, and the trace lists the heartbeats of each
definition. -/

namespace Demos.Scheme.Machine

/-- The export: the run of at most `fuel` steps on the program `src` in mode `mode`, with an arena
of `cap` slots and an output buffer of `outCap` bytes. -/
def run (mode cap outCap fuel : UInt64) (src : LeanExe.Bytes) : LeanExe.Bytes :=
  runWith names mode cap outCap fuel src

/-- The export: the session `s` after at most `fuel` steps, up to its first boundary. -/
def runFor (fuel : UInt64) (s : Session) : Session := runForWith names fuel s

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
set_option trace.Verified.reflect true in
open Numeric in
verified_compile compiled := [fail, allocSlot, pushFrame, pushFrameN, setA, setB, setC, setD,
  setGlobal, tokenEnd, firstBadByte, skipAtmosphere, allSubsequent, allNumeral, stringByte,
  stringWord, sourceWord, spellingString, spellingMatches, tableEntry, intern, listToVector,
  vectorRef, readNumeral, allNumbers, chainHolds, gcdWord, sum, product, divide, compute,
  Numeric.apply, advanceLoc, stringEnds, tokenReady, inputRequest, baseDeliver, baseEnd, appendElem,
  deliver, readString, readHash, readChar, readAtom, readClose, readStep, emit, emitEntry, emitInt,
  emitString, emitAtom, printStep, printFrame, chain2, callPrim2, callPrim1, beginCore, twoTempLet,
  orCore, andCore, popFrame, expanded, syntaxError, setCount, lookupScope, varCode, listLength,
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
  Ports.writeOut, Ports.readCharStep, Ports.portCall,
  primArity, properLength, memFind, assFind, allPairs, cxrWalk, appendLists, applySimple, applyPrim,
  applyStep, returnStep, startEval, tracedFields, markPush, markRoots, markLoop,
  unlinkSymbols, sweep, collect, initMachine, replTop, topStep, topExpandNext, topCode, prepStart,
  prepNext, prepAdd, prepError, step,
  runStep, renderOutcome, finish, runWith, run, init, lineEnd, settle, runForWith, runFor,
  appendInput, inputJoined, verdict, resume, nextForm]

end Demos.Scheme.Machine
