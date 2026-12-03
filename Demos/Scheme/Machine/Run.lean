module

public import Demos.Scheme.Machine.Read
public import Demos.Scheme.Machine.Print
public import Demos.Scheme.Machine.Convert
public import Demos.Scheme.Machine.Collect
public import Demos.Scheme.Machine.Ports

@[expose] public section

/-! The driver of the executable interpreter: the initial machine, the dispatch of one step on the
phase, and the bytes of the outcome, a status byte followed by text, as [the profile](../profile.md)
states them.  `runWith names mode cap outCap fuel src` runs at most `fuel` steps on the program
whose bytes are `src`, with an arena of `cap` slots and an output buffer of `outCap` bytes, both at
most `2^24` and the buffer at least 1 byte, and `mode` 0 to read and write the data, 1 to expand
and write the code, and 2 to evaluate and write the value.  It is the batch session of the export
`run`, whose console input is empty and whose output precedes the outcome's text in the result;
`Demos/Scheme/Machine/Engine.lean` runs the same steps in the sessions of a host. -/

namespace Demos.Scheme.Machine

/-- The largest arena and output buffer. -/
def MAXCAP : UInt64 := 16777216

/-- The size of the output buffer for the argument `outCap`: at least 1 byte, for the status
byte, and at most `MAXCAP`. -/
@[inline] def outSize (outCap : UInt64) : UInt64 := if outCap == 0 then 1 else min outCap MAXCAP

/-- The line 1 and the column 1 at the start of an input. -/
def LC_START : UInt64 := 4294967297

/-- The initial machine of a session of kind `host`: for `run`, with the status byte 0 in the
output buffer and an empty console input; for a batch session, reading the program; for an
interactive session, reading its first form from the console input that the input buffer holds.
The free list is empty, and the array of the output buffer holds the mark stack's `cap` words after
the buffer's `outCap` words. -/
def initMachine (host cap outCap runMode : UInt64) : Machine :=
  let cap := min cap MAXCAP
  let outCap := outSize outCap
  let flags := if host == H_RUN then F_CIN_EOF else if host == H_REPL then F_CIN_ACTIVE else 0
  let m : Machine := ⟨LeanExe.build cap fun _ => ⟨0, 0, 0, 0, 0⟩,
    LeanExe.build (outCap + cap) fun _ => 0, 1, cap, 0, outCap,
    if host == H_REPL then RTOP else READ, 0, 0, 0, 0, NONE, 0, NILV, 0, NONE, NONE, NONE, NONE,
    runMode, host, 0, 0, 0, 0, 0, 0, 0, LC_START, 0, 0, 0, flags, NONE, 0⟩
  if host == H_RUN then { (emit m 0) with outMark := 1 } else m

/-- The start of an interactive session's next form, read from the console input above a frame
`R_BASE`. -/
def replTop (m : Machine) : Machine :=
  let m := pushFrame { m with forms := NONE } R_BASE 1 0 0
  { m with flags := m.flags ||| F_CONSOLE, mode := READ }

/-- The next top-level datum: in mode 0, the datum to write. -/
def topStep (m : Machine) : Machine :=
  if m.forms == NILV || !isPair m.heap m.forms then { m with mode := DONE }
  else
    let d := fa m.heap m.forms
    let rest := fb m.heap m.forms
    { m with
      x := d
      forms := rest
      aux := LINE
      mode := PRINT }

/-- The next top-level datum in mode 1: its forms to expand and write. -/
def topExpandNext (m : Machine) : Machine :=
  if m.forms == NILV || !isPair m.heap m.forms then { m with mode := DONE }
  else
    let d := fa m.heap m.forms
    let rest := fb m.heap m.forms
    topExpand { m with forms := rest } d

/-- The chain of a datum's forms in `val`: in mode 1, the forms to write. -/
def topCode (m : Machine) : Machine :=
  let m := pushFrame m V_TOP m.val 0 0
  { m with mode := M1NEXT }

/-- The start of the preparation in mode 2: the walk of the program's pairs from `forms`, whose
first pair `args` keeps. -/
def prepStart (m : Machine) : Machine := { m with args := m.forms, mode := PREP }

/-- One step of `PREP`: the expansion of the datum of the pair `forms` at the datum's source
location, or after the last pair the start of the evaluation. -/
def prepNext (m : Machine) : Machine :=
  let p := m.forms
  if isPair m.heap p then
    let d := fa m.heap p
    let l := countOf (slotAt m.heap p).kind
    topExpand { m with loc := l } d
  else startEval m

/-- The end of a datum's preparation: the word `v`, the chain of the datum's forms or the node of
its syntax error, replaces the datum in the pair `forms`, and the walk moves to the next pair. -/
def prepAdd (m : Machine) (v : UInt64) : Machine :=
  let p := m.forms
  let next := fb m.heap p
  let m := setA m p v
  { m with forms := next, mode := PREP }

/-- One step of `PREPERR`: the node `C_SYNERR` of the syntax error with the status `val` and the
irritant `detail`, with the location `loc` in its count, in the datum's place, and without the
expander's frames.  The node keeps the irritant of a duplicate, a symbol, in its traced field
`a`. -/
def prepError (m : Machine) : Machine :=
  let st := m.val
  let d := m.detail
  let sym := if st == S_SYNTAX + M_DUPLICATE then d else NONE
  let m := allocSlot { m with k := NONE } (mkKind K_CODE C_SYNERR m.loc) sym NONE st d
  prepAdd m m.val

/-- One step of the machine. -/
def step (names : Array UInt64) (src : LeanExe.Bytes) (m : Machine) : Machine :=
  let mode := m.mode
  if mode == EVAL then evalStep m
  else if mode == RETURN then returnStep m
  else if mode == APPLY then applyStep names m
  else if mode == READ then readStep names src m
  else if mode == EXPAND then expandStep m
  else if mode == EXPANDED then expandReturn m
  else if mode == EXP_OR then expandOrAnd m F_OR
  else if mode == EXP_AND then expandOrAnd m F_AND
  else if mode == EXP_COND then expandCondStep m
  else if mode == EXP_QQ then expandQQ m
  else if mode == CASECL then caseClause m
  else if mode == TOPWALK then topWalk m
  else if mode == TOP then
    if m.runMode == 0 then topStep m else if m.runMode == 1 then topExpandNext m else prepStart m
  else if mode == TOPCODE then if m.runMode == 1 then topCode m else prepAdd m m.val
  else if mode == CONV then convStep m
  else if mode == CONVK then convReturn m
  else if mode == M1NEXT then m1Next m
  else if mode == PRINT then printStep names m
  else if mode == PRINTK then printFrame m
  else if mode == LINE then { (emit m 10) with mode := if m.runMode == 1 then M1NEXT else TOP }
  else if mode == RCHAR then Ports.readCharStep src m
  else if mode == WRITEOUT then Ports.writeOut m
  else if mode == RTOP then replTop m
  else if mode == WAIT || mode == FORMDONE then m
  else if mode == PREP then prepNext m
  else if mode == PREPERR then prepError m
  else { m with mode := DONE }

/-- One step of a run: a collection when the phase is `EVAL`, `RETURN`, or `APPLY` and fewer than
half the arena's slots are free, then `step`.  `runWith` and `runForWith` iterate it. -/
def runStep (names : Array UInt64) (src : LeanExe.Bytes) (m : Machine) : Machine :=
  let mode := m.mode
  if (mode == EVAL || mode == RETURN || mode == APPLY) && collectDue m then
    step names src (collect m)
  else step names src m

/-- The output buffer with the bytes of an outcome other than a value: its status byte, and for a
read error, a syntax error, an error, a restriction, or a host's failure, its text and irritant.
For `run`, the status byte replaces the first byte of the buffer, and the text follows the
output, from `outMark`, except that the outcome *output limit* drops the output.  A read error of the console input names its offset in that input.  An
outcome whose bytes do not fit the buffer gives the outcome *output limit*, the status byte 7
alone. -/
def renderOutcome (names : Array UInt64) (m : Machine) : Machine :=
  let cls := if m.status == 0 then 6 else m.status / 256
  let entry := m.status % 256
  let detail := m.detail
  let spelling := fa m.heap detail
  let base := if m.flags &&& F_CONSOLE != 0 then m.inBase else 0
  let m := if m.outMark == 0 || cls == 7 then emit { m with outLen := 0, status := 0 } cls
    else { m with out := m.out.set! (0 : UInt64).toNat cls, outLen := m.outMark, status := 0 }
  let m :=
    if cls == 0 || (cls > 4 && cls != 8) then m
    else
      let code := names[(entry * 6).toNat]!
      let m := emitEntry names m entry
      if code == T_KEYWORD then emitEntry names m (detail - 1)
      else if code == T_SYMBOL then emitString m spelling false
      else if code == T_OFFSET then emitInt (emitEntry names m M_T_AT) (detail + base).toInt64
      else m
  if m.status == 0 then m else emit { m with outLen := 0, status := 0 } 7

/-- The bytes of the run's outcome, at most `size`, the size of the output buffer. -/
def finish (names : Array UInt64) (size : UInt64) (m : Machine) : LeanExe.Bytes :=
  let m := if m.status == 0 && m.mode == DONE then m else renderOutcome names m
  LeanExe.Bytes.build (min m.outLen size) fun i => m.out[i.toNat]!

/-- The run of at most `fuel` steps on the program `src`. -/
def runWith (names : Array UInt64) (mode cap outCap fuel : UInt64) (src : LeanExe.Bytes) :
    LeanExe.Bytes :=
  let m := LeanExe.repeatWhile fuel (initMachine H_RUN cap outCap mode)
    (fun m => m.status == 0 && m.mode != DONE) fun m => runStep names src m
  finish names (outSize outCap) m

end Demos.Scheme.Machine
