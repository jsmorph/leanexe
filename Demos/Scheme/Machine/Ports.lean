module

public import Demos.Scheme.Machine.Read
public import Demos.Scheme.Machine.Print

@[expose] public section

/-! The family of ports, input, and output (track D), which `primArity` and `applyPrim` reach for
the codes from `P_PORTS` below `P_FAMILIES_END`, and the phases that serve its calls.

An output procedure prints its bytes into the output buffer, from `outLen`, through the printer's
phases `PRINT` and `PRINTK`, which `WRITEOUT` ends.  For the export `run` the bytes stay in the
buffer, before the outcome's text, and `outMark` moves past them; for a session the call waits in
`WAIT` for its host to write `out[reqStart, reqStart + reqLen)`, and the buffer is empty again
when the call returns.  An input procedure reads the console input in the phase `RCHAR` or with
the reader: in a session, the bytes of the input buffer from the reader's offset `pos` while
`F_CIN_ACTIVE` holds, and a request for more when they are exhausted before `F_CIN_EOF`; for
`run`, whose console input is empty, nothing.  No value is a port, so an explicit port argument is
the error *wrong type*, as in the reference's `Ports.applyIO`.  `arity` and `apply` stay inline,
since every family's dispatch function has the name `apply`, which one listed function holds. -/

namespace Demos.Scheme.Machine.Ports

/-- The least and the greatest number of arguments of the procedure `p`. -/
@[inline] def arity (p : UInt64) : UInt64 × UInt64 :=
  if p == O_WRITE || p == O_DISPLAY || p == O_WRITECHAR then (1, 2)
  else if p == O_ISEOF then (1, 1)
  else (0, 1)

/-- The end of a call of an output procedure, whose bytes the output buffer holds from `outMark`
for `run` and from 0 for a session: for `run`, `outMark` after them; for a session, the request to
write them, or nothing when there are none.  The call's value is the unspecified value. -/
def writeOut (m : Machine) : Machine :=
  let flags := m.flags - (m.flags &&& F_DISPLAY)
  if m.status != 0 then m
  else if m.host == H_RUN then { m with outMark := m.outLen, flags := flags, val := UNSPEC, mode := RETURN }
  else if m.outLen == 0 then { m with flags := flags, val := UNSPEC, mode := RETURN }
  else
    { m with
      req := R_WRITE
      reqPort := PORT_COUT
      reqStart := 0
      reqLen := m.outLen
      reqMode := RETURN
      flags := flags
      val := UNSPEC
      mode := WAIT }

/-- One step of `RCHAR`: the next byte of the console input as a character, consumed by
`read-char` and left by `peek-char`, whose code `aux` holds, the end-of-file object at the end of
the input, or a request for more.  A byte above 127 is a read error at its offset in the input. -/
def readCharStep (src : LeanExe.Bytes) (m : Machine) : Machine :=
  if m.flags &&& F_CIN_ACTIVE != 0 && m.pos < src.size then
    let c := src.get m.pos
    if c ≥ 128 then fail m (S_READ + M_BYTE) (m.inBase + m.pos)
    else
      { m with
        val := mkChar c
        pos := if m.aux == O_READCHAR then m.pos + 1 else m.pos
        mode := RETURN }
  else if m.flags &&& F_CIN_EOF != 0 then { m with val := EOFV, mode := RETURN }
  else inputRequest src m RCHAR

/-- A call of an output or input procedure other than `eof-object?`, on `m.nargs` arguments in
`m.args`, last first, that meet its arity. -/
def portCall (m : Machine) (p : UInt64) : Machine :=
  let x := fa m.heap m.args
  let essential := if p == O_WRITE || p == O_DISPLAY || p == O_WRITECHAR then 1 else 0
  if m.nargs > essential then fail m (S_ERROR + M_TYPE) 0
  else if p == O_WRITE || p == O_DISPLAY then
    { m with
      x := x
      aux := WRITEOUT
      flags := if p == O_DISPLAY then m.flags ||| F_DISPLAY else m.flags
      mode := PRINT }
  else if p == O_WRITECHAR then
    if isChar x then writeOut (emit m (charCode x)) else fail m (S_ERROR + M_TYPE) 0
  else if p == O_NEWLINE then writeOut (emit m 10)
  else if p == O_READ then
    let m := pushFrame m R_BASE 0 0 0
    { m with flags := m.flags ||| F_CONSOLE ||| MUTABLE, mode := READ }
  else { m with aux := p, mode := RCHAR }

/-- The application of the procedure `p` to the arguments in `m.args`, a list whose last argument
is first, with `m.nargs` elements, a number that meets the procedure's arity. -/
@[inline] def apply (m : Machine) (p : UInt64) : Machine :=
  if p == O_ISEOF then
    let v := boolV (fa m.heap m.args == EOFV)
    { m with val := v, mode := RETURN }
  else portCall m p

end Demos.Scheme.Machine.Ports
