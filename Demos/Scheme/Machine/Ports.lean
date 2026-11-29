module

public import Demos.Scheme.Machine.Read
public import Demos.Scheme.Machine.Print

@[expose] public section

/-! The family of ports, input, and output (track D), which `primArity` and `applyPrim` reach for
the codes from `P_PORTS` below `P_FAMILIES_END`, and the phases that serve its calls.

A port is the console's input port `CINV`, the console's output port `COUTV`, or a file port, an
object of kind 13 with its identity, its state, and the string of its unread bytes while another
port's bytes fill the input buffer.  The console's states are the flags `F_CIN_EOF`,
`F_CIN_CLOSED`, and `F_COUT_CLOSED`, and its unread bytes `cinSaved`.

An output procedure prints its bytes into the output buffer, from `outLen`, through the printer's
phases `PRINT` and `PRINTK`, which `WRITEOUT` ends.  For the export `run` the bytes stay in the
buffer, before the outcome's text, and `outMark` moves past them; for a session the call waits in
`WAIT` for its host to write `out[reqStart, reqStart + reqLen)` to the port `reqPort`, and the
buffer is empty again when the call returns.  An input procedure reads the bytes of the input
buffer from the reader's offset `pos`, which belong to the port `inPort`; a call on another port
first passes through `SWITCH`, in which the session's `runForWith` saves the unread bytes of
`inPort` and puts those of the port in the buffer, and when the bytes are exhausted before the
port's end, the call requests more and runs again after the reply.  A port whose input has ended
and that holds no unread bytes reads as the end of the file without `SWITCH`, so `run`, whose
console input is empty and which can open no file, never switches.

Opening a file allocates a file port with the identity `nextPort` and requests the host to open
the file whose name the output buffer holds; `call-with-input-file` and `call-with-output-file`
then call their procedure with the port above a frame `E_ARG` whose operator is the hidden
procedure `O_CLOSERET`, which closes the port when the procedure returns and returns its value,
and `load` reads the file's data into the program's data above a frame `R_BASE`, closes the file,
and runs the forms in the top-level environment.  A closed port stays closed, and closing it again
has no effect (§6.10.1).  `arity` and `apply` stay inline, since every family's dispatch function
has the name `apply`, which one listed function holds. -/

namespace Demos.Scheme.Machine.Ports

/-- The least and the greatest number of arguments of the procedure `p`. -/
@[inline] def arity (p : UInt64) : UInt64 × UInt64 :=
  if p == O_WRITE || p == O_DISPLAY || p == O_WRITECHAR then (1, 2)
  else if p == O_NEWLINE || p == O_READ || p == O_READCHAR || p == O_PEEKCHAR then (0, 1)
  else if p == O_CURIN || p == O_CUROUT then (0, 0)
  else if p == O_CALLIN || p == O_CALLOUT || p == O_CLOSERET then (2, 2)
  else (1, 1)

/-- Whether a value is a procedure, as `isProcedure` of the evaluator states. -/
@[inline] def procedureV (heap : Array Slot) (v : UInt64) : Bool :=
  isPrim v || isKind heap v K_CLOSURE || isKind heap v K_ESCAPE

/-- The string of the unread bytes that the input port `v` saved, or `NONE`. -/
@[inline] def savedOf (m : Machine) (v : UInt64) : UInt64 :=
  if v == CINV then m.cinSaved else fc m.heap v

/-- The end of a call of an output procedure on the port `reqPort`, whose bytes the output buffer
holds from `outMark` for `run` and from 0 for a session: for `run`, `outMark` after them; for a
session, the request to write them, or nothing when there are none.  The call's value is the
unspecified value. -/
def writeOut (m : Machine) : Machine :=
  let flags := m.flags - (m.flags &&& F_DISPLAY)
  if m.status != 0 then m
  else if m.host == H_RUN then { m with outMark := m.outLen, flags := flags, val := UNSPEC, mode := RETURN }
  else if m.outLen == 0 then { m with flags := flags, val := UNSPEC, mode := RETURN }
  else
    { m with
      req := R_WRITE
      reqStart := 0
      reqLen := m.outLen
      reqMode := RETURN
      flags := flags
      val := UNSPEC
      mode := WAIT }

/-- One step of `RCHAR`: the next byte of the input port `inPort` as a character, consumed by
`read-char` and left by `peek-char`, whose code `aux` holds, the end-of-file object at the end of
the port's input, or a request for more.  A byte above 127 is a read error at its offset in the
port's input. -/
def readCharStep (src : LeanExe.Bytes) (m : Machine) : Machine :=
  if m.pos < src.size then
    let c := src.get m.pos
    if c ≥ 128 then fail m (S_READ + M_BYTE) (m.inBase + m.pos)
    else
      { m with
        val := mkChar c
        pos := if m.aux == O_READCHAR then m.pos + 1 else m.pos
        mode := RETURN }
  else if portEof m m.inPort then { m with val := EOFV, mode := RETURN }
  else inputRequest src m RCHAR

/-- The port `port` closed, then the phase `next` with the value `val`: a request to the host to
close a file port, which a session sends; nothing for a port that is already closed. -/
def closePort (m : Machine) (port next : UInt64) : Machine :=
  let closed := portClosed m port
  let id := portId m.heap port
  let inPort := if m.inPort == port then 0 else m.inPort
  if closed then { m with mode := next }
  else if port == CINV then { m with flags := m.flags ||| F_CIN_CLOSED, inPort := inPort, mode := next }
  else if port == COUTV then { m with flags := m.flags ||| F_COUT_CLOSED, mode := next }
  else
    let state := fb m.heap port
    let m := setB { m with inPort := inPort } port (state ||| P_CLOSED)
    if m.host == H_RUN then { m with mode := next }
    else
      { m with
        req := R_CLOSE
        reqPort := id
        reqStart := 0
        reqLen := 0
        reqMode := next
        mode := WAIT }

/-- A file port of direction `dir` for the file whose name is the string `path`, and the request
to open it, after whose acceptance the phase `next` runs with the port in `val`; for `run`, which
has no file system, the error that the file cannot be opened (§6.10.1). -/
def openFile (m : Machine) (path dir next : UInt64) : Machine :=
  if m.host == H_RUN then fail m (S_ERROR + M_OPENFAIL) 0
  else
    let id := m.nextPort
    let m := allocSlot m (mkKind K_PORT dir 0) id 0 NONE 0
    let port := m.val
    let m := emitString { m with outLen := 0 } path false
    if m.status != 0 then m
    else
      { m with
        nextPort := id + 1
        val := port
        req := if dir == PORT_OUT then R_OPEN_OUT else R_OPEN_IN
        reqPort := id
        reqStart := 0
        reqLen := m.outLen
        reqMode := next
        mode := WAIT }

/-- A call of an input procedure on the open input port `port`: `read` above a frame `R_BASE`, or
the phase `RCHAR`, after `SWITCH` when another port's bytes fill the input buffer, or the
end-of-file object for a port whose input has ended and that holds no unread bytes. -/
def startInput (m : Machine) (port p : UInt64) : Machine :=
  let saved := savedOf m port
  let empty := saved == NONE || fa m.heap saved == 0
  let next := if p == O_READ then READ else RCHAR
  if port != m.inPort && portEof m port && empty then { m with val := EOFV, mode := RETURN }
  else
    let m := if p == O_READ then
        let m := pushFrame m R_BASE 0 0 0
        { m with flags := m.flags ||| F_PORTREAD ||| MUTABLE }
      else m
    if port == m.inPort then { m with x := port, aux := p, mode := next }
    else { m with x := port, aux := p, reqMode := next, mode := SWITCH }

/-- A call of a procedure of the family other than `eof-object?` and the tests of ports, on
`m.nargs` arguments in `m.args`, last first, that meet its arity.  A port argument must be an open
port of the procedure's direction, and the procedure of `call-with-input-file` or
`call-with-output-file` a procedure. -/
def portCall (m : Machine) (p : UInt64) : Machine :=
  let h := m.heap
  let x := if m.nargs ≥ 1 then fa h m.args else 0
  let y := if m.nargs ≥ 2 then fa h (fb h m.args) else 0
  let isOut := p == O_WRITE || p == O_DISPLAY || p == O_WRITECHAR
  if isOut || p == O_NEWLINE then
    let explicit : Bool := m.nargs > (if isOut then 1 else 0)
    let port := if explicit then x else COUTV
    let obj := if explicit then y else x
    let id := portId h port
    if !isOutPort h port || (p == O_WRITECHAR && !isChar obj) then fail m (S_ERROR + M_TYPE) 0
    else if portClosed m port then fail m (S_ERROR + M_CLOSED) 0
    else if p == O_WRITE || p == O_DISPLAY then
      { m with
        x := obj
        aux := WRITEOUT
        reqPort := id
        flags := if p == O_DISPLAY then m.flags ||| F_DISPLAY else m.flags
        mode := PRINT }
    else if p == O_WRITECHAR then
      let m := emit { m with reqPort := id } (charCode obj)
      writeOut m
    else
      let m := emit { m with reqPort := id } 10
      writeOut m
  else if p == O_READ || p == O_READCHAR || p == O_PEEKCHAR then
    let port := if m.nargs > 0 then x else CINV
    if !isInPort h port then fail m (S_ERROR + M_TYPE) 0
    else if portClosed m port then fail m (S_ERROR + M_CLOSED) 0
    else startInput m port p
  else if p == O_OPENIN || p == O_OPENOUT || p == O_LOAD then
    if !isKind h x K_STRING then fail m (S_ERROR + M_TYPE) 0
    else
      openFile m x (if p == O_OPENOUT then PORT_OUT else PORT_IN)
        (if p == O_LOAD then LOADSTART else RETURN)
  else if p == O_CALLIN || p == O_CALLOUT then
    if !isKind h y K_STRING || !procedureV h x then fail m (S_ERROR + M_TYPE) 0
    else openFile m y (if p == O_CALLOUT then PORT_OUT else PORT_IN) CWFCALL
  else if p == O_CLOSEIN || p == O_CLOSEOUT then
    if (p == O_CLOSEIN && !isInPort h x) || (p == O_CLOSEOUT && !isOutPort h x) then
      fail m (S_ERROR + M_TYPE) 0
    else closePort { m with val := UNSPEC } x RETURN
  else closePort { m with val := x } y RETURN

/-- The application of the procedure `p` to the arguments in `m.args`, a list whose last argument
is first, with `m.nargs` elements, a number that meets the procedure's arity. -/
@[inline] def apply (m : Machine) (p : UInt64) : Machine :=
  if p == O_ISEOF then { m with val := boolV (fa m.heap m.args == EOFV), mode := RETURN }
  else if p == O_CURIN then { m with val := CINV, mode := RETURN }
  else if p == O_CUROUT then { m with val := COUTV, mode := RETURN }
  else if p == O_ISINPORT then { m with val := boolV (isInPort m.heap (fa m.heap m.args)), mode := RETURN }
  else if p == O_ISOUTPORT then
    { m with val := boolV (isOutPort m.heap (fa m.heap m.args)), mode := RETURN }
  else portCall m p

end Demos.Scheme.Machine.Ports
