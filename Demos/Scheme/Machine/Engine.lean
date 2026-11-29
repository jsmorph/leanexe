module

public import Demos.Scheme.Machine.Run

@[expose] public section

/-! The resumable engine of the design's §5: sessions that a host drives through `init`, `runFor`,
`resume`, and `nextForm`, each of which takes the session by move and returns it, and the request
protocol through which the host serves the session's input and output.

A session is the machine record with its input buffer `inp`, the host's identity `sid` of the
session, the identity `reqId` of the pending request, the reason `yield` why `runFor` returned,
and the verdict `reply` on the last reply.  `runForWith names fuel s`, which the export `runFor` of
`Demos/Scheme/Verified.lean` applies to the table of names, runs at most `fuel` steps of the
machine's `step`, the steps of the export `run`, and returns at the first of these boundaries:

| `yield` | Boundary | The host's next call |
|---|---|---|
| `Y_BUDGET` | `fuel` steps ran without a boundary, or `fuel` is 0 | `runFor` |
| `Y_REQUEST` | A request waits for its reply | `resume`, then `runFor` |
| `Y_FORM` | An interactive session's form ended, with the outcome's bytes in `out[0, outLen)` | `nextForm`, then `runFor` |
| `Y_DONE` | The session ended, with the outcome's bytes in `out[0, outLen)` | none |

The outcome's bytes are those of `run`: a status byte and the text of the value or the fault,
without the output, which the host wrote.  An error ends an interactive session's form, and the
next form runs in the same top-level environment; *out of space* ends the session.  The register
`loc` of the machine holds the source location of the form that a fault names, as `locLine` and
`locCol` read it.

A request has the operation `req`, the identity `reqId`, the identity `reqPort` of its port, 1 for
the console's input, 2 for its output, and from 3 a file port that the session opened, and a
span.  A write asks the host to write `out[reqStart, reqStart + reqLen)` to the port, a read asks
for at most `reqLen` bytes of the port's input, an open asks the host to open the file whose name
is `out[reqStart, reqStart + reqLen)` for the new port `reqPort`, for input (`R_OPEN_IN`) or for
output (`R_OPEN_OUT`, which creates or empties the file), and a close asks it to close the port's
file.  The session never reuses an identity, so a host that reuses a descriptor keeps its ports
apart.  The host answers with `resume sid id tag count data s`, where `sid` and `id` name the
session and the request, and `tag` is `RP_OK`, `RP_EOF`, or `RP_FAIL`:

| Request | `RP_OK` | `RP_EOF` | `RP_FAIL` |
|---|---|---|---|
| `R_WRITE` | `count` bytes from the span's start written; fewer than the span leave a request for the rest, with a new identity | rejected | the host failed after writing `count` bytes: the outcome *host failure* |
| `R_READ` | the bytes `data`, at most `reqLen`, after the input that the session holds; none leaves a new request | the port's input has ended | the outcome *host failure* |
| `R_OPEN_IN`, `R_OPEN_OUT` | the file is open, with `count` 0 | rejected | the file cannot be opened: the error of §6.10.1 |
| `R_CLOSE` | the file is closed, with `count` 0 | rejected | the outcome *host failure* |

A reply to no pending request, of another session, to another request, or out of its request's
bounds changes nothing but `reply`, which names the reason; an accepted reply sets `reply` to 0.
The session never issues a request while another waits, so each request has one reply.  The input
buffer holds the bytes of one input port, `inPort`, from the reader's offset on: a reply's bytes
join those that no procedure has consumed, and the consumed bytes leave the buffer.  A call on
another input port passes through `SWITCH`, which `sessionStep` serves: the unread bytes of
`inPort` move to a string of the arena, `cinSaved` for the console and field `c` of a file port,
and the port's saved bytes fill the buffer. -/

namespace Demos.Scheme.Machine

/-- A session: the machine and its input buffer, the host's identity of the session, the identity
of the pending request, the reason of the last return of `runFor`, and the verdict on the last
reply. -/
structure Session where
  m : Machine
  inp : LeanExe.Bytes
  sid : UInt64
  reqId : UInt64
  yield : UInt64
  reply : UInt64
  deriving Inhabited

def Y_BUDGET : UInt64 := 0
def Y_REQUEST : UInt64 := 1
def Y_FORM : UInt64 := 2
def Y_DONE : UInt64 := 3

/-- The tags of a reply. -/
def RP_OK : UInt64 := 0
def RP_EOF : UInt64 := 1
def RP_FAIL : UInt64 := 2

/-- The verdicts on a reply: accepted, or rejected for no pending request, another session,
another request, or bounds that the request does not admit. -/
def V_ACCEPTED : UInt64 := 0
def V_NO_REQUEST : UInt64 := 1
def V_SESSION : UInt64 := 2
def V_REQUEST : UInt64 := 3
def V_BOUNDS : UInt64 := 4

/-- A new session of kind `host`, `H_BATCH` or `H_REPL`, with the identity `sid`, an arena of
`cap` slots, and an output buffer of `outCap` bytes, as `run` clamps them.  A batch session runs
the program whose bytes are `src`; an interactive session reads its forms from the console input,
which begins with `src`. -/
def init (host sid cap outCap : UInt64) (src : LeanExe.Bytes) : Session :=
  let host := if host == H_REPL then H_REPL else H_BATCH
  ⟨initMachine host cap outCap 2, src, sid, 0, Y_BUDGET, V_ACCEPTED⟩

/-- The offset after the first line feed at or after `p`, or the end of the input. -/
def lineEnd (src : LeanExe.Bytes) (p : UInt64) : UInt64 :=
  let q := LeanExe.repeatWhile src.size p (fun q => q < src.size && src.get q != 10) fun q => q + 1
  if q < src.size then q + 1 else q

/-- The machine after its run stopped: a fault's outcome in the output buffer, the end of the
form for an interactive session, unless the fault is *out of space*, and the end of the session
otherwise.  After a read error of the console input in an interactive session, the reader goes on
after the line of the error in the buffer `inp`. -/
def settle (names : Array UInt64) (inp : LeanExe.Bytes) (m : Machine) : Machine :=
  if m.status == 0 then m
  else
    let cls := m.status / 256
    let repl := m.host == H_REPL
    let pos := if repl && cls == 1 && m.flags &&& F_PORTREAD != 0 && m.inPort == CINV then
        lineEnd inp (max m.pos m.detail)
      else m.pos
    let m := renderOutcome names { m with req := 0 }
    { m with
      pos := pos
      mode := if repl && cls != 5 then FORMDONE else DONE }

/-- The machine with the unread bytes of the input buffer `inp` after the offset `pos` in a new
string of the arena, which also holds their offset in the port's input in field `c` and the line
and the column of the first in field `d`, as the saved bytes of the input port `inPort`. -/
def saveInput (m : Machine) (inp : LeanExe.Bytes) : Machine :=
  let n := inp.size - m.pos
  let start := m.pos
  let base := m.inBase + m.pos
  let lc := advanceLoc inp m.lcol m.lpos m.pos
  let port := m.inPort
  let chunks := (n + 23) / 24
  -- the chunks from the first, each with 24 bytes, linked from the previous one:
  -- (machine, first chunk, last chunk)
  let st := LeanExe.loop chunks (m, NONE, NONE) fun c st =>
    let w := LeanExe.loop 3 ((0 : UInt64), (0 : UInt64), (0 : UInt64)) fun j acc =>
      let b := LeanExe.loop 8 (0 : UInt64) fun i b =>
        let q := 24 * c + 8 * j + i
        if q < n then b ||| (inp.get (start + q) <<< (8 * i)) else b
      if j == 0 then (b, acc.2.1, acc.2.2) else if j == 1 then (acc.1, b, acc.2.2) else (acc.1, acc.2.1, b)
    let m := allocSlot st.1 (mkKind K_CHUNK CH_BYTES 0) NONE w.1 w.2.1 w.2.2
    let r := m.val
    let m := if st.2.2 == NONE then m else setA m st.2.2 r
    (m, (if st.2.1 == NONE then r else st.2.1), r)
  let m := allocSlot st.1 (mkKind K_STRING 0 0) n st.2.1 base lc
  let saved := m.val
  if port == CINV then { m with cinSaved := saved } else setC m port saved

/-- The bytes of the string `s` of `n` bytes, or none for `NONE`. -/
def loadBytes (heap : Array Slot) (s n : UInt64) : LeanExe.Bytes :=
  let chunks := (n + 23) / 24
  (LeanExe.loop chunks (LeanExe.Bytes.build n fun _ => 0, fb heap s) fun c st =>
    let ch := st.2
    let b := LeanExe.loop 24 st.1 fun i b =>
      let w := if i < 8 then fb heap ch else if i < 16 then fc heap ch else fd heap ch
      if 24 * c + i < n then b.set (24 * c + i) ((w >>> (8 * (i % 8))) &&& 255) else b
    (b, fa heap ch)).1

/-- The machine with the unread bytes of the input port `inPort` saved, unless it is 0 or closed. -/
def saveActive (m : Machine) (inp : LeanExe.Bytes) : Machine :=
  if m.inPort == 0 || portClosed m m.inPort then m else saveInput m inp

/-- The saved bytes of the input port `x`. -/
def portBytes (m : Machine) : LeanExe.Bytes :=
  let port := m.x
  let saved := if port == CINV then m.cinSaved else fc m.heap port
  let n := if saved == NONE then 0 else fa m.heap saved
  loadBytes m.heap saved n

/-- The machine whose input buffer holds the saved bytes of the input port `x`: their offset in
the port's input, and the line and the column of the first, then the phase `reqMode`. -/
def switchedState (m : Machine) : Machine :=
  let port := m.x
  let saved := if port == CINV then m.cinSaved else fc m.heap port
  let base := if saved == NONE then 0 else fc m.heap saved
  let lc := if saved == NONE then LC_START else fd m.heap saved
  { m with inPort := port, pos := 0, lpos := 0, lcol := lc, inBase := base, mode := m.reqMode }

/-- One step of `SWITCH`: the unread bytes of `inPort` saved, unless it is 0 or closed, and the
saved bytes of the port `x` in the input buffer, with their offset and their line and column;
then the phase `reqMode`.  The record that `saveActive` returns is bound to a call, since the
reflector exhausts its heartbeats on a record bound to an `if` and used both borrowed and moved
afterwards. -/
def switchInput (m : Machine) (inp : LeanExe.Bytes) : Machine × LeanExe.Bytes :=
  let m := saveActive m inp
  let bytes := portBytes m
  (switchedState m, bytes)

/-- One step of a session: `SWITCH`, which replaces the input buffer, or a step of the machine. -/
def sessionStep (names : Array UInt64) (st : Machine × LeanExe.Bytes) : Machine × LeanExe.Bytes :=
  if st.1.mode == SWITCH then switchInput st.1 st.2
  else
    let m := step names st.2 st.1
    (m, st.2)

/-- The session after at most `fuel` steps, up to its first boundary. -/
def runForWith (names : Array UInt64) (fuel : UInt64) (s : Session) : Session :=
  let waiting := s.m.mode == WAIT
  let st := LeanExe.repeatWhile fuel (s.m, s.inp)
    (fun st => st.1.status == 0 && st.1.mode != DONE && st.1.mode != WAIT && st.1.mode != FORMDONE)
    fun st => sessionStep names st
  let m := settle names st.2 st.1
  let y := if m.mode == WAIT then Y_REQUEST else if m.mode == FORMDONE then Y_FORM
    else if m.mode == DONE then Y_DONE else Y_BUDGET
  ⟨m, st.2, s.sid, if y == Y_REQUEST && !waiting then s.reqId + 1 else s.reqId, y, s.reply⟩

/-- The input buffer after a read's bytes `data`: the bytes of `inPort` from the reader's offset,
then `data`. -/
def appendInput (m : Machine) (inp data : LeanExe.Bytes) : LeanExe.Bytes :=
  let keep := inp.size - m.pos
  let start := m.pos
  LeanExe.Bytes.build (keep + data.size) fun i =>
    if i < keep then inp.get (start + i) else data.get (i - keep)

/-- The machine after a read's bytes join the input buffer: the offsets from the buffer's new
start, and the line and the column of the reader's offset. -/
def inputJoined (inp : LeanExe.Bytes) (m : Machine) : Machine :=
  let lc := advanceLoc inp m.lcol m.lpos m.pos
  { m with
    inBase := m.inBase + m.pos
    pos := 0
    lpos := 0
    lcol := lc
    req := 0
    mode := m.reqMode }

/-- The machine after the input of `inPort` has ended. -/
def inputEnded (m : Machine) : Machine :=
  let port := m.inPort
  let m := { m with req := 0, mode := m.reqMode }
  if port == CINV then { m with flags := m.flags ||| F_CIN_EOF }
  else setB m port (fb m.heap port ||| P_EOF)

/-- The verdict on the reply `tag`, `count`, and `data` to the request `id` of the session `sid`. -/
def verdict (s : Session) (sid id tag count : UInt64) (data : LeanExe.Bytes) : UInt64 :=
  let m := s.m
  if m.mode != WAIT then V_NO_REQUEST
  else if sid != s.sid then V_SESSION
  else if id != s.reqId then V_REQUEST
  else if m.req == R_WRITE then
    if tag == RP_EOF || tag > RP_FAIL || count > m.reqLen then V_BOUNDS else V_ACCEPTED
  else if m.req != R_READ then
    if tag == RP_EOF || tag > RP_FAIL || count != 0 then V_BOUNDS else V_ACCEPTED
  else if tag > RP_FAIL || (tag == RP_OK && (count != data.size || count > m.reqLen)) then V_BOUNDS
  else V_ACCEPTED

/-- The export: the session after the host's reply `tag`, `count`, and `data` to the request `id`
of the session `sid`, as the table of this module's docstring states. -/
def resume (sid id tag count : UInt64) (data : LeanExe.Bytes) (s : Session) : Session :=
  let v := verdict s sid id tag count data
  let m := s.m
  if v != V_ACCEPTED then { s with reply := v }
  else if m.req == R_WRITE then
    if tag == RP_FAIL then
      { s with m := fail { m with outLen := 0, req := 0 } (S_HOST + M_WRITEFAIL) 0, reply := v }
    else if count == m.reqLen then
      { s with m := { m with outLen := 0, req := 0, mode := m.reqMode }, reply := v }
    else
      { s with
        m := { m with reqStart := m.reqStart + count, reqLen := m.reqLen - count }
        reqId := s.reqId + 1
        reply := v }
  else if m.req == R_OPEN_IN || m.req == R_OPEN_OUT then
    if tag == RP_FAIL then
      { s with m := fail { m with outLen := 0, req := 0 } (S_ERROR + M_OPENFAIL) 0, reply := v }
    else { s with m := { m with outLen := 0, req := 0, mode := m.reqMode }, reply := v }
  else if m.req == R_CLOSE then
    if tag == RP_FAIL then { s with m := fail { m with req := 0 } (S_HOST + M_WRITEFAIL) 0, reply := v }
    else { s with m := { m with req := 0, mode := m.reqMode }, reply := v }
  else if tag == RP_FAIL then { s with m := fail { m with req := 0 } (S_HOST + M_READFAIL) 0, reply := v }
  else if tag == RP_EOF then { s with m := inputEnded m, reply := v }
  else if count == 0 then { s with reqId := s.reqId + 1, reply := v }
  else
    let inp := appendInput m s.inp data
    let m := inputJoined s.inp m
    { s with m := m, inp := inp, reply := v }

/-- The export: an interactive session's next form after the end of the last, whose outcome's bytes
the output buffer held until now; any other session unchanged. -/
def nextForm (s : Session) : Session :=
  let m := s.m
  if m.mode != FORMDONE then s
  else
    { s with
      m := { m with
        status := 0
        detail := 0
        k := NONE
        outLen := 0
        req := 0
        flags := m.flags &&& (F_CIN_EOF ||| F_CIN_CLOSED ||| F_COUT_CLOSED)
        mode := RTOP }
      yield := Y_BUDGET }

end Demos.Scheme.Machine
