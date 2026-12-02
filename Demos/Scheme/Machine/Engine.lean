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
machine's `runStep`, the steps of the export `run`, and returns at the first of these boundaries:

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

A request has the operation `req`, `R_WRITE` or `R_READ`, the identity `reqId`, the port
`reqPort`, and a span: a write asks the host to write `out[reqStart, reqStart + reqLen)` to the
console output, and a read asks for at most `reqLen` bytes of the console input.  The host
answers with `resume sid id tag count data s`, where `sid` and `id` name the session and the
request, and `tag` is `RP_OK`, `RP_EOF`, or `RP_FAIL`:

| Request | `RP_OK` | `RP_EOF` | `RP_FAIL` |
|---|---|---|---|
| Write | `count` bytes from the span's start written; fewer than the span leave a request for the rest, with a new identity | rejected | the host failed after writing `count` bytes: the outcome *host failure* |
| Read | the bytes `data`, at most `reqLen`, after the input that the session holds; none leaves a new request | the console input has ended | the outcome *host failure* |

A reply to no pending request, of another session, to another request, or out of its request's
bounds changes nothing but `reply`, which names the reason; an accepted reply sets `reply` to 0.
The session never issues a request while another waits, so each request has one reply.  The input
buffer holds the console input from the reader's offset on: a reply's bytes join those that no
procedure has consumed, and the consumed bytes leave the buffer. -/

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
    let pos := if repl && cls == 1 && m.flags &&& F_CONSOLE != 0 then lineEnd inp (max m.pos m.detail)
      else m.pos
    let m := renderOutcome names { m with req := 0 }
    { m with
      pos := pos
      mode := if repl && cls != 5 then FORMDONE else DONE }

/-- The session after at most `fuel` steps, up to its first boundary. -/
def runForWith (names : Array UInt64) (fuel : UInt64) (s : Session) : Session :=
  let inp := s.inp
  let waiting := s.m.mode == WAIT
  let m := LeanExe.repeatWhile fuel s.m
    (fun m => m.status == 0 && m.mode != DONE && m.mode != WAIT && m.mode != FORMDONE)
    fun m => runStep names inp m
  let m := settle names inp m
  let y := if m.mode == WAIT then Y_REQUEST else if m.mode == FORMDONE then Y_FORM
    else if m.mode == DONE then Y_DONE else Y_BUDGET
  ⟨m, inp, s.sid, if y == Y_REQUEST && !waiting then s.reqId + 1 else s.reqId, y, s.reply⟩

/-- The input buffer after a read's bytes `data`: the console input from the reader's offset,
then `data`. -/
def appendInput (m : Machine) (inp data : LeanExe.Bytes) : LeanExe.Bytes :=
  let keep := if m.flags &&& F_CIN_ACTIVE != 0 then inp.size - m.pos else 0
  let start := m.pos
  LeanExe.Bytes.build (keep + data.size) fun i =>
    if i < keep then inp.get (start + i) else data.get (i - keep)

/-- The machine after a read's bytes join the input buffer: the offsets from the buffer's new
start, and the line and the column of the reader's offset. -/
def inputJoined (inp : LeanExe.Bytes) (m : Machine) : Machine :=
  if m.flags &&& F_CIN_ACTIVE != 0 then
    let lc := advanceLoc inp m.lcol m.lpos m.pos
    { m with
      inBase := m.inBase + m.pos
      pos := 0
      lpos := 0
      lcol := lc
      req := 0
      mode := m.reqMode }
  else
    { m with
      inBase := 0
      pos := 0
      lpos := 0
      lcol := LC_START
      req := 0
      flags := m.flags ||| F_CIN_ACTIVE
      mode := m.reqMode }

/-- The verdict on the reply `tag`, `count`, and `data` to the request `id` of the session `sid`. -/
def verdict (s : Session) (sid id tag count : UInt64) (data : LeanExe.Bytes) : UInt64 :=
  let m := s.m
  if m.mode != WAIT then V_NO_REQUEST
  else if sid != s.sid then V_SESSION
  else if id != s.reqId then V_REQUEST
  else if m.req == R_WRITE then
    if tag == RP_EOF || tag > RP_FAIL || count > m.reqLen then V_BOUNDS else V_ACCEPTED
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
  else if tag == RP_FAIL then { s with m := fail { m with req := 0 } (S_HOST + M_READFAIL) 0, reply := v }
  else if tag == RP_EOF then
    { s with m := { m with flags := m.flags ||| F_CIN_EOF, req := 0, mode := m.reqMode }, reply := v }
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
        flags := m.flags &&& (F_CIN_EOF ||| F_CIN_ACTIVE)
        mode := RTOP }
      yield := Y_BUDGET }

end Demos.Scheme.Machine
