module

public import Demos.Scheme.Machine.Engine
public import Demos.Scheme.Machine.Names

@[expose] public section

/-! The native runner of the engine's sessions, `scheme-run`, which serves the requests of
`Demos/Scheme/Machine/Engine.lean` with the process's standard streams and real files.

`scheme-run [--cap N] [--out N] [--fuel N] FILE` runs the program of `FILE` as a batch session: the
program's console output goes to the standard output, its console input comes from the standard
input, and it opens files by their names relative to the working directory.  Nothing follows the
output when the program ends with a value; a fault prints its class, its text, and its line and
column on the standard error, and the exit status is the outcome's status byte.
`scheme-run --repl [options]` runs an interactive session on the standard input: before it reads
the first form and after each form it writes the prompt `> `, and after each form it writes the
value's written form, or the fault, and a line feed.  `--cap` sets the arena's slots, `--out` the
output buffer's bytes, and `--fuel` the steps of each call of `runFor`. -/

namespace Demos.Scheme.Runner

open Demos.Scheme.Machine

structure Options where
  repl : Bool := false
  cap : UInt64 := 4194304
  outCap : UInt64 := 1048576
  fuel : UInt64 := 1000000
  file : Option String := none

/-- The options of the command line, or a message. -/
def parse : List String → Options → Except String Options
  | [], o => .ok o
  | "--repl" :: rest, o => parse rest { o with repl := true }
  | "--cap" :: n :: rest, o => (n.toNat?.map (·.toUInt64)).elim (.error s!"bad --cap {n}") fun v =>
      parse rest { o with cap := v }
  | "--out" :: n :: rest, o => (n.toNat?.map (·.toUInt64)).elim (.error s!"bad --out {n}") fun v =>
      parse rest { o with outCap := v }
  | "--fuel" :: n :: rest, o => (n.toNat?.map (·.toUInt64)).elim (.error s!"bad --fuel {n}") fun v =>
      parse rest { o with fuel := v }
  | f :: rest, o => if o.file.isNone && !f.startsWith "--" then parse rest { o with file := some f }
      else .error s!"unexpected argument {f}"

/-- Bytes `a` to `a + n - 1` of the session's output buffer. -/
def outBytes (m : Machine) (a n : UInt64) : ByteArray :=
  ⟨(List.range n.toNat |>.map fun i => (m.out[a.toNat + i]!).toUInt8).toArray⟩

/-- The names of the outcomes' classes, by status byte. -/
def className (status : UInt8) : String :=
  match status with
  | 1 => "read error" | 2 => "syntax error" | 3 => "error" | 4 => "restriction"
  | 5 => "out of space" | 6 => "fuel exhausted" | 7 => "output limit" | 8 => "host failure"
  | _ => "outcome"

/-- The text of a fault's outcome with its location. -/
def faultText (m : Machine) (outcome : ByteArray) : String :=
  let status := outcome.get! 0
  let text := String.fromUTF8! (outcome.extract 1 outcome.size)
  let loc := if locLine m.loc == 0 then "" else s!" at line {locLine m.loc}, column {locCol m.loc}"
  s!"{className status}{if text.isEmpty then "" else ": " ++ text}{loc}"

/-- The state of the runner: the session, the open files by port identity, and whether the
interactive session's prompt is due. -/
structure State where
  s : Session
  files : List (UInt64 × IO.FS.Handle)
  prompt : Bool

/-- The session after the reply `tag`, `count`, and `data` to its pending request. -/
def reply (st : State) (tag count : UInt64) (data : ByteArray) : State :=
  { st with s := resume st.s.sid st.s.reqId tag count ⟨data⟩ st.s }

/-- The runner after it serves the pending request. -/
def serve (st : State) : IO State := do
  let m := st.s.m
  let id := m.reqPort
  if m.req == R_WRITE then
    let bytes := outBytes m m.reqStart m.reqLen
    if id == PORT_COUT then
      let out ← IO.getStdout
      out.write bytes
      out.flush
      return reply st RP_OK m.reqLen .empty
    match st.files.lookup id with
    | some h =>
      try
        h.write bytes
        h.flush
        return reply st RP_OK m.reqLen .empty
      catch _ => return reply st RP_FAIL 0 .empty
    | none => return reply st RP_FAIL 0 .empty
  else if m.req == R_READ then
    if id == PORT_CIN then
      if st.prompt then
        let out ← IO.getStdout
        out.putStr "> "
        out.flush
      let st := { st with prompt := false }
      let bytes ← (← IO.getStdin).read m.reqLen.toUSize
      if bytes.size == 0 then return reply st RP_EOF 0 .empty
      return reply st RP_OK bytes.size.toUInt64 bytes
    match st.files.lookup id with
    | some h =>
      try
        let bytes ← h.read m.reqLen.toUSize
        if bytes.size == 0 then return reply st RP_EOF 0 .empty
        return reply st RP_OK bytes.size.toUInt64 bytes
      catch _ => return reply st RP_FAIL 0 .empty
    | none => return reply st RP_FAIL 0 .empty
  else if m.req == R_OPEN_IN || m.req == R_OPEN_OUT then
    let path := String.fromUTF8! (outBytes m m.reqStart m.reqLen)
    try
      let h ← IO.FS.Handle.mk path (if m.req == R_OPEN_IN then .read else .write)
      return { reply st RP_OK 0 .empty with files := (id, h) :: st.files }
    catch _ => return reply st RP_FAIL 0 .empty
  else
    match st.files.lookup id with
    | some h =>
      try
        h.flush
        return { reply st RP_OK 0 .empty with files := st.files.filter (·.1 != id) }
      catch _ => return reply st RP_FAIL 0 .empty
    | none => return reply st RP_OK 0 .empty

/-- The runner's loop until the session ends; the last outcome's status byte. -/
partial def loop (fuel : UInt64) (st : State) : IO UInt8 := do
  let st := { st with s := runForWith names fuel st.s }
  let y := st.s.yield
  if y == Y_REQUEST then loop fuel (← serve st)
  else if y == Y_FORM || y == Y_DONE then
    let m := st.s.m
    let outcome := outBytes m 0 m.outLen
    let status := outcome.get! 0
    let out ← IO.getStdout
    if m.host == H_REPL then
      if y == Y_FORM then
        if status == 0 then out.putStrLn (String.fromUTF8! (outcome.extract 1 outcome.size))
        else out.putStrLn (faultText m outcome)
        out.flush
        loop fuel { st with s := nextForm st.s, prompt := true }
      else
        out.putStrLn ""
        return status
    else
      if status != 0 then (← IO.getStderr).putStrLn s!"scheme: {faultText m outcome}"
      return status
  else loop fuel st

end Demos.Scheme.Runner

open Demos.Scheme.Runner Demos.Scheme.Machine in
def main (args : List String) : IO UInt32 := do
  match parse args {} with
  | .error msg =>
    (← IO.getStderr).putStrLn s!"scheme-run: {msg}"
    (← IO.getStderr).putStrLn "usage: scheme-run [--cap N] [--out N] [--fuel N] FILE | --repl"
    return 2
  | .ok o =>
    if o.repl then
      let s := init H_REPL 1 o.cap o.outCap .empty
      let status ← loop o.fuel ⟨s, [], true⟩
      return status.toUInt32
    match o.file with
    | none =>
      (← IO.getStderr).putStrLn "usage: scheme-run [--cap N] [--out N] [--fuel N] FILE | --repl"
      return 2
    | some f =>
      let src ← IO.FS.readBinFile f
      let s := init H_BATCH 1 o.cap o.outCap ⟨src⟩
      let status ← loop o.fuel ⟨s, [], false⟩
      return status.toUInt32
