module

public import Demos.Scheme.Machine.Engine
public import Demos.Scheme.Machine.Names
public import Demos.Scheme.Semantics.Console

@[expose] public section

/-! The case executable's programs of the family of ports, input, and output (track D), which
`TestSupport.Scheme.Cases.cases` runs after those of the floating-point family, and the checks of
the engine's sessions, which `engineChecks` runs with a host of this module that serves the
requests from memory.  The checks print nothing on success, so the case lines stay those of the
export `run`, and each failure prints a line to the standard error.

A batch session's observation is its outcome's status byte, the bytes that the host wrote, and the
outcome's text, which must equal `Console.outcome` for the console input that the host supplies.
The checks run each program with budgets of 1 to 13 steps and more, with writes that the host
takes 1, 2, or 3 bytes at a time, and with reads of 1, 2, 3, 7, or 65,536 bytes, and they check
that stale, foreign, and malformed replies change nothing.  The interactive sessions and the
source locations of faults have outcomes written by hand. -/

namespace TestSupport.Scheme.Cases.Ports

open Demos.Scheme Demos.Scheme.Machine Demos.Scheme.Semantics

/-- The ABBC program of the design's §7: the output is `ABBC`. -/
def abbc : String := "(define k #f)
(define visited #f)
(display \"A\")
(call/cc (lambda (c) (set! k c)))
(display \"B\")
(if visited (display \"C\") (begin (set! visited #t) (k #f)))"

/-- A program that copies its console input to its console output. -/
def echo : String := "(letrec ((loop (lambda ()
  (let ((c (read-char)))
    (if (eof-object? c) 'done (begin (write-char c) (loop)))))))
  (loop))"

/-- Programs beyond the family's corpus that the case executable runs in the three modes and
compares with the reference semantics. -/
def programs : List String :=
  ["(write \"a\\\"b\\\\c\")", "(display \"a\\\"b\")", "(write #\\a) (write #\\space) (write #\\newline)",
    "(display #\\a) (display #\\space) (display #\\newline)",
    "(write-char #\\x) (write-char #\\newline) (write-char #\\Y)", "(newline)",
    "(write '(1 \"s\" #\\c (2 . 3) #(4 \"t\") ()))", "(display '(1 \"s\" #\\c (2 . 3) #(4 \"t\") ()))",
    "(write (if #f #f)) (write car) (display (lambda () 1))", "(write \"\") (display \"\")",
    "(display \"line1\nline2\")", "(write 1 2)", "(display 1 2)", "(write-char 5)", "(write-char #\\a 1)",
    "(write)", "(newline 1)", "(write 1 2 3)", abbc, "(read-char)",
    "(list (eof-object? (read-char)) (eof-object? (peek-char)) (eof-object? (read)) (eof-object? 5))",
    "(begin (display 1) (car '()))", "(display \"x\") (foo)", "(map display '(1 2 3))",
    "(for-each write-char (list #\\a #\\b))", "(apply display '(\"q\"))", "(display (read))",
    "(write (list (read-char) (peek-char) (read)))", "(read 1)", "(read-char 'p)", "(peek-char 1)",
    "(eof-object?)", "(eof-object? 1 2)", "(let ((w write)) (w 'sym) (w \"s\"))",
    "(define (f) 1)", echo]

/-- Programs whose outcomes depend on the arena, the output buffer, or the fuel, with the export's
arguments, `cap`, `outCap`, and `fuel`, and the expected bytes: a circular structure that an
output procedure or the result writes, and output that the buffer does not hold. -/
def resourceCases : List (String × UInt64 × UInt64 × UInt64 × List UInt8) :=
  [("(let ((p (list 1))) (set-cdr! p p) (write p))", 4096, 64, 100000, [7]),
    ("(let ((p (list 1 2))) (set-cdr! (cdr p) p) (display 1) p)", 4096, 64, 100000, [7]),
    ("(display \"abcdefgh\")", 4096, 8, 100000, [7]),
    ("(display \"abc\")", 4096, 4, 100000, [7]),
    ("(begin (display \"ab\") 1)", 4096, 4, 100000, 0 :: bytes "ab1"),
    ("(begin (display \"ab\") (car 1))", 4096, 8, 100000, [7]),
    ("(begin (display \"ab\") (car 1))", 4096, 64, 100000, 3 :: bytes "abwrong type of argument")]

def cap : UInt64 := 65536
def outCap : UInt64 := 65536

/-- The host of the checks: the console input, the files, the most bytes of a read reply and of a
written chunk, the number of console output bytes after which the host fails a write, and whether
it fails every read. -/
structure Host where
  input : List UInt8
  files : List (List UInt8 × List UInt8) := []
  readChunk : Nat := 65536
  writeChunk : Nat := 65536
  failAfter : Option Nat := none
  failReads : Bool := false
  stale : Bool := false

/-- A form's observation: the bytes that the host wrote during the form, the outcome's bytes, and
the location of a fault, as line and column, which an expected form with line 0 leaves free. -/
structure Form where
  output : List UInt8
  outcome : List UInt8
  line : Nat
  col : Nat
  deriving BEq, Repr

/-- The state of a drive: the session, the console input not yet sent, the console output of the
current form, the forms that ended, the verdicts that a stale reply had to receive and did not,
whether the session ended, the files, and the open files: the port's identity, the file's name,
whether it is open for input, and the offset of the next byte to read. -/
structure Drive where
  s : Session
  input : List UInt8
  output : Array UInt8
  forms : Array Form
  badVerdicts : Nat
  done : Bool
  files : List (List UInt8 × List UInt8)
  handles : List (UInt64 × List UInt8 × Bool × Nat)

/-- Bytes `a` to `b - 1` of the output buffer. -/
def outSlice (m : Machine) (a b : Nat) : List UInt8 :=
  (List.range (b - a)).map fun i => (m.out[a + i]!).toUInt8

def bytesOf (l : List UInt8) : LeanExe.Bytes := ⟨⟨l.toArray⟩⟩

/-- The replies that the request on top must reject, with their verdicts: another request, another
session, and a count beyond the span. -/
def staleReplies (s : Session) : List (UInt64 × UInt64 × UInt64 × UInt64 × LeanExe.Bytes × UInt64) :=
  [(s.sid, s.reqId + 1, RP_OK, 0, LeanExe.Bytes.empty, V_REQUEST),
    (s.sid + 1, s.reqId, RP_OK, 0, LeanExe.Bytes.empty, V_SESSION),
    (s.sid, s.reqId, RP_OK, s.m.reqLen + 1, bytesOf (List.replicate (s.m.reqLen + 1).toNat 65),
      V_BOUNDS),
    (s.sid, s.reqId, 7, 0, LeanExe.Bytes.empty, V_BOUNDS)]

/-- The drive after each stale reply, which must leave the session's requests and verdicts as they
were. -/
def sendStale (d : Drive) : Drive :=
  (staleReplies d.s).foldl (fun d (sid, id, tag, count, data, v) =>
    let s := resume sid id tag count data d.s
    let same := s.m.mode == d.s.m.mode && s.reqId == d.s.reqId && s.m.reqLen == d.s.m.reqLen &&
      s.m.reqStart == d.s.m.reqStart && s.m.pos == d.s.m.pos && s.inp.size == d.s.inp.size
    { d with s := s, badVerdicts := d.badVerdicts + (if s.reply == v && same then 0 else 1) })
    d

/-- The drive after the host serves a request on a file port: an open, a close, a read, or a
write, which the host takes whole. -/
def serveFile (h : Host) (d : Drive) : Drive :=
  let s := d.s
  let m := s.m
  let ok (d : Drive) : Drive := { d with s := resume s.sid s.reqId RP_OK 0 LeanExe.Bytes.empty s }
  if m.req == R_OPEN_IN || m.req == R_OPEN_OUT then
    let path := outSlice m m.reqStart.toNat (m.reqStart.toNat + m.reqLen.toNat)
    if m.req == R_OPEN_IN then
      if d.files.any (·.1 == path) then ok { d with handles := (m.reqPort, path, true, 0) :: d.handles }
      else { d with s := resume s.sid s.reqId RP_FAIL 0 LeanExe.Bytes.empty s }
    else
      let files := if d.files.any (·.1 == path) then d.files.map fun (n, c) => if n == path then (n, []) else (n, c)
        else d.files ++ [(path, [])]
      ok { d with files := files, handles := (m.reqPort, path, false, 0) :: d.handles }
  else if m.req == R_CLOSE then ok { d with handles := d.handles.filter (·.1 != m.reqPort) }
  else
    match d.handles.find? (·.1 == m.reqPort) with
    | none => { d with s := resume s.sid s.reqId RP_FAIL 0 LeanExe.Bytes.empty s }
    | some (_, path, _, off) =>
      if m.req == R_WRITE then
        let n := min h.writeChunk m.reqLen.toNat
        let chunk := outSlice m m.reqStart.toNat (m.reqStart.toNat + n)
        { d with
          s := resume s.sid s.reqId RP_OK n.toUInt64 LeanExe.Bytes.empty s
          files := d.files.map fun (f, c) => if f == path then (f, c ++ chunk) else (f, c) }
      else
        let content := ((d.files.lookup path).getD []).drop off
        if content.isEmpty then { d with s := resume s.sid s.reqId RP_EOF 0 LeanExe.Bytes.empty s }
        else
          let chunk := content.take (min h.readChunk m.reqLen.toNat)
          { d with
            s := resume s.sid s.reqId RP_OK chunk.length.toUInt64 (bytesOf chunk) s
            handles := d.handles.map fun hd => if hd.1 == m.reqPort then (hd.1, hd.2.1, hd.2.2.1, off + chunk.length) else hd }

/-- The drive after the host serves the request on top. -/
def serve (h : Host) (d : Drive) : Drive :=
  let d := if h.stale then sendStale d else d
  let s := d.s
  let m := s.m
  if m.reqPort > PORT_COUT || m.req == R_OPEN_IN || m.req == R_OPEN_OUT || m.req == R_CLOSE then
    serveFile h d
  else if m.req == R_WRITE then
    let n := min h.writeChunk m.reqLen.toNat
    let written := d.output.size
    match h.failAfter with
    | some k =>
      if written + n > k then
        let part := k - written
        let chunk := outSlice m m.reqStart.toNat (m.reqStart.toNat + part)
        { d with
          s := resume s.sid s.reqId RP_FAIL part.toUInt64 LeanExe.Bytes.empty s
          output := d.output ++ chunk.toArray }
      else
        let chunk := outSlice m m.reqStart.toNat (m.reqStart.toNat + n)
        { d with
          s := resume s.sid s.reqId RP_OK n.toUInt64 LeanExe.Bytes.empty s
          output := d.output ++ chunk.toArray }
    | none =>
      let chunk := outSlice m m.reqStart.toNat (m.reqStart.toNat + n)
      { d with
        s := resume s.sid s.reqId RP_OK n.toUInt64 LeanExe.Bytes.empty s
        output := d.output ++ chunk.toArray }
  else if h.failReads then { d with s := resume s.sid s.reqId RP_FAIL 0 LeanExe.Bytes.empty s }
  else
    match d.input with
    | [] => { d with s := resume s.sid s.reqId RP_EOF 0 LeanExe.Bytes.empty s }
    | _ =>
      let n := min h.readChunk m.reqLen.toNat
      let chunk := d.input.take n
      { d with
        s := resume s.sid s.reqId RP_OK chunk.length.toUInt64 (bytesOf chunk) s
        input := d.input.drop n }

/-- The form that the session's last return ended. -/
def formOf (d : Drive) : Form :=
  let m := d.s.m
  ⟨d.output.toList, outSlice m 0 m.outLen.toNat, (locLine m.loc).toNat, (locCol m.loc).toNat⟩

/-- The drive after at most `n` returns of `runFor`, each with the budget `fuel`. -/
def drive (h : Host) (fuel : UInt64) : Nat → Drive → Drive
  | 0, d => d
  | n + 1, d =>
    if d.done then d
    else
      let d := { d with s := runForWith names fuel d.s }
      let y := d.s.yield
      if y == Y_REQUEST then drive h fuel n (serve h d)
      else if y == Y_FORM then
        drive h fuel n { d with forms := d.forms.push (formOf d), output := #[], s := nextForm d.s }
      else if y == Y_DONE then { d with forms := d.forms.push (formOf d), done := true }
      else drive h fuel n d

/-- The forms of a session of kind `host` on `src` with the host `h`, each `runFor` with the
budget `fuel`, the number of wrong verdicts on stale replies, and the files at the end; `none`
when the session has not ended after 10,000,000 returns. -/
def sessionFiles (kind : UInt64) (h : Host) (fuel : UInt64) (src : String) :
    Option (Array Form × Nat × List (List UInt8 × List UInt8)) :=
  let s := init kind 7 cap outCap (bytesOf (bytes src))
  let d := drive h fuel 10000000 ⟨s, h.input, #[], #[], 0, false, h.files, []⟩
  if d.done then some (d.forms, d.badVerdicts, d.files) else none

/-- The forms of a session and the number of wrong verdicts. -/
def session (kind : UInt64) (h : Host) (fuel : UInt64) (src : String) : Option (Array Form × Nat) :=
  (sessionFiles kind h fuel src).map fun (f, b, _) => (f, b)

/-- A batch session's observation: the status byte, the console output, and the text, with the
files at the end. -/
def batchFiles (h : Host) (fuel : UInt64) (src : String) :
    Option (List UInt8 × Nat × List (List UInt8 × List UInt8)) :=
  match sessionFiles H_BATCH h fuel src with
  | some (forms, bad, files) =>
    match forms.toList with
    | [f] => some ((f.outcome.headD 255) :: f.output ++ f.outcome.drop 1, bad, files)
    | _ => none
  | none => none

/-- A batch session's observation without the files. -/
def batch (h : Host) (fuel : UInt64) (src : String) : Option (List UInt8 × Nat) :=
  (batchFiles h fuel src).map fun (o, b, _) => (o, b)

/-- Programs of batch sessions with their console input. -/
def batchCases : List (String × String) :=
  [(abbc, ""), (echo, "hello\nworld"), (echo, ""),
    ("(list (read-char) (peek-char) (read-char) (read-char) (read-char))", "abc"),
    ("(list (read) (read) (read) (read) (read) (read))",
      "(1 2 . (3)) foo \"st\\\"r\" #(1 #\\a) 'q"),
    ("(let ((x (read))) (set-car! x 9) x)", "(1 2)"),
    ("(let ((x (read))) (set-car! (cdr x) 9) x)", "'(1 2)"),
    ("(vector? (read))", "#(1)"), ("(read)", "(1 2"), ("(read)", ")"), ("(read)", "(a . b c)"),
    ("(read)", "  ; comment\n  sym  "), ("(list (read) (read-char) (read-char))", "abc de"),
    ("(read-char)", "\xc3"), ("(peek-char)", "\x01"),
    ("(begin (display (read)) (newline) (display (read)))", "hello world"),
    ("(list (read) (read))", "#xff #e12"), ("(read)", "1/2"), ("(read)", ""),
    ("(read)", "#\\space"), ("(read)", "#\\spa"), ("(list (read) (read))", "\"a b\" \"c"),
    ("(list (read) (read) (read))", "(abc def) \"long string\" 12345"),
    ("(begin (write (read)) (write (read)) (write (read)))", "#t #f ,@x"),
    ("(begin (display \"ab\") (display \"cdef\") 5)", ""),
    ("(begin (write '(1 \"two\" #\\3 (4 . 5))) (newline) (display '(1 \"two\" #\\3)) 'end)", ""),
    ("(define x 1) (display x) (car x)", ""), ("(display \"x\") (if)", "")]

/-- Batch programs with their console input and the outcomes written by hand: the status byte, the
output, and the text, which both `Console.outcome` and the sessions must give. -/
def handCases : List (String × String × UInt8 × String) :=
  [("(list (peek-char) (read-char) (read-char))", "ab", 0, "(#\\a #\\a #\\b)"),
    ("(let ((x (read))) (set-car! x 9) x)", "(1 2)", 0, "(9 2)"),
    ("(list (read) (read-char) (read))", "abc de", 0, "(abc #\\space de)"),
    ("(peek-char)", "\xc3", 1, "invalid byte at 0"),
    ("(display \"x\") (read)", ")", 1, "xunexpected ) at 0"),
    ("(read)", "(((", 1, "incomplete datum at 3"), ("(read)", "((((1.5", 4, "number outside the profile"),
    ("(begin (read-char) (read))", "x  ; c\n  (a . b)", 0, "(a . b)"),
    ("(list (read) (read) (read))", "1 2", 0, "(1 2 #<eof>)"),
    ("(begin (write (read)) (display (read-char)))", "\"q\\\"r\"z", 0, "\"q\\\"r\"z#<unspecified>")]

/-- A check of a batch session against `Console.outcome` under each budget, each size of written
chunks, each size of read replies, and stale replies; the number of failures. -/
def checkBatch (src input : String) : IO Nat := do
  let inp := bytes input
  let expected := Console.outcome Numeric.fixnum 100000000 inp (bytes src)
  let mut failures := 0
  let hosts : List (String × Host × UInt64) :=
    ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 64, 1000, 10000000].map fun f =>
      (s!"budget {f}", ({ input := inp } : Host), (f : UInt64))) ++
    ([1, 2, 3].map fun w => (s!"writes of {w}", ({ input := inp, writeChunk := w } : Host), 10000000)) ++
    ([1, 2, 3, 7].map fun r => (s!"reads of {r}", ({ input := inp, readChunk := r } : Host), 10000000)) ++
    [("stale replies", { input := inp, stale := true, readChunk := 2, writeChunk := 2 }, 5)]
  for (name, h, fuel) in hosts do
    match batch h fuel src with
    | some (got, bad) =>
      if some got != expected || bad != 0 then
        failures := failures + 1
        IO.eprintln s!"scheme engine: {repr src} on {repr input} with {name} gives {repr got} with {bad} wrong verdicts, expected {repr expected}"
    | none =>
      failures := failures + 1
      IO.eprintln s!"scheme engine: {repr src} on {repr input} with {name} does not end"
  return failures

/-- Interactive sessions on their console input, with the forms they must give. -/
def replCases : List (String × List Form) :=
  [("(define k #f)\n(+ 1 (call/cc (lambda (c) (set! k c) 4)))\n(+ 100 (k 9))\n(k 19)\n",
      [⟨[], 0 :: bytes "#<unspecified>", 0, 0⟩, ⟨[], 0 :: bytes "5", 0, 0⟩,
        ⟨[], 0 :: bytes "10", 0, 0⟩, ⟨[], 0 :: bytes "20", 0, 0⟩, ⟨[], [0], 0, 0⟩]),
    ("(car '())\n(+ 1 2)\n",
      [⟨[], 3 :: bytes "wrong type of argument", 1, 1⟩, ⟨[], 0 :: bytes "3", 0, 0⟩,
        ⟨[], [0], 0, 0⟩]),
    ("1 )\n2\n",
      [⟨[], 0 :: bytes "1", 0, 0⟩, ⟨[], 1 :: bytes "unexpected ) at 2", 1, 3⟩,
        ⟨[], 0 :: bytes "2", 0, 0⟩, ⟨[], [0], 0, 0⟩]),
    ("(display \"hi\") (read-char)x",
      [⟨bytes "hi", 0 :: bytes "#<unspecified>", 0, 0⟩, ⟨[], 0 :: bytes "#\\x", 0, 0⟩,
        ⟨[], [0], 0, 0⟩]),
    ("(define x 5)\nx\n(set! x (+ x 1))\nx\n(undefined-thing)\nx",
      [⟨[], 0 :: bytes "#<unspecified>", 0, 0⟩, ⟨[], 0 :: bytes "5", 0, 0⟩,
        ⟨[], 0 :: bytes "#<unspecified>", 0, 0⟩, ⟨[], 0 :: bytes "6", 0, 0⟩,
        ⟨[], 3 :: bytes "unbound variable: undefined-thing", 5, 1⟩, ⟨[], 0 :: bytes "6", 0, 0⟩,
        ⟨[], [0], 0, 0⟩]),
    ("(+ 1 2)\n  (car 5)\n(if)\n(1 2",
      [⟨[], 0 :: bytes "3", 0, 0⟩, ⟨[], 3 :: bytes "wrong type of argument", 2, 3⟩,
        ⟨[], 2 :: bytes "bad form: if", 3, 1⟩, ⟨[], 1 :: bytes "incomplete datum at 27", 4, 5⟩,
        ⟨[], [0], 0, 0⟩])]

/-- Whether a form meets an expected form: the same bytes, and the same location unless the
expected line is 0. -/
def Form.meets (f e : Form) : Bool :=
  f.output == e.output && f.outcome == e.outcome && (e.line == 0 || (f.line == e.line && f.col == e.col))

/-- A check of an interactive session under budgets, chunked reads, and stale replies. -/
def checkRepl (input : String) (expected : List Form) : IO Nat := do
  let inp := bytes input
  let mut failures := 0
  let hosts : List (String × Host × UInt64) :=
    [("budget 10000000", { input := inp }, 10000000), ("budget 1", { input := inp }, 1),
      ("budget 3", { input := inp }, 3), ("reads of 1", { input := inp, readChunk := 1 }, 10000000),
      ("reads of 4", { input := inp, readChunk := 4 }, 10000000),
      ("stale replies", { input := inp, stale := true, readChunk := 3 }, 7)]
  for (name, h, fuel) in hosts do
    match session H_REPL h fuel "" with
    | some (forms, bad) =>
      if forms.size != expected.length || !(forms.toList.zip expected).all (fun (f, e) => f.meets e) ||
          bad != 0 then
        failures := failures + 1
        IO.eprintln s!"scheme engine: the session {repr input} with {name} gives {repr forms} with {bad} wrong verdicts"
    | none =>
      failures := failures + 1
      IO.eprintln s!"scheme engine: the session {repr input} with {name} does not end"
  return failures

/-- Batch sessions whose faults must name the source location, as line and column, with their
console input and their expected outcome's status. -/
def locationCases : List (String × String × UInt8 × Nat × Nat) :=
  [("\n  (car '())", "", 3, 2, 3), ("(define g (lambda (x) (car x)))\n(g 5)", "", 3, 1, 23),
    ("(+ 1 2)\n(if)", "", 2, 2, 1), ("(define x 1)\n(+ x y)", "", 3, 2, 1), ("x", "", 3, 1, 1),
    ("(1 2\n  3", "", 1, 2, 4), ("(let ((a 1) (a 2)) a)", "", 2, 1, 1),
    ("(let ((a (list 1))) (let ((b 2) (b 3)) b))", "", 2, 1, 21), ("(define (f) 1)", "", 2, 1, 1),
    ("(display \"a\")\n(newline)\n(car 1)", "", 3, 3, 1),
    ("(define f (lambda () (car 1) 2))\n(f)", "", 3, 1, 22), ("(apply car '(1))", "", 3, 1, 1),
    ("\n(read-char)", "\xc3", 1, 2, 1), ("(read)", "\n\n (1 . )", 1, 3, 7),
    ("(define y 2)\n(set! z (+ y 1))", "", 3, 2, 1), ("(if (car 1) 2 3)", "", 3, 1, 5),
    ("(define v (vector-ref 1))", "", 3, 1, 11), ("(list 1 (car 2) 3)", "", 3, 1, 9),
    ("(map car '(1 2))", "", 3, 1, 1), ("(abc", "", 1, 1, 5),
    ("(lambda (a a) (car a))", "", 2, 1, 1), ("(let ((a (list 1)) (a 2)) a)", "", 2, 1, 1),
    ("(list (let ((b (car 1)) (b 1)) b))", "", 2, 1, 7), ("(f 1 . 2)", "", 2, 1, 1),
    ("(begin (car 1) . 2)", "", 2, 1, 1)]

/-- A check of the locations of faults. -/
def checkLocations : IO Nat := do
  let mut failures := 0
  for (src, input, status, line, col) in locationCases do
    match session H_BATCH { input := bytes input } 10000000 src with
    | some (forms, _) =>
      match forms.toList with
      | [f] =>
        if f.outcome.headD 255 != status || f.line != line || f.col != col then
          failures := failures + 1
          IO.eprintln s!"scheme engine: {repr src} gives {repr f}, expected status {status} at line {line}, column {col}"
      | _ =>
        failures := failures + 1
        IO.eprintln s!"scheme engine: {repr src} gives several forms"
    | none =>
      failures := failures + 1
      IO.eprintln s!"scheme engine: {repr src} does not end"
  return failures

/-- Checks of the session's failures of its host: a write that fails after 3 bytes, with the bytes
written before it, and a read that fails. -/
def checkFailures : IO Nat := do
  let mut failures := 0
  let cases : List (String × Host × List UInt8 × List UInt8) :=
    [("(begin (display \"ab\") (display \"cdef\") 5)", { input := [], failAfter := some 3 },
        bytes "abc", 8 :: bytes "output failure"),
      ("(begin (display \"ab\") (display \"cdef\") 5)",
        { input := [], failAfter := some 3, writeChunk := 1 }, bytes "abc",
        8 :: bytes "output failure"),
      ("(begin (display \"ab\") (read-char))", { input := [], failReads := true }, bytes "ab",
        8 :: bytes "input failure")]
  for (src, h, out, outcome) in cases do
    match session H_BATCH h 10000000 src with
    | some (forms, _) =>
      match forms.toList with
      | [f] =>
        if f.output != out || f.outcome != outcome then
          failures := failures + 1
          IO.eprintln s!"scheme engine: {repr src} with a failing host gives {repr f}"
      | _ =>
        failures := failures + 1
        IO.eprintln s!"scheme engine: {repr src} with a failing host gives several forms"
    | none =>
      failures := failures + 1
      IO.eprintln s!"scheme engine: {repr src} with a failing host does not end"
  -- a reply to a session that waits for none, and a budget of 0 steps
  let s := init H_BATCH 7 cap outCap (bytesOf (bytes "(display 1)"))
  let s0 := runForWith names 0 s
  if s0.yield != Y_BUDGET || s0.m.mode != s.m.mode || s0.m.top != s.m.top || s0.m.pos != s.m.pos then
    failures := failures + 1
    IO.eprintln "scheme engine: a budget of 0 steps changes the session"
  let r := resume 7 s.reqId RP_OK 0 LeanExe.Bytes.empty s
  if r.reply != V_NO_REQUEST then
    failures := failures + 1
    IO.eprintln "scheme engine: a reply without a request is accepted"
  let s1 := runForWith names 10000000 s
  let r1 := resume 7 s1.reqId RP_OK 1 LeanExe.Bytes.empty s1
  let r2 := resume 7 s1.reqId RP_OK 1 LeanExe.Bytes.empty r1
  if s1.yield != Y_REQUEST || r1.reply != V_ACCEPTED || r2.reply == V_ACCEPTED then
    failures := failures + 1
    IO.eprintln "scheme engine: a repeated reply is accepted"
  return failures

/-- The files of the cases of file ports, by name and contents. -/
def fs (l : List (String × String)) : List (List UInt8 × List UInt8) := l.map fun (n, c) => (bytes n, bytes c)

/-- Batch programs with files and console input, and their outcomes and files at the end written
by hand, among them the design's escape from a file callback, its files and nonlocal exit, and its
loading: the status byte, the console output, and the text. -/
def fileCases : List (String × String × List (String × String) × UInt8 × String × List (String × String)) :=
  [("(let ((p (call/cc
           (lambda (out)
             (call-with-input-file \"letter\" (lambda (in) (out in)))))))
  (let ((c (read-char p)))
    (close-input-port p)
    c))", "", [("letter", "A")], 0, "#\\A", [("letter", "A")]),
    ("(define a (open-input-file \"a\"))
(define b (open-input-file \"b\"))
(define c1 (read-char a))
(close-input-port a)
(list c1 (read-char b) (peek-char b) (peek-char b) (read-char b) (read-char b) (input-port? a)
  (eof-object? (peek-char b)))", "", [("a", "xy"), ("b", "pq")], 0,
      "(#\\x #\\p #\\q #\\q #\\q #<eof> #t #t)", [("a", "xy"), ("b", "pq")]),
    ("(define a (open-input-file \"a\")) (close-input-port a) (read-char a)", "", [("a", "xy")], 3,
      "closed port", [("a", "xy")]),
    ("(define p #f)
(call-with-output-file \"out\" (lambda (port) (set! p port) (write 'hi port) (display \" there\" port)))
(write-char #\\x p)", "", [], 3, "closed port", [("out", "hi there")]),
    ("(call-with-output-file \"o\" (lambda (p) (write '(1 \"a\") p) (newline p) 'done))", "", [], 0,
      "done", [("o", "(1 \"a\")\n")]),
    ("(open-input-file \"missing\")", "", [], 3, "cannot open file", []),
    ("(call-with-input-file \"missing\" read)", "", [], 3, "cannot open file", []),
    ("(call-with-input-file \"a\" 5)", "", [("a", "x")], 3, "wrong type of argument", [("a", "x")]),
    ("(load \"defs.scm\") (sq 7)", "", [("defs.scm", "(define sq (lambda (x) (* x x)))")], 0, "49",
      [("defs.scm", "(define sq (lambda (x) (* x x)))")]),
    ("(begin (read-char) (load \"defs.scm\") (list (read-char) (sq 3)))", "ab",
      [("defs.scm", "(define sq (lambda (x) (* x x)))")], 0, "(#\\b 9)",
      [("defs.scm", "(define sq (lambda (x) (* x x)))")]),
    ("(define n 0) (load \"k.scm\") (set! n (+ n 1)) (if (< n 2) (k #f) 'end)", "",
      [("k.scm", "(define k #f)\n(display \"x\")\n(call/cc (lambda (c) (set! k c)))\n(display \"y\")")], 0,
      "xyyend", [("k.scm", "(define k #f)\n(display \"x\")\n(call/cc (lambda (c) (set! k c)))\n(display \"y\")")]),
    ("(load \"bad.scm\")", "", [("bad.scm", "(1 2")], 1, "incomplete datum at 4", [("bad.scm", "(1 2")]),
    ("(load \"missing.scm\")", "", [], 3, "cannot open file", []),
    ("(load \"s.scm\") z", "", [("s.scm", "(define z 1)\n(if)")], 2, "bad form: if",
      [("s.scm", "(define z 1)\n(if)")]),
    ("(load 5)", "", [], 3, "wrong type of argument", []),
    ("(write 1 (open-input-file \"a\"))", "", [("a", "")], 3, "wrong type of argument", [("a", "")]),
    ("(let ((p (open-output-file \"o\"))) (close-output-port p) (close-output-port p) 'ok)", "", [],
      0, "ok", [("o", "")]),
    ("(list (input-port? (current-input-port)) (output-port? (current-input-port)) (input-port? 5)
  (eq? (current-output-port) (current-output-port)) (current-output-port))", "", [], 0,
      "(#t #f #f #t #<port>)", []),
    ("(display \"z\" (current-output-port)) (write-char #\\y (current-output-port))", "", [], 0,
      "zy#<unspecified>", []),
    ("(let ((p (open-input-file \"d\"))) (list (read p) (read p) (read p)))", "", [("d", "(1 2) foo")],
      0, "((1 2) foo #<eof>)", [("d", "(1 2) foo")]),
    ("(call-with-output-file \"t\" (lambda (p) (write \"s\" p))) (call-with-input-file \"t\" read)", "",
      [], 0, "\"s\"", [("t", "\"s\"")]),
    ("(define r #f) (define n 0)
(call-with-input-file \"letter\" (lambda (p) (call/cc (lambda (c) (set! r c))) (set! n (+ n 1)) (read-char p)))
(if (< n 2) (r #f) n)", "", [("letter", "A")], 3, "closed port", [("letter", "A")]),
    ("(define o (open-output-file \"o\"))
(define i (open-input-file \"i\"))
(write (read i) o) (display (read-char i)) (write (read i) o) (close-output-port o) (read i)", "",
      [("i", "(a) b\n(c)")], 0, " (c)", [("i", "(a) b\n(c)"), ("o", "(a)b")]),
    ("(define i (open-input-file \"i\")) (close-input-port (current-input-port)) (read-char)", "x",
      [("i", "")], 3, "closed port", [("i", "")]),
    ("(define i (open-input-file \"i\")) (list (read-char) (read-char i) (read-char) (read-char i) (read i))",
      "ab", [("i", "xy")], 0, "(#\\a #\\x #\\b #\\y #<eof>)", [("i", "xy")]),
    ("(define a (open-input-file \"a\")) (close-input-port a) (define b (open-input-file \"b\"))
(list (eq? a b) (read-char b))", "", [("a", "x"), ("b", "y")], 0, "(#f #\\y)", [("a", "x"), ("b", "y")]),
    ("(define o (open-output-file \"o\")) (write 'x o) (call-with-input-file \"o\" read)", "", [], 0, "x",
      [("o", "x")]),
    ("(call-with-output-file \"o\" (lambda (p) (write-char #\\n p)))", "", [("o", "old")], 0,
      "#<unspecified>", [("o", "n")]),
    ("(call-with-output-file \"o\" 5)", "", [], 3, "wrong type of argument", []),
    ("(load \"bad.scm\")", "", [("bad.scm", "(display \"x\") (1 2")], 1, "incomplete datum at 18",
      [("bad.scm", "(display \"x\") (1 2")]),
    ("(load \"s.scm\")", "", [("s.scm", "(display \"z\")\n(if)")], 2, "zbad form: if",
      [("s.scm", "(display \"z\")\n(if)")]),
    ("(define x 'top) ((lambda (x) (load \"x.scm\")) 'local)", "", [("x.scm", "x")], 0, "top",
      [("x.scm", "x")]),
    ("(define i (open-input-file \"i\")) (read-char i) (load \"d.scm\") (list (read-char i) q)", "",
      [("i", "xy"), ("d.scm", "(define q 1)")], 0, "(#\\y 1)", [("i", "xy"), ("d.scm", "(define q 1)")]),
    ("(call-with-input-file \"a\" (lambda (p) (close-input-port p) 'x))", "", [("a", "x")], 0, "x",
      [("a", "x")]),
    ("(define a (open-input-file \"a\")) (close-input-port a) (peek-char a)", "", [("a", "x")], 3,
      "closed port", [("a", "x")]),
    ("(define a (open-input-file \"a\")) (close-input-port a) (read a)", "", [("a", "x")], 3,
      "closed port", [("a", "x")]),
    ("(define o (open-output-file \"o\")) (close-output-port o) (newline o)", "", [], 3, "closed port",
      [("o", "")]),
    ("(define o (open-output-file \"o\")) (close-output-port o) (display 1 o)", "", [], 3, "closed port",
      [("o", "")]),
    ("(define a (open-input-file \"f\")) (define b (open-input-file \"f\")) (define c (read-char a))
(close-input-port a) (list c (read-char b))", "", [("f", "xy")], 0, "(#\\x #\\x)", [("f", "xy")]),
    ("(define f (open-input-file \"f\")) (define n 0) (load \"k2.scm\") (set! n (+ n 1))
(if (< n 2) (k (read-char f)) (read-char f))", "",
      [("f", "ab"), ("k2.scm", "(define k #f)\n(display (call/cc (lambda (c) (set! k c) \"x\")))")], 0,
      "xa#\\b", [("f", "ab"), ("k2.scm", "(define k #f)\n(display (call/cc (lambda (c) (set! k c) \"x\")))")]),
    ("(call-with-output-file \"o\" (lambda (p) (display \"abcdef\" p) (write \"g\" p)))", "", [], 0,
      "#<unspecified>", [("o", "abcdef\"g\"")])]

/-- A check of a batch session with files against `Console.outcomeFiles` and against its outcome
and files written by hand, under each budget, size of chunks, and stale replies. -/
def checkFiles (src input : String) (files : List (String × String)) (status : UInt8) (text : String)
    (after : List (String × String)) : IO Nat := do
  let inp := bytes input
  let expected := status :: bytes text
  let ref := Console.outcomeFiles Numeric.fixnum 100000000 inp (some (fs files)) (bytes src)
  let mut failures := 0
  if ref != (some expected, some (fs after)) then
    failures := failures + 1
    IO.eprintln s!"scheme engine: the reference gives {repr src} the outcome {repr ref.1} and the files {repr ref.2}"
  let hosts : List (String × Host × UInt64) :=
    ([1, 2, 3, 5, 8, 13, 10000000].map fun f =>
      (s!"budget {f}", ({ input := inp, files := fs files } : Host), (f : UInt64))) ++
    ([1, 2, 7].map fun r =>
      (s!"reads of {r}", ({ input := inp, files := fs files, readChunk := r } : Host), 10000000)) ++
    [("writes of 1", { input := inp, files := fs files, writeChunk := 1 }, 10000000)] ++
    [("stale replies", { input := inp, files := fs files, stale := true, readChunk := 2, writeChunk := 2 }, 5)]
  for (name, h, fuel) in hosts do
    match batchFiles h fuel src with
    | some (got, bad, gotFiles) =>
      if got != expected || bad != 0 || gotFiles != fs after then
        failures := failures + 1
        IO.eprintln s!"scheme engine: {repr src} with {name} gives {repr got} and the files {repr gotFiles} with {bad} wrong verdicts"
    | none =>
      failures := failures + 1
      IO.eprintln s!"scheme engine: {repr src} with {name} does not end"
  return failures

/-- All checks of the engine, with a line on the standard error that counts them; the number of
failures. -/
def engineChecks : IO UInt32 := do
  (← IO.getStdout).flush
  let mut failures := 0
  for (src, input) in batchCases do
    failures := failures + (← checkBatch src input)
  for (input, expected) in replCases do
    failures := failures + (← checkRepl input expected)
  for (src, input, status, text) in handCases do
    let expected := status :: bytes text
    if Console.outcome Numeric.fixnum 100000000 (bytes input) (bytes src) != some expected then
      failures := failures + 1
      IO.eprintln s!"scheme engine: the reference gives {repr src} on {repr input} another outcome than {repr expected}"
    failures := failures + (← checkBatch src input)
  for (src, input, files, status, text, after) in fileCases do
    failures := failures + (← checkFiles src input files status text after)
  -- an interactive session that loads a file, then reads the console after the loaded forms
  let replFiles := fs [("defs.scm", "(define sq (lambda (x) (* x x)))\n(display \"loaded\")")]
  for (name, h, fuel) in [("budget 10000000", ({ input := bytes "(load \"defs.scm\")\n(sq 5) (read-char)x", files := replFiles } : Host), (10000000 : UInt64)),
      ("reads of 1", { input := bytes "(load \"defs.scm\")\n(sq 5) (read-char)x", files := replFiles, readChunk := 1 }, 10000000),
      ("budget 2", { input := bytes "(load \"defs.scm\")\n(sq 5) (read-char)x", files := replFiles }, 2)] do
    let expected : List Form := [⟨bytes "loaded", 0 :: bytes "#<unspecified>", 0, 0⟩, ⟨[], 0 :: bytes "25", 0, 0⟩,
      ⟨[], 0 :: bytes "#\\x", 0, 0⟩, ⟨[], [0], 0, 0⟩]
    match sessionFiles H_REPL h fuel "" with
    | some (forms, _, _) =>
      if forms.size != expected.length || !(forms.toList.zip expected).all (fun (f, e) => f.meets e) then
        failures := failures + 1
        IO.eprintln s!"scheme engine: the session that loads defs.scm with {name} gives {repr forms}"
    | none =>
      failures := failures + 1
      IO.eprintln s!"scheme engine: the session that loads defs.scm with {name} does not end"
  failures := failures + (← checkLocations)
  failures := failures + (← checkFailures)
  IO.eprintln s!"scheme engine: {batchCases.length + handCases.length} batch programs under 24 hosts each, {replCases.length} interactive sessions under 6 hosts each, {locationCases.length} locations, {fileCases.length} programs with files under 12 hosts each, 3 failing hosts; {failures} failures"
  return failures.toUInt32

end TestSupport.Scheme.Cases.Ports
