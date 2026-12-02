module

public import Demos.Scheme.Corpus
public import Demos.Scheme.Machine.Run
public import Demos.Scheme.Machine.Names
public import TestSupport.Scheme.Oracle
public import TestSupport.Scheme.Cases.Strings
public import TestSupport.Scheme.Cases.Float
public import TestSupport.Scheme.Cases.Ports
public import TestSupport.Scheme.Cases.Collector

@[expose] public section

/-! The cases of the module `scheme`, the export `run` of the executable interpreter.  Each program
of the corpus `Demos.Scheme.Corpus.all` and of `syntaxCases` runs in native Lean in mode 0, which
reads and writes the data, mode 1, which expands and writes the code, and mode 2, which evaluates
and writes the value.  Each result must equal the reference semantics's, from
`TestSupport.Scheme.Oracle` and `Demos.Scheme.Semantics.outcome`, and in mode 2 a corpus program's
result must also equal the outcome that the corpus states by hand.  `resourceCases` give the
outcomes that the reference semantics does not have: fuel exhausted, out of space, and output
limit.  Each family of procedures of tracks B, C, and D adds its programs and resource cases in its
own module of `tests/TestSupport/Scheme/Cases/`, which the lists of this module precede, and the
ports family adds the checks of the engine's sessions, `Ports.engineChecks`, which print no case
line.  The collector's resource cases come last, and its checks, `Collector.checks`, print no case
line either.  The cases
print one line for each program and mode, whose expected result is the native result, for the
module in the Wasmtime host, with 2 blocks that stay allocated after the call: the host's buffer of
the source and the result's buffer. -/

namespace TestSupport.Scheme.Cases

open Demos.Scheme Demos.Scheme.Semantics TestSupport.Scheme.Oracle

/-- Programs that test the reader and the expander beyond the corpus: the forms of each read
error, the derived forms' syntax errors and their order, temporaries, nested definitions, and
quasiquotation. -/
def syntaxCases : List String :=
  ["'(a . b) #(1 \"x\" #\\A) `(1 ,x ,@y)", "#t #F #x-1f #b101 #e7 #i7 1/2 +5 -0 ... + -",
    "(1 . 2 . 3)", "(. 1)", "#(1 . 2)", "\"a\\qb\"", "\"abc", "#\\", "#", "#q", "abc\x01",
    "(a ')", "(a . )", "'", "x;comment\n(y)", "(((((1)))))", "\"\xc3\xa9\"", "#\\(",
    "#\\SPACE #\\Newline", "abcdefghijklmnopqrstuvwxyz0123456789abcdefghij",
    "(begin (define a 1) (begin (define b 2)) (define c 3))", "(begin (define a 1) 2)",
    "(begin)", "(define (f) 1)", "(define 5 6)", "(let loop ((i 0)) i)", "(letrec () 1)",
    "(letrec ((a 1) (b a)) b)", "(lambda (a b . c) c)", "(lambda args args)",
    "(lambda (x . if) x)", "(let ((x 1) (x 2)) x)", "(letrec ((x 1) (x 2)) x)",
    "(cond (1 => 2))", "(cond)", "(cond (else))", "(cond (else 1) (2))", "(case 1)",
    "(case 1 (else 1) ((2) 3))", "(case 1 (5 1))", "`(1 . ,x)", "`(1 unquote x)", "`,@x",
    "`#(a ,b ,@c)", "``,,x", "`(unquote x y)", "(quote)", "(if 1)", "(set! if 1)", "(f . 5)",
    "((lambda (x) x) . 5)", "(lambda (x))", "(lambda (x) . 5)", "(begin . 5)",
    "(let ((x 1) . 5) x)", "(let ((x)) x)", "(or 1 . 2)", "(and 1 2 3)", "(delay 1)",
    "(unquote 1)", "(case 1 ((1 2) 3) ((2) 4))",
    "(case 1 ((a b) 3) ((\"s\") 4) ((\"s\") 5) (((1)) 6) (((1)) 7))",
    "(let ((cons 1)) `(a ,cons))", "(lambda (x) (lambda (y) (set! x y) x))",
    "(letrec ((f (lambda () g)) (g 1)) (f))", "(define x 1) (begin (define y 2)) x y", "(("]

def cap : UInt64 := 65536
def outCap : UInt64 := 65536
def fuel : UInt64 := 10000000

/-- The bytes `bs` in hexadecimal, two digits a byte. -/
def hex (bs : List UInt8) : String :=
  String.join (bs.map fun b =>
    let digits := Nat.toDigits 16 b.toNat
    String.ofList (if digits.length < 2 then '0' :: digits else digits))

/-- The native result of the export on the program `src` in mode `mode`. -/
def native (mode : UInt64) (src : List UInt8) : List UInt8 :=
  (Machine.runWith Machine.names mode cap outCap fuel ⟨⟨src.toArray⟩⟩).data.toList

/-- The reference outcome of a mode, or `none` for a run of the reference semantics that has not
ended after 100,000,000 rules.  The console input of mode 2 is empty, and its output precedes the
outcome's text, as in the export's result. -/
def reference (mode : UInt64) (src : List UInt8) : Option (List UInt8) :=
  if mode == 0 then some (readOutcome src) else if mode == 1 then some (expandOutcome src)
  else Console.outcome Numeric.fixnum 100000000 [] src

/-- Programs whose outcomes depend on the arena, the output buffer, or the fuel, with the export's
arguments and the expected bytes: among them a buffer of 0 bytes, which counts as 1, and errors
whose texts do not fit, which give status 7 alone. -/
def resourceCases : List (String × UInt64 × UInt64 × UInt64 × List UInt8) :=
  [("(letrec ((f (lambda () (f)))) (f))", 65536, 64, 100000, [6]),
    ("(letrec ((f (lambda () (f)))) (f))", 256, 64, 100000, [6]),
    ("(let ((p (list 1 2))) (set-cdr! (cdr p) p) p)", 4096, 64, 100000, [7]),
    ("(list 1 2 3)", 4096, 4, 100000, [7]),
    ("(list 1 2 3)", 4096, 8, 100000, 0 :: bytes "(1 2 3)"),
    ("42", 4096, 0, 100000, [7]),
    ("42", 4096, 1, 100000, [7]),
    ("(foo)", 4096, 8, 100000, [7]),
    ("(car '())", 4096, 4, 100000, [7]),
    ("(1 2", 4096, 8, 100000, [7]),
    ("(+ 1 2)", 4096, 64, 0, [6]),
    ("(letrec ((loop (lambda (n) (if (= n 0) 'done (loop (- n 1)))))) (loop 100000))",
      16777216, 64, 100000000, 0 :: bytes "done")]

/-- Prints the cases, and returns the number of programs whose native result differs from the
reference's. -/
def cases : IO UInt32 := do
  let mut failures : UInt32 := 0
  let programs := Corpus.all.map Corpus.Case.src ++ syntaxCases ++ Strings.programs ++
    Flonum.programs ++ Ports.programs
  for src in programs do
    let b := bytes src
    for mode in [(0 : UInt64), 1, 2] do
      let got := native mode b
      if some got != reference mode b then
        failures := failures + 1
        IO.eprintln s!"scheme: mode {mode} differs from the reference on {repr src}"
      IO.println s!"scheme|run|bytes|i64:{mode} i64:{cap} i64:{outCap} i64:{fuel} bytes:{hex b}|{hex got}|2"
  for c in Corpus.all do
    if native 2 (bytes c.src) != c.expected then
      failures := failures + 1
      IO.eprintln s!"scheme: the case {c.name} differs from its expected outcome"
  for (src, cap, outCap, fuel, expected) in resourceCases ++ Strings.resourceCases ++
      Flonum.resourceCases ++ Ports.resourceCases ++ Collector.resourceCases do
    let b := bytes src
    let got := (Machine.runWith Machine.names 2 cap outCap fuel ⟨⟨b.toArray⟩⟩).data.toList
    if got != expected then
      failures := failures + 1
      IO.eprintln s!"scheme: the resource case {repr src} gives {hex got}"
    IO.println s!"scheme|run|bytes|i64:2 i64:{cap} i64:{outCap} i64:{fuel} bytes:{hex b}|{hex got}|2"
  failures := failures + (← Ports.engineChecks)
  failures := failures + (← Collector.checks programs)
  return failures

end TestSupport.Scheme.Cases
