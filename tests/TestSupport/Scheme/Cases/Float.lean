module

public import Demos.Scheme.Semantics.Datum
public import TestSupport.Numerics.WorstCases

@[expose] public section

/-! The case executable's programs of the family of binary64 floating point (track C), which
`TestSupport.Scheme.Cases.cases` runs after those of the strings family.  Each elementary function
has a program that applies it to the inputs of the library's own tests, written as numerals that
read back as the inputs: the special values of `TestSupport.Numerics.FunctionCases.specials`, the
points that `TestSupport.Numerics.FunctionCases.cases` adds for each function or the edges of
`ExpAccuracy`, `LogAccuracy`, and `TrigAccuracy`, and the inputs of `TestSupport.Numerics.WorstCases`.
The extras also have the sweeps of `FunctionCases.cases`.  The reference semantics computes each
call with the library's Lean function, so the machine's agreement with the reference on these
programs is agreement with the library function's bits, which the shortest written form identifies
for every value but a NaN.  The programs of `written` each write one finite value, whose written
form the resource cases also state by hand. -/

namespace TestSupport.Scheme.Cases.Flonum

open Demos.Scheme.Semantics TestSupport.Numerics

/-- The numeral of a binary64 value, which reads back as the value. -/
def numeral (x : Float) : String := String.ofList ((Binary64.write x).map fun b => Char.ofNat b.toNat)

/-- A program that lists the calls of `f` on the inputs. -/
def calls (f : String) (xs : List Float) : String :=
  "(list" ++ String.join (xs.map fun x => s!" ({f} {numeral x})") ++ ")"

/-- A program that lists the calls of `f` of an exact order, `jn` or `yn`, on the pairs. -/
def callsN (f : String) (xs : List (Int × Float)) : String :=
  "(list" ++ String.join (xs.map fun (n, x) => s!" ({f} {n} {numeral x})") ++ ")"

/-- `n` points from `a` with step `d`, as `TestSupport.Numerics.FunctionCases.sweep` gives them. -/
def sweep (a d : Float) (n : Nat) : List Float := (List.range n).map fun i => a + i.toFloat * d

/-- A program that lists the calls of the two-argument `f` on the pairs. -/
def calls2 (f : String) (xs : List (Float × Float)) : String :=
  "(list" ++ String.join (xs.map fun (x, y) => s!" ({f} {numeral x} {numeral y})") ++ ")"

def bits (ws : Array UInt64) : List Float := ws.toList.map Float.ofBits

def bitPairs (ws : Array (UInt64 × UInt64)) : List (Float × Float) :=
  ws.toList.map fun (a, b) => (Float.ofBits a, Float.ofBits b)

def pairs (xs ys : List Float) : List (Float × Float) := xs.flatMap fun x => ys.map (x, ·)

/-- The inputs whose results are real: the profile reports the restriction for a negative argument
of `sqrt` and `log`, an argument of `asin` and `acos` beyond 1 in magnitude, and a negative base of
`expt` with an exponent that is no integer and no NaN, so each program keeps the other inputs. -/
def nonnegative (xs : List Float) : List Float := xs.filter fun x => !(x < 0)

def unitRange (xs : List Float) : List Float := xs.filter fun x => !(x.abs > 1)

/-- The inputs whose results are real for `log1p` and `acosh`, which report the restriction below
-1 and below 1. -/
def aboveMinusOne (xs : List Float) : List Float := xs.filter fun x => !(x < -1)

def atLeastOne (xs : List Float) : List Float := xs.filter fun x => !(x < 1)

def realPowers (xs : List (Float × Float)) : List (Float × Float) :=
  xs.filter fun (b, e) => !(b < 0) || Demos.Scheme.Semantics.Binary64.isIntegral e || e.isNaN

def inf : Float := Float.ofBits 0x7FF0000000000000

def nan : Float := Float.ofBits 0x7FF8000000000000

/-- The special values of `TestSupport.Numerics.FunctionCases.specials`. -/
def specials : List Float :=
  [0.0, -0.0, Float.ofBits 1, 1e-300, -1e-300, 1e-20, 0.5, -0.5, 1.0, -1.0, 2.0, -3.25, 10.0,
    100.0, 1e300, -1e300, inf, -inf, nan]

/-- The edges of `TestSupport.Numerics.ExpAccuracy.args`. -/
def expEdges : List Float :=
  [709.782712893384, 709.0, -708.3964185322641, -745.1332191019411, -745.0, -744.44007192138122,
    512.0, -512.0, 1024.0, -1024.0, Float.ofBits 0x3C90000000000000,
    -Float.ofBits 0x3C90000000000000, 1.0, -1.0, 0.5]

/-- The edges of `TestSupport.Numerics.LogAccuracy.args`. -/
def logEdges : List Float :=
  bits #[0x3FEE000000000000, 0x3FF1090000000000, 0x0010000000000000, 0x000FFFFFFFFFFFFF, 2,
    0x7FEFFFFFFFFFFFFF, 0x3FE6000000000000, 0x3FF6000000000000]

/-- The hard arguments of `TestSupport.Numerics.TrigAccuracy.args`, with their negations. -/
def trigHard : List Float :=
  let hard := [Float.ofBits (((1872 : UInt64) <<< (52 : UInt64)) |||
    (6381956970095103 - 4503599627370496)), 1647100.0, 1e22, 1e300, Float.ofBits 0x7FEFFFFFFFFFFFFF]
  hard ++ hard.map (- ·)

/-- Programs that write one finite nonzero binary64 value, with the written form by hand, which
the corpus omits for the cost of `print64Ecma` in the kernel. -/
def written : List (String × String) :=
  [("1.", "1.0"), ("#i1", "1.0"),
    ("-100.0", "-100.0"),
    (".5", "0.5"),
    ("1e21", "1e+21"),
    ("1.5e-7", "1.5e-7"),
    ("1e-6", "0.000001"),
    ("123456789012345680000.", "123456789012345680000.0"),
    ("4.9e-324", "5e-324"),
    ("1.7976931348623157e308", "1.7976931348623157e+308"),
    ("(+ 0.1 0.2)", "0.30000000000000004"),
    ("(* 1.1 1.1)", "1.2100000000000002"),
    ("(+ 1152921504606846975 1 -1 0.0)", "1152921504606847000.0"),
    ("(log2 8)", "3.0"), ("(log10 100)", "2.0"), ("(exp2 10)", "1024.0"), ("(cospi 1)", "-1.0"),
    ("(tanh +inf.0)", "1.0"), ("(expm1 -inf.0)", "-1.0"), ("(j0 0)", "1.0"),
    ("(erf +inf.0)", "1.0")]

/-- The points of `TestSupport.Numerics.FunctionCases.cases` for the extras. -/
def exp2Points : List Float :=
  [-1075.0, -1074.5, -1022.0, 1023.0, 1024.0, -323.5, 308.2, 308.3] ++ sweep (-40.0) 2.7 30

def logPoints (a b : Float) : List Float := [0.9999, 1.0001, a, b] ++ sweep 0.01 0.73 30

def piPoints : List Float := [0.25, 0.75, 1.5, -2.5, 4503599627370496.0] ++ sweep (-3.0) 0.19 30

def hyperbolicPoints : List Float := [22.0, 710.0, 710.5, 711.0] ++ sweep (-30.0) 2.1 30

def inversePoints : List Float := [0.999, -0.999, 1.0000001, 2.5, 1e8, 3e8] ++ sweep (-3.0) 0.21 30

def besselPoints : List Float :=
  [2.404825557695773, 3.8317, 0.8935769662791675] ++ sweep 0.1 1.7 30

/-- The orders and arguments of `jn` and `yn` in `TestSupport.Numerics.FunctionCases.cases`, with
negative orders. -/
def orderPairs : List (Int × Float) :=
  ([0, 1, 2, 5, 40, -1, -2, -5] : List Int).flatMap fun n =>
    [0.0, -0.0, 0.5, -2.0, 3.0, 50.0, 1e300, inf, nan].map (n, ·)

/-- The extras' programs on the library's test inputs. -/
def extras : List String :=
  [calls "exp2" (specials ++ exp2Points ++ bits WorstCases.exp2),
    calls "exp10" (specials ++ exp2Points ++ bits WorstCases.exp10),
    calls "expm1" (specials ++ bits WorstCases.expm1),
    calls "tanh" (specials ++ bits WorstCases.tanh),
    calls "log2" (nonnegative (specials ++ logPoints 3.0 1024.0 ++ bits WorstCases.log2)),
    calls "log10" (nonnegative (specials ++ logPoints 1000.0 1e-5 ++ bits WorstCases.log10)),
    calls "log1p" (aboveMinusOne (specials ++ [-0.999, -1.5, 0.29, 0.41, 1e-9] ++
      sweep (-0.9) 0.37 30 ++ bits WorstCases.log1p)),
    calls "sinpi" (specials ++ piPoints ++ bits WorstCases.sinpi),
    calls "cospi" (specials ++ piPoints ++ bits WorstCases.cospi),
    calls "tanpi" (specials ++ piPoints ++ bits WorstCases.tanpi),
    calls "sinh" (specials ++ hyperbolicPoints ++ bits WorstCases.sinh),
    calls "cosh" (specials ++ hyperbolicPoints ++ bits WorstCases.cosh),
    calls "asinh" (specials ++ inversePoints ++ bits WorstCases.asinh),
    calls "acosh" (atLeastOne (specials ++ inversePoints ++ bits WorstCases.acosh)),
    calls "atanh" (unitRange (specials ++ inversePoints ++ bits WorstCases.atanh)),
    calls "erf" (specials ++ [0.84375, 1.25, 2.857, 6.0, 5.9] ++ sweep (-4.0) 0.27 30 ++
      bits WorstCases.erf),
    calls "j0" (specials ++ besselPoints ++ bits WorstCases.j0),
    calls "j1" (specials ++ besselPoints ++ bits WorstCases.j1),
    calls "y0" (nonnegative (specials ++ besselPoints ++ bits WorstCases.y0)),
    calls "y1" (nonnegative (specials ++ besselPoints ++ bits WorstCases.y1)),
    callsN "jn" orderPairs,
    callsN "yn" (orderPairs.filter fun (_, x) => !(x < 0)),
    "(list (exp2 0.5) (exp10 0.5) (expm1 1) (log2 3) (log10 2) (log1p 1) (sinpi 0.2) (cospi 0.2) (tanpi 0.2) (sinh 1) (cosh 1) (tanh 1) (asinh 1) (acosh 2) (atanh 0.5) (erf 1) (j0 1) (j1 1) (y0 1) (y1 1) (jn 2 1) (yn 2 1) (jn -1 1))"]

/-- Programs beyond the family's corpus that the case executable runs in the three modes and
compares with the reference semantics. -/
def programs : List String :=
  written.map (·.1) ++
  [calls "exp" (specials ++ expEdges ++ bits WorstCases.exp),
    calls "log" (nonnegative (specials ++ logEdges ++ bits WorstCases.log)),
    calls "sin" (specials ++ trigHard ++ bits WorstCases.sin),
    calls "cos" (specials ++ trigHard ++ bits WorstCases.cos),
    calls "tan" (specials ++ [0.6744, 0.7854, 1.5707963267948966, 3.141592653589793, 1e6, 1e22] ++
      bits WorstCases.tan),
    calls "asin" (unitRange (specials ++ [0.49, 0.5, 0.51, 0.975, 0.99999, -0.99999] ++
      bits WorstCases.asin)),
    calls "acos" (unitRange (specials ++ [0.49, 0.5, 0.51, 0.975, 0.99999, -0.99999] ++
      bits WorstCases.acos)),
    calls "atan" (specials ++ [0.4375, 0.6875, 1.1875, 2.4375, 1e17] ++ bits WorstCases.atan),
    calls2 "atan" (pairs [0.0, -0.0, 1.0, -1.0, 3.5, inf, -inf, nan]
      [0.0, -0.0, 1.0, -1.0, 0.25, inf, -inf, nan] ++ bitPairs WorstCases.atan2),
    calls2 "expt" (realPowers (pairs [0.0, -0.0, 0.5, -0.5, 1.0, -1.0, 2.0, -2.0, 1e300, inf, -inf,
      nan] [0.0, -0.0, 0.5, 1.0, -1.0, 2.0, 3.0, -3.0, 1e10, 0.3333333333333333, inf, -inf, nan] ++
      bitPairs WorstCases.pow)),
    calls "sqrt" (nonnegative (specials ++ [3.0, 1e-310, 1.7976931348623157e308])),
    calls "exact->inexact" [0.0, -0.0, 1.5, inf, nan],
    "(list (exp 1) (log 10) (sin 1) (cos 1) (tan 1) (asin 1) (acos 0) (atan 1) (atan 1 2) (sqrt 2) (expt 2 0.5) (expt 2.5 2))",
    "(list 1e23 8.41e21 5e-324 2.2250738585072014e-308 2.225073858507201e-308 0.1 0.2 0.3 1e-5 123e18 9.999999999999999e22)",
    "(list -1.5 #i-0 #d1.25 #i#d2 12#.#e-1 1.2345678901234567890123456789e3 .000123 4.35 -4.35e-5)",
    "(list (+ 1.0 1152921504606846975) (- 1.0 -1152921504606846976) (* 1152921504606846975 2.0) (/ 1 3.0) (max 1 2 3.5 -1) (min 1 2 3.5 -1))",
    "(list (exact->inexact 1152921504606846975) (exact->inexact -1152921504606846976) (exact->inexact 12345678901234567))",
    "(vector 1.5 '(2.5 . 3.5) -0.0)",
    "'(1.5 +inf.0 #(-inf.0 +nan.0))"] ++ extras

/-- Programs whose outcomes depend on the arena, the output buffer, or the fuel, with the export's
arguments, `cap`, `outCap`, and `fuel`, and the expected bytes: a loop that allocates a flonum at
each pass runs out of a small arena, and finishes in a large one; a written value that does not fit
the output buffer gives the outcome *output limit*.  The written forms of `written` follow, with
the arguments of the corpus's runs. -/
def resourceCases : List (String × UInt64 × UInt64 × UInt64 × List UInt8) :=
  List.append [("(letrec ((f (lambda (x n) (if (= n 0) x (f (+ x 1.0) (- n 1)))))) (f 0.0 100000))", 4096,
      64, 100000000, [5]),
    ("(letrec ((f (lambda (x n) (if (= n 0) x (f (+ x 1.0) (- n 1)))))) (f 0.0 100000))",
      16777216, 64, 100000000, 0 :: bytes "100000.0"),
    ("0.30000000000000004", 4096, 8, 100000, [7]),
    ("(exp 1)", 4096, 64, 100000, 0 :: bytes "2.718281828459045")]
    (written.map fun (src, text) => (src, 65536, 65536, 10000000, 0 :: bytes text))

end TestSupport.Scheme.Cases.Flonum
