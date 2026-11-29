module

public import Demos.Scheme.Semantics.Value
public import Library.Numerics.Float64.Exp.Program
public import Library.Numerics.Float64.Log.Program
public import Library.Numerics.Float64.Trig.Program
public import Library.Numerics.Float64.Tan.Program
public import Library.Numerics.Float64.Asin.Program
public import Library.Numerics.Float64.Atan.Program
public import Library.Numerics.Float64.Pow.Program
public import Library.Numerics.Float64.Exp2.Program
public import Library.Numerics.Float64.Tanh.Program
public import Library.Numerics.Float64.Log2.Program
public import Library.Numerics.Float64.Log10.Program
public import Library.Numerics.Float64.Log1p.Program
public import Library.Numerics.Float64.Sinpi.Program
public import Library.Numerics.Float64.Sinh.Program
public import Library.Numerics.Float64.Asinh.Program
public import Library.Numerics.Float64.Erf.Program
public import Library.Numerics.Float64.Bessel.Program

@[expose] public section

/-! The rules of the family `Demos.Scheme.Semantics.Flonum.Op`, the procedures of binary64
floating point, which `Demos.Scheme.Semantics.applyPrim` reaches.  The family's operations,
arities, and names are in `Demos/Scheme/Semantics/Syntax.lean`.

Each elementary function converts its arguments to binary64 values, an exact integer by
`Binary64.ofInt`, and returns the value of the library's Lean function, so the library's accuracy
theorem for that function applies to the result: `Library.Numerics.Float64.Exp.exp`,
`Log.log`, `Trig.sin`, `Trig.cos`, `Tan.tan`, `Asin.asin`, `Asin.acos`, `Atan.atan`,
`Atan.atan2`, `Pow.pow`, and `Float.sqrt`, the operation `f64.sqrt`.  The power function is
named in full, since `Pow.pow` alone names the method of Lean's class `Pow`, which is the C
library's `pow` on `Float`.  `sqrt` of an exact nonnegative integer that is a square and `expt`
of exact integers return exact results, as [the profile](../profile.md) states.  An argument whose
result is complex, which the library's functions return as a NaN, is the implementation restriction
for a number outside the profile: a negative argument of `sqrt`, `log`, `log2`, `log10`, `y0`,
`y1`, and `yn`, an argument of `log1p` below -1, of `acosh` below 1, and of `asin`, `acos`, and
`atanh` beyond 1 in magnitude, and a negative base of `expt` with an exponent that is no integer and
no NaN.

The extras are 22 of the library's functions of §6 of leanexe's index, under their library names:
`erfc`, `tgamma`, `lgamma`, and `lgammaR` are left out, since their helpers share the last
components of their names with each other's and with `Bessel`'s, which one compile of the machine
cannot list.  Each extra is the library's function of that name, for those that read tables the
wrapper that passes them: `Exp2.exp2`, `Exp2.exp10`, `Tanh.expm1`,
`Log2.log2`, `Log10.log10`, `Log1p.log1p`, `Sinpi.sinpi`, `Sinpi.cospi`, `Sinpi.tanpi`,
`Sinh.sinh`, `Sinh.cosh`, `Tanh.tanh`, `Asinh.asinh`, `Asinh.acosh`, `Asinh.atanh`, `Erf.erf`,
and `Bessel.j0`, `Bessel.j1`, `Bessel.y0`, `Bessel.y1`, `Bessel.jn`, and `Bessel.yn`.  The order of
`jn` and `yn`, their first argument, is an exact integer in the range of C's `int`, which the
library reads from the low 32 bits of a word; an inexact order is the wrong type, and an order
outside the range the restriction for the range. -/

namespace Demos.Scheme.Semantics.Flonum

open Numeric Binary64
open Library.Numerics.Float64

/-- The integer square root of `n`: the greatest `r` with `r * r ≤ n`, for `n < 2^128`, by
bisection of the interval from `lo` to `hi` with `lo * lo ≤ n < hi * hi`. -/
def isqrtAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, lo, _ => lo
  | fuel + 1, n, lo, hi =>
    if hi ≤ lo + 1 then lo
    else
      let mid := (lo + hi) / 2
      if mid * mid ≤ n then isqrtAux fuel n mid hi else isqrtAux fuel n lo mid

def isqrt (n : Nat) : Nat := isqrtAux 130 n 0 (n + 1)

/-- `(expt b e)` of exact integers: the exact power when the profile represents it, a division
by zero for a negative power of 0, and the restriction for a power that is no integer.  A base of
magnitude at least 2 with an exponent of at least 64 has a power of magnitude at least `2^64`,
which the fixnum profile does not represent, so that power is not computed. -/
def exptInt (P : Profile) (b e : Int) : Except Fault Val :=
  if 0 ≤ e then
    if b == 0 || b == 1 then .ok (.int (if e == 0 then 1 else b))
    else if b == -1 then .ok (.int (if e % 2 == 0 then 1 else -1))
    else if 64 ≤ e then .error (.restriction .range)
    else numResult P (b ^ e.toNat)
  else if b == 1 then .ok (.int 1)
  else if b == -1 then .ok (.int (if e % 2 == 0 then 1 else -1))
  else if b == 0 then .error (.error .divideByZero)
  else .error (.restriction .notInteger)

/-- The smallest and the greatest order of `jn` and `yn`, the range of C's `int`. -/
def orderLow : Int := -2147483648

def orderHigh : Int := 2147483647

/-- `jn` or `yn`, `f`, of the order `n` and the argument `x`: the restriction for an order outside
the range of C's `int`, and for `yn` a complex result, `real` false. -/
def besselN (f : UInt64 → Float → Float) (real : Float → Bool) (n : Int) (x : Binary64.Num) :
    Except Fault Val :=
  if n < orderLow || orderHigh < n then .error (.restriction .range)
  else if !real x.toFloat then .error (.restriction .number)
  else .ok (.flo (f n.toInt64.toUInt64 x.toFloat))

/-- The value of a procedure of the family on arguments that meet its arity. -/
def result (P : Profile) (op : Op) (args : List Val) : Except Fault Val :=
  let wrong : Except Fault Val := .error (.error .wrongType)
  let complex : Except Fault Val := .error (.restriction .number)
  let unaryIn (f : Float → Float) (real : Float → Bool) : Except Fault Val :=
    match args with
    | [a] =>
      match a.num? with
      | some n => if real n.toFloat then .ok (.flo (f n.toFloat)) else complex
      | none => wrong
    | _ => wrong
  let unary (f : Float → Float) : Except Fault Val := unaryIn f fun _ => true
  match op, args with
  | .exactToInexact, [.int n] => .ok (.flo (ofInt n))
  | .exactToInexact, [.flo x] => .ok (.flo x)
  | .inexactToExact, [.int n] => .ok (.int n)
  | .inexactToExact, [.flo x] =>
    if !x.isFinite then .error (.restriction .number)
    else if !isIntegral x then .error (.restriction .notInteger)
    else numResult P (intValue x)
  | .exp, _ => unary Exp.exp
  | .log, _ => unaryIn Log.log fun x => !(x < 0)
  | .sin, _ => unary Trig.sin
  | .cos, _ => unary Trig.cos
  | .tan, _ => unary Tan.tan
  | .asin, _ => unaryIn Asin.asin fun x => !(x.abs > 1)
  | .acos, _ => unaryIn Asin.acos fun x => !(x.abs > 1)
  | .atan, [_] => unary Atan.atan
  | .atan, [y, x] =>
    match y.num?, x.num? with
    | some y, some x => .ok (.flo (Atan.atan2 y.toFloat x.toFloat))
    | _, _ => wrong
  | .sqrt, [.int n] =>
    if n < 0 then .error (.restriction .number)
    else
      let r := isqrt n.toNat
      if r * r == n.toNat then .ok (.int (r : Int)) else .ok (.flo (ofInt n).sqrt)
  | .sqrt, [.flo x] => if x < 0 then complex else .ok (.flo x.sqrt)
  | .expt, [.int b, .int e] => exptInt P b e
  | .expt, [b, e] =>
    match b.num?, e.num? with
    | some b, some e =>
      if b.toFloat < 0 && !isIntegral e.toFloat && !e.toFloat.isNaN then complex
      else .ok (.flo (Library.Numerics.Float64.Pow.pow b.toFloat e.toFloat))
    | _, _ => wrong
  | .exp2, _ => unary Exp2.exp2
  | .exp10, _ => unary Exp2.exp10
  | .expm1, _ => unary Tanh.expm1
  | .log2, _ => unaryIn Log2.log2 fun x => !(x < 0)
  | .log10, _ => unaryIn Log10.log10 fun x => !(x < 0)
  | .log1p, _ => unaryIn Log1p.log1p fun x => !(x < -1)
  | .sinpi, _ => unary Sinpi.sinpi
  | .cospi, _ => unary Sinpi.cospi
  | .tanpi, _ => unary Sinpi.tanpi
  | .sinh, _ => unary Sinh.sinh
  | .cosh, _ => unary Sinh.cosh
  | .tanh, _ => unary Tanh.tanh
  | .asinh, _ => unary Asinh.asinh
  | .acosh, _ => unaryIn Asinh.acosh fun x => !(x < 1)
  | .atanh, _ => unaryIn Asinh.atanh fun x => !(x.abs > 1)
  | .erf, _ => unary Erf.erf
  | .j0, _ => unary Bessel.j0
  | .j1, _ => unary Bessel.j1
  | .y0, _ => unaryIn Bessel.y0 fun x => !(x < 0)
  | .y1, _ => unaryIn Bessel.y1 fun x => !(x < 0)
  | .jn, [.int n, x] =>
    match x.num? with
    | some x => besselN Bessel.jn (fun _ => true) n x
    | none => wrong
  | .yn, [.int n, x] =>
    match x.num? with
    | some x => besselN Bessel.yn (fun x => !(x < 0)) n x
    | none => wrong
  | _, _ => wrong

/-- A call of the procedure `op` whose arguments meet its arity, with the continuation `k`. -/
def apply (P : Profile) (op : Op) (args : List Val) (k : List Frame) (s : State) : Config :=
  match result P op args with
  | .ok v => .ret v k s
  | .error f => .fault f

end Demos.Scheme.Semantics.Flonum
