module

public import Demos.Scheme.Semantics.Value
public import Library.Numerics.Float64.Exp.Program
public import Library.Numerics.Float64.Log.Program
public import Library.Numerics.Float64.Trig.Program
public import Library.Numerics.Float64.Tan.Program
public import Library.Numerics.Float64.Asin.Program
public import Library.Numerics.Float64.Atan.Program
public import Library.Numerics.Float64.Pow.Program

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
for a number outside the profile: a negative argument of `sqrt` and `log`, an argument of `asin` or
`acos` beyond 1 in magnitude, and a negative base of `expt` with an exponent that is no integer and
no NaN. -/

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
  | _, _ => wrong

/-- A call of the procedure `op` whose arguments meet its arity, with the continuation `k`. -/
def apply (P : Profile) (op : Op) (args : List Val) (k : List Frame) (s : State) : Config :=
  match result P op args with
  | .ok v => .ret v k s
  | .error f => .fault f

end Demos.Scheme.Semantics.Flonum
