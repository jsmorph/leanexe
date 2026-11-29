module

public import Demos.Scheme.Machine.Numeric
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

/-! The family of binary64 floating point (track C), which `primArity` and `applyPrim` reach for
the codes from `P_FLONUM` below `P_PORTS`, and the numeric procedures of §6.5.5 on inexact
arguments, which `numeric` reaches from the evaluator.  Its namespace is `Flonum`, which leaves the
name `Float` to Lean's type.

A flonum is an immutable object of kind `K_FLONUM` whose field `a` holds the bits of a binary64
value, and each inexact result is a fresh flonum.  The functions follow
`Demos.Scheme.Semantics.Binary64.eval` and `Demos.Scheme.Semantics.Flonum.result`: the comparisons
are exact, `+`, `*`, `max`, and `min` combine the arguments' binary64 values from the first to the
last, and `quotient`, `remainder`, `modulo`, `gcd`, and `lcm` compute exactly on integers.  `exp`,
`log`, `sin`, `cos`, `tan`, and `expt` of inexact arguments, and the extras `exp2`, `exp10`,
`log2`, `sinh`, `cosh`, `asinh`, `acosh`, `erf`, `j0`, `j1`, `y0`, `y1`, `jn`, and `yn`, read the
tables of the library's functions, which the export passes to `step`, so `applyFlonum` sets the
phase `FLOCALL`, whose step `callStep` calls the library's function with the tables. -/

namespace Demos.Scheme.Machine.Flonum

open Demos.Scheme.Machine
open Library.Numerics.Float64

/-- The phase of a call of a library function that reads tables, whose code is in `aux`. -/
def FLOCALL : UInt64 := 40

@[inline] def isFlo (heap : Array Slot) (v : UInt64) : Bool := isKind heap v K_FLONUM

@[inline] def isNum (heap : Array Slot) (v : UInt64) : Bool := isFix v || isFlo heap v

/-- The binary64 value of a number: a fixnum's integer rounded to nearest, or a flonum's value. -/
@[inline] def valueOf (heap : Array Slot) (v : UInt64) : Float :=
  if isFix v then (fixVal v).toFloat else Float.ofBits (fa heap v)

/-- `eqv?` of two values (§6.2): the same word, or two flonums with the same bits or two NaNs,
so that `-0.0` and `0.0` differ and no NaN's bits are observable. -/
def eqvWord (heap : Array Slot) (a b : UInt64) : Bool :=
  a == b || (isFlo heap a && isFlo heap b &&
    (fa heap a == fa heap b || (nanBits (fa heap a) && nanBits (fa heap b))))

/-- The machine with a fresh flonum holding `x` in `val`, returned to the frame on top. -/
def boxRet (m : Machine) (x : Float) : Machine :=
  let m := allocSlot m (mkKind K_FLONUM 0 0) x.toBits 0 0 0
  { m with mode := RETURN }

/-- The machine with `v` returned to the frame on top. -/
@[inline] def ret (m : Machine) (v : UInt64) : Machine := { m with val := v, mode := RETURN }

/-! ## Comparisons and integers -/

/-- The exact comparison of an integer with a binary64 value: 0 when the integer is below, 1
when equal, 2 when above, and 3 for a NaN. -/
def cmpFixFlo (n : Int64) (x : Float) : UInt64 :=
  if nanBits x.toBits then 3
  else if x ≥ Float.ofBits 0x43E0000000000000 then 0
  else if x < Float.ofBits 0xC3E0000000000000 then 2
  else
    let t := x.toInt64
    if n < t then 0
    else if n > t then 2
    else
      let f := x - t.toFloat
      if f > 0.0 then 0 else if f < 0.0 then 2 else 1

@[inline] def flipCmp (c : UInt64) : UInt64 := if c == 0 then 2 else if c == 2 then 0 else c

/-- The exact comparison of two numbers, coded as `cmpFixFlo` codes it. -/
def cmpWords (heap : Array Slot) (a b : UInt64) : UInt64 :=
  if isFix a && isFix b then
    let x := fixVal a
    let y := fixVal b
    if x < y then 0 else if x == y then 1 else 2
  else if isFix a then cmpFixFlo (fixVal a) (Float.ofBits (fa heap b))
  else if isFix b then flipCmp (cmpFixFlo (fixVal b) (Float.ofBits (fa heap a)))
  else
    let x := Float.ofBits (fa heap a)
    let y := Float.ofBits (fa heap b)
    if x < y then 0 else if x == y then 1 else if x > y then 2 else 3

/-- Whether the chained comparison `op` holds over the arguments, read from the list whose last
argument is first. -/
def chainCmp (heap : Array Slot) (l op : UInt64) : Bool :=
  (LeanExe.repeatWhile 16777216 (l, true)
    (fun s => s.2 && isPair heap s.1 && isPair heap (fb heap s.1))
    fun s =>
      let c := cmpWords heap (fa heap (fb heap s.1)) (fa heap s.1)
      let ok := if op == N_EQ then c == 1 else if op == N_LT then c == 0
        else if op == N_GT then c == 2 else if op == N_LE then c == 0 || c == 1
        else c == 2 || c == 1
      (fb heap s.1, ok)).2

/-- The bits of the integral value that the rounding `op`, `N_FLOOR`, `N_CEILING`, `N_TRUNCATE`,
or `N_ROUND`, gives the value with the bits `b`, with the sign of `b` on a zero result, as
`Demos.Scheme.Semantics.Binary64.roundIntegral` gives it.  A value with an exponent field of 1075
or more is integral, and infinities and NaNs are their own results. -/
def roundBits (op b : UInt64) : UInt64 :=
  let ex := (b >>> 52) &&& 0x7FF
  if ex == 0x7FF || ex ≥ 1075 then b
  else
    let frac := b &&& 0xFFFFFFFFFFFFF
    let mant := if ex == 0 then frac else frac ||| 0x10000000000000
    let k := if ex == 0 then 1074 else 1075 - ex
    let neg := b >>> 63 == 1
    let q : UInt64 := if k ≥ 64 then 0 else mant >>> k
    let r := if k ≥ 64 then mant else mant &&& ((1 <<< k) - 1)
    let half : UInt64 := if k ≥ 64 then 0 else 1 <<< (k - 1)
    let up := if op == N_FLOOR then neg && r != 0
      else if op == N_CEILING then !neg && r != 0
      else if op == N_TRUNCATE then false
      else k < 64 && (r > half || (r == half && q &&& 1 == 1))
    let mag := if up then q + 1 else q
    mag.toFloat.toBits ||| (if neg then 0x8000000000000000 else 0)

/-- Whether the bits are those of a finite value with an integral value. -/
@[inline] def integralBits (b : UInt64) : Bool :=
  (b >>> 52) &&& 0x7FF != 0x7FF && roundBits N_TRUNCATE b == b

/-- The fixnum of an integer argument, exact or inexact, in the fixnum range: the status 0 and
the word, or the status of a wrong type or of the range. -/
def exactOf (heap : Array Slot) (v : UInt64) : UInt64 × UInt64 :=
  if isFix v then (0, v)
  else
    let b := fa heap v
    let x := Float.ofBits b
    if !integralBits b then (S_ERROR + M_TYPE, 0)
    else if x ≥ Float.ofBits 0x43B0000000000000 || x < Float.ofBits 0xC3B0000000000000 then
      (S_RESTRICTION + M_RANGE, 0)
    else (0, mkFix x.toInt64)

/-- Whether an inexact integer is odd: its magnitude is below `2^53`, and its integer is odd. -/
def oddBits (b : UInt64) : Bool :=
  let x := Float.ofBits b
  x.abs < Float.ofBits 0x4340000000000000 && x.toInt64 % 2 != 0

/-- `quotient`, `remainder`, `modulo`, `gcd`, or `lcm` of integer arguments, exact or inexact,
computed exactly as `Numeric.compute` computes them: the status 0 and the fixnum of the result, or
an outcome's status. -/
def exactOp (heap : Array Slot) (l op : UInt64) : UInt64 × UInt64 :=
  let bad := LeanExe.repeatWhile 16777216 (l, (0 : UInt64)) (fun s => s.2 == 0 && isPair heap s.1)
    fun s => (fb heap s.1, (exactOf heap (fa heap s.1)).1)
  let rest := if isPair heap l then fb heap l else NILV
  let a := if isPair heap l then fixVal (exactOf heap (fa heap l)).2 else 0
  let b := if isPair heap rest then fixVal (exactOf heap (fa heap rest)).2 else 0
  if bad.2 != 0 then (bad.2, 0)
  else if op == N_QUOTIENT || op == N_REMAINDER || op == N_MODULO then
    if a == 0 then (S_ERROR + M_DIVZERO, 0)
    else if op == N_QUOTIENT then Numeric.ofInt (b / a)
    else if op == N_REMAINDER then Numeric.ofInt (b % a)
    else
      let r := b % a
      Numeric.ofInt (if r != 0 && (r < 0) != (a < 0) then r + a else r)
  else if op == N_GCD then
    let g := LeanExe.repeatWhile 16777216 (l, (0 : UInt64)) (fun s => isPair heap s.1)
      (fun s =>
        (fb heap s.1, Numeric.gcdWord s.2 (Numeric.mag (fixVal (exactOf heap (fa heap s.1)).2))))
      |>.2
    if g ≤ 1152921504606846975 then (0, mkFix g.toInt64) else (S_RESTRICTION + M_RANGE, 0)
  else
    let r := LeanExe.repeatWhile 16777216 (l, (1 : UInt64), false)
      (fun s => isPair heap s.1)
      (fun s =>
        let x := Numeric.mag (fixVal (exactOf heap (fa heap s.1)).2)
        if x == 0 || s.2.1 == 0 then (fb heap s.1, 0, s.2.2)
        else
          let q := s.2.1 / Numeric.gcdWord s.2.1 x
          if q > 1152921504606846975 / x then (fb heap s.1, s.2.1, true)
          else (fb heap s.1, q * x, s.2.2))
    if r.2.2 && r.2.1 != 0 then (S_RESTRICTION + M_RANGE, 0)
    else if r.2.1 ≤ 1152921504606846975 then (0, mkFix r.2.1.toInt64)
    else (S_RESTRICTION + M_RANGE, 0)

/-! ## Numeric procedures with inexact arguments -/

/-- Whether every element of a list is a number. -/
def allNums (heap : Array Slot) (l : UInt64) : Bool :=
  LeanExe.repeatWhile 16777216 l (fun l => isPair heap l && isNum heap (fa heap l))
    (fun l => fb heap l) == NILV

/-- Whether some element of a list is a flonum. -/
def anyFlo (heap : Array Slot) (l : UInt64) : Bool :=
  isPair heap (LeanExe.repeatWhile 16777216 l (fun l => isPair heap l && !isFlo heap (fa heap l))
    (fun l => fb heap l))

/-- The element at position `i` of a list. -/
@[inline] def elemAt (heap : Array Slot) (l i : UInt64) : UInt64 :=
  fa heap (LeanExe.repeatWhile i l (fun _ => true) fun c => fb heap c)

/-- The binary64 values of the `n` arguments, read from the list whose last argument is first,
combined from the first argument to the last by `max`, `min`, `+`, or `*` as `op` names. -/
def foldArgs (heap : Array Slot) (l n op : UInt64) : Float :=
  LeanExe.loop (n - 1) (valueOf heap (elemAt heap l (n - 1))) fun i acc =>
    let v := valueOf heap (elemAt heap l (n - 2 - i))
    if op == N_MAX then max acc v else if op == N_MIN then min acc v
    else if op == N_ADD then acc + v else acc * v

/-- The numeric procedure `op` on arguments of which at least one is a flonum, with the result in
`val`, as `Demos.Scheme.Semantics.Binary64.eval` gives it, or the outcome. -/
def inexact (m : Machine) (op : UInt64) : Machine :=
  let h := m.heap
  let args := m.args
  let n := m.nargs
  let x := if isPair h args then fa h args else NILV
  let rest := if isPair h args then fb h args else NILV
  let y := if isPair h rest then fa h rest else NILV
  let bx := if isFlo h x then fa h x else 0
  if op ≤ N_ISINTEGER then
    let v := if op == N_ISRATIONAL then (bx >>> 52) &&& 0x7FF != 0x7FF
      else if op == N_ISINTEGER then integralBits bx else true
    { m with val := boolV v }
  else if !allNums h args then fail m (S_ERROR + M_TYPE) 0
  else if op == N_ISEXACT then { m with val := FALSE }
  else if op == N_ISINEXACT then { m with val := TRUE }
  else if op ≤ N_GE then
    let v := chainCmp h args op
    { m with val := boolV v }
  else if op ≤ N_ISNEGATIVE then
    let c := cmpWords h x (mkFix 0)
    let v := if op == N_ISZERO then c == 1 else if op == N_ISPOSITIVE then c == 2 else c == 0
    { m with val := boolV v }
  else if op == N_ISODD || op == N_ISEVEN then
    if !integralBits bx then fail m (S_ERROR + M_TYPE) 0
    else
      let v := oddBits bx == (op == N_ISODD)
      { m with val := boolV v }
  else if op == N_MAX || op == N_MIN || op == N_ADD || op == N_MUL then
    let r := foldArgs h args n op
    boxRet m r
  else if op == N_SUB then
    let r := if n == 1 then -(valueOf h x) else valueOf h y - valueOf h x
    boxRet m r
  else if op == N_DIV then
    let r := if n == 1 then 1.0 / valueOf h x else valueOf h y / valueOf h x
    boxRet m r
  else if op == N_ABS then
    let r := (valueOf h x).abs
    boxRet m r
  else if op == N_QUOTIENT || op == N_REMAINDER || op == N_MODULO || op == N_GCD ||
      op == N_LCM then
    let r := exactOp h args op
    if r.1 != 0 then fail m r.1 0
    else
      let v := (fixVal r.2).toFloat
      boxRet m v
  else
    let r := Float.ofBits (roundBits op bx)
    boxRet m r

/-- The numeric procedure `op` on the machine's arguments: `Numeric.apply` when no argument is a
flonum, and otherwise `inexact`. -/
def numeric (m : Machine) (op : UInt64) : Machine :=
  if anyFlo m.heap m.args then inexact m op else Numeric.apply m op

/-! ## The family's procedures -/

/-- The integer square root of a word below `2^62`: the root of its binary64 value, corrected. -/
def isqrtWord (n : UInt64) : UInt64 :=
  let r := LeanExe.repeatWhile 4 n.toFloat.sqrt.toUInt64 (fun r => r * r > n) fun r => r - 1
  LeanExe.repeatWhile 4 r (fun r => (r + 1) * (r + 1) ≤ n) fun r => r + 1

/-- `(expt b e)` of exact integers, as `Demos.Scheme.Semantics.Flonum.exptInt` gives it: the
status 0 and the fixnum of the power, or an outcome's status. -/
def exptFix (b e : Int64) : UInt64 × UInt64 :=
  if e ≥ 0 then
    if b == 0 || b == 1 then (0, mkFix (if e == 0 then 1 else b))
    else if b == -1 then (0, mkFix (if e % 2 == 0 then 1 else -1))
    else if e ≥ 64 then (S_RESTRICTION + M_RANGE, 0)
    else
      let st := LeanExe.loop e.toUInt64 ((1 : Int64), false) fun _ s =>
        if s.2 || Numeric.mag s.1 > Numeric.LIMIT / Numeric.mag b then (s.1, true)
        else (s.1 * b, false)
      if st.2 || !Numeric.inRange st.1 then (S_RESTRICTION + M_RANGE, 0) else (0, mkFix st.1)
  else if b == 1 then (0, mkFix 1)
  else if b == -1 then (0, mkFix (if e % 2 == 0 then 1 else -1))
  else if b == 0 then (S_ERROR + M_DIVZERO, 0)
  else (S_RESTRICTION + M_NOTINT, 0)

/-- The least and the greatest number of arguments of the procedure `p`. -/
@[inline] def arity (p : UInt64) : UInt64 × UInt64 :=
  if p == F_ATAN then (1, 2) else if p == F_EXPT || p == F_JN || p == F_YN then (2, 2) else (1, 1)

/-- Whether the order of `jn` or `yn`, a fixnum, lies outside the range of C's `int`. -/
@[inline] def orderOutside (v : UInt64) : Bool :=
  fixVal v < -2147483648 || fixVal v > 2147483647

/-- The procedure `p` of the family on the arguments, as
`Demos.Scheme.Semantics.Flonum.result` gives it, or the phase `FLOCALL` for a library function
that reads tables.  An argument whose result is complex is the restriction for a number outside the
profile, and the order of `jn` and `yn`, the first argument `y`, an exact integer in the range of
C's `int`. -/
def applyFlonum (m : Machine) (p : UInt64) : Machine :=
  let h := m.heap
  let x := fa h m.args
  let rest := fb h m.args
  let y := if isPair h rest then fa h rest else NILV
  let bx := if isFlo h x then fa h x else 0
  let vx := valueOf h x
  let vy := valueOf h y
  if !isNum h x || (m.nargs == 2 && !isNum h y) then fail m (S_ERROR + M_TYPE) 0
  else if (p == F_JN || p == F_YN) && !isFix y then fail m (S_ERROR + M_TYPE) 0
  else if (p == F_JN || p == F_YN) && orderOutside y then fail m (S_RESTRICTION + M_RANGE) 0
  else if p == F_EXACTTOINEXACT then if isFix x then boxRet m vx else ret m x
  else if p == F_INEXACTTOEXACT then
    if isFix x then ret m x
    else if (bx >>> 52) &&& 0x7FF == 0x7FF then fail m (S_RESTRICTION + M_NUMBER) 0
    else if !integralBits bx then fail m (S_RESTRICTION + M_NOTINT) 0
    else
      let r := exactOf h x
      if r.1 != 0 then fail m r.1 0 else ret m r.2
  else if p == F_SQRT && vx < 0.0 then fail m (S_RESTRICTION + M_NUMBER) 0
  else if ((p == F_LOG || p == F_LOG2 || p == F_LOG10 || p == F_Y0 || p == F_Y1 || p == F_YN) &&
        vx < 0.0) || ((p == F_ASIN || p == F_ACOS || p == F_ATANH) && vx.abs > 1.0) ||
      (p == F_LOG1P && vx < -1.0) || (p == F_ACOSH && vx < 1.0) ||
      (p == F_EXPT && vy < 0.0 && !isFix x && !integralBits bx && !nanBits bx) then
    fail m (S_RESTRICTION + M_NUMBER) 0
  else if p == F_SQRT then
    if isFix x then
      let n := fixVal x
      let r := isqrtWord n.toUInt64
      if r * r == n.toUInt64 then ret m (mkFix r.toInt64)
      else boxRet m vx.sqrt
    else boxRet m vx.sqrt
  else if p == F_EXPT && isFix x && isFix y then
    let r := exptFix (fixVal y) (fixVal x)
    if r.1 != 0 then fail m r.1 0 else ret m r.2
  else if p == F_ASIN then boxRet m (Asin.asin vx)
  else if p == F_ACOS then boxRet m (Asin.acos vx)
  else if p == F_ATAN then
    let r := if m.nargs == 2 then Atan.atan2 vy vx else Atan.atan vx
    boxRet m r
  else if p == F_EXPM1 then boxRet m (Tanh.expm1 vx)
  else if p == F_TANH then boxRet m (Tanh.tanh vx)
  else if p == F_LOG10 then boxRet m (Log10.log10 vx)
  else if p == F_LOG1P then boxRet m (Log1p.log1p vx)
  else if p == F_SINPI then boxRet m (Sinpi.sinpi vx)
  else if p == F_COSPI then boxRet m (Sinpi.cospi vx)
  else if p == F_TANPI then boxRet m (Sinpi.tanpi vx)
  else if p == F_ATANH then boxRet m (Asinh.atanh vx)
  else { m with aux := p, mode := FLOCALL }

/-- One step of `FLOCALL`: the library function of the code in `aux` on the arguments, with the
library's tables, `expT` of the exponential, `logT` and `logT2` of the logarithm, `powT` of the
power function, `invPi` and `halfPi` of the reduction of sine, cosine, and tangent, `log2T` and
`log2T2` of the base-2 logarithm, and `j0T` and `j1T` of the Bessel functions.  The order of `jn`
and `yn` is the word of the fixnum `y`, whose low 32 bits the library reads. -/
def callStep (expT logT logT2 powT invPi halfPi log2T log2T2 j0T j1T : Array UInt64)
    (m : Machine) : Machine :=
  let h := m.heap
  let p := m.aux
  let x := valueOf h (fa h m.args)
  let rest := fb h m.args
  let y := if isPair h rest then valueOf h (fa h rest) else 0.0
  let n := if isPair h rest then (fixVal (fa h rest)).toUInt64 else 0
  let r := if p == F_EXP then Exp.expWith expT x
    else if p == F_LOG then Log.logWith logT logT2 x
    else if p == F_SIN then Trig.sinWith invPi halfPi x
    else if p == F_COS then Trig.cosWith invPi halfPi x
    else if p == F_TAN then Tan.tanWith invPi halfPi x
    else if p == F_EXPT then Pow.powWith powT expT y x
    else if p == F_EXP2 then Exp2.exp2With expT x
    else if p == F_EXP10 then Exp2.exp10With expT x
    else if p == F_LOG2 then Log2.log2With log2T log2T2 x
    else if p == F_SINH then Sinh.sinhWith expT x
    else if p == F_COSH then Sinh.coshWith expT x
    else if p == F_ASINH then Asinh.asinhWith logT logT2 x
    else if p == F_ACOSH then Asinh.acoshWith logT logT2 x
    else if p == F_ERF then Erf.erfWith expT x
    else if p == F_J0 then Bessel.j0With invPi halfPi j0T x
    else if p == F_J1 then Bessel.j1With invPi halfPi j1T x
    else if p == F_Y0 then Bessel.y0With invPi halfPi logT logT2 j0T x
    else if p == F_Y1 then Bessel.y1With invPi halfPi logT logT2 j1T x
    else if p == F_JN then Bessel.jnWith invPi halfPi logT logT2 j0T j1T n x
    else Bessel.ynWith invPi halfPi logT logT2 j0T j1T n x
  boxRet m r

/-- The application of the procedure `p` to the arguments in `m.args`, a list whose last argument
is first, with `m.nargs` elements, a number that meets the procedure's arity. -/
@[inline] def apply (m : Machine) (p : UInt64) : Machine := applyFlonum m p

end Demos.Scheme.Machine.Flonum
