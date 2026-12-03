module

public import Library.Numerics.Interval.Functions
public import Library.Numerics.Float64.Exp.Program
public import Library.Numerics.Float64.Exp2.Program
public import Library.Numerics.Float64.Tanh.Program
public import Library.Numerics.Float64.Log1p.Program
public import Library.Numerics.Float64.Log2.Program
public import Library.Numerics.Float64.Log10.Program
public import Library.Numerics.Float64.Atan.Program
public import Library.Numerics.Float64.Asin.Program
public import Library.Numerics.Float64.Sinh.Program
public import Library.Numerics.Float64.Erf.Program
public import Library.Numerics.Float64.Erfc.Program
public import Library.Numerics.Float64.Pow.Program
public import Library.Numerics.Float64.Tan.Program

@[expose] public section

/-!
Interval versions of elementary functions and the set operations of IEEE Std 1788-2015, on the
intervals of `Library.Numerics.Interval`.  Status 0 marks an accepted interval, status 1 a
rejection, and status 2, which only `hull`, `intersection`, and `meet` produce or read, the empty
set.  Every other operation rejects an operand whose status is not 0, the empty set included.

A monotone function takes the library's binary64 value at each end of the operand and moves it
outward by one step more than the function's accuracy theorem allows: two steps for a value
within one step of the nearest-even rounding (`increasing` and `decreasing`), and four for
`sinh` and `tanh`, whose theorems allow three (`increasing4`).  A function with a restricted
domain rejects an operand that leaves it, as `logI` does.  A function that reads tables takes
them as parameters in its form `fIWith`, and `fI` applies it to the library's tables.
-/

namespace Library.Numerics.Interval

open Library.Numerics.Bounds Library.Numerics.Float64

/-! ### Set operations -/

/-- The empty set of reals. -/
abbrev empty : Interval := ⟨2, 0, 0⟩

/-- The interval hull of two intervals: the smallest interval that contains both, with the empty
set as the identity.  A rejected operand gives a rejection. -/
def hull (a b : Interval) : Interval :=
  if a.status == 0 && b.status == 0 then make (fmin a.lo b.lo) (fmax a.hi b.hi)
  else if a.status == 2 then b
  else if b.status == 2 then a
  else rejected

/-- The intersection of two intervals: the empty set when they share no point or one of them is
empty, and a rejection when one of them is rejected. -/
def intersection (a b : Interval) : Interval :=
  if a.status == 0 && b.status == 0 then
    let lo := fmax a.lo b.lo
    let hi := fmin a.hi b.hi
    if lo ≤ hi then ⟨0, lo, hi⟩ else empty
  else if (a.status == 0 || a.status == 2) && (b.status == 0 || b.status == 2) then empty
  else rejected

/-- The intersection of two enclosures of one quantity: a rejected enclosure gives no
information, so the result is the other operand. -/
def meet (a b : Interval) : Interval :=
  if a.status == 0 || a.status == 2 then
    if b.status == 0 || b.status == 2 then intersection a b else a
  else b

/-! ### Steps beyond two -/

/-- A value moved three steps up or down, when every step is finite. -/
def outward3 (up : Bool) (w : Float) : Checked :=
  let e := outward2 up w
  if e.status == 0 then endpoint up e.value else rejectedChecked

/-- The image of `a` under an increasing function from computed values `flo` and `fhi` within
three steps of the nearest-even rounding of the function's values at the ends. -/
def increasing4 (a : Interval) (flo fhi : Float) : Interval :=
  join (a.status == 0) (outward4 false flo) (outward4 true fhi)

/-! ### Monotone functions -/

def expIWith (tab : Array UInt64) (a : Interval) : Interval :=
  increasing a (Exp.expWith tab a.lo) (Exp.expWith tab a.hi)

def expI (a : Interval) : Interval := expIWith Exp.expTable a

def expm1I (a : Interval) : Interval := increasing a (Tanh.expm1 a.lo) (Tanh.expm1 a.hi)

def exp2IWith (tab : Array UInt64) (a : Interval) : Interval :=
  increasing a (Exp2.exp2With tab a.lo) (Exp2.exp2With tab a.hi)

def exp2I (a : Interval) : Interval := exp2IWith Exp.expTable a

def exp10IWith (tab : Array UInt64) (a : Interval) : Interval :=
  increasing a (Exp2.exp10With tab a.lo) (Exp2.exp10With tab a.hi)

def exp10I (a : Interval) : Interval := exp10IWith Exp.expTable a

/-- `log (1 + x)` on an interval above -1. -/
def log1pI (a : Interval) : Interval :=
  if -1.0 < a.lo then increasing a (Log1p.log1p a.lo) (Log1p.log1p a.hi) else rejected

/-- The base-2 logarithm on an interval above 0. -/
def log2IWith (tab tab2 : Array UInt64) (a : Interval) : Interval :=
  if 0 < a.lo then increasing a (Log2.log2With tab tab2 a.lo) (Log2.log2With tab tab2 a.hi)
  else rejected

def log2I (a : Interval) : Interval := log2IWith Log2.log2Table Log2.log2Table2 a

/-- The base-10 logarithm on an interval above 0. -/
def log10I (a : Interval) : Interval :=
  if 0 < a.lo then increasing a (Log10.log10 a.lo) (Log10.log10 a.hi) else rejected

def atanI (a : Interval) : Interval := increasing a (Atan.atan a.lo) (Atan.atan a.hi)

/-- The arcsine on an interval within `[-1, 1]`. -/
def asinI (a : Interval) : Interval :=
  if -1.0 ≤ a.lo && a.hi ≤ 1.0 then increasing a (Asin.asin a.lo) (Asin.asin a.hi)
  else rejected

/-- The arccosine on an interval within `[-1, 1]`. -/
def acosI (a : Interval) : Interval :=
  if -1.0 ≤ a.lo && a.hi ≤ 1.0 then decreasing a (Asin.acos a.lo) (Asin.acos a.hi)
  else rejected

def sinhIWith (tab : Array UInt64) (a : Interval) : Interval :=
  increasing4 a (Sinh.sinhWith tab a.lo) (Sinh.sinhWith tab a.hi)

def sinhI (a : Interval) : Interval := sinhIWith Exp.expTable a

def tanhI (a : Interval) : Interval := increasing4 a (Tanh.tanh a.lo) (Tanh.tanh a.hi)

def erfIWith (tab : Array UInt64) (a : Interval) : Interval :=
  increasing a (Erf.erfWith tab a.lo) (Erf.erfWith tab a.hi)

def erfI (a : Interval) : Interval := erfIWith Exp.expTable a

def erfcIWith (fastT accT cexpT asymT asymAccT expAccT excT : Array UInt64) (a : Interval) :
    Interval :=
  decreasing a (Erfc.erfcWith fastT accT cexpT asymT asymAccT expAccT excT a.lo)
    (Erfc.erfcWith fastT accT cexpT asymT asymAccT expAccT excT a.hi)

def erfcI (a : Interval) : Interval :=
  erfcIWith Erfc.fastTable Erfc.accTable Erfc.expTable Erfc.asymTable Erfc.asymAccTable
    Erfc.expAccTable Erfc.excTable a

/-! ### Functions split at zero -/

/-- `cosh x = cosh |x|`, and `cosh` increases on `[0, ∞)`. -/
def coshIWith (tab : Array UInt64) (a : Interval) : Interval :=
  let b := abs a
  increasing b (Sinh.coshWith tab b.lo) (Sinh.coshWith tab b.hi)

def coshI (a : Interval) : Interval := coshIWith Exp.expTable a

/-- The integer power `x ^ n` for `|n| ≤ 2 ^ 53`, whose float `n.toFloat` is exact: `1` for
`n = 0`; for even `n`, the power of `|x|`, which increases on `[0, ∞)` for `n > 0` and decreases
on `(0, ∞)` for `n < 0`; for odd `n > 0`, a function increasing on every real; and for odd
`n < 0`, a function decreasing on `(-∞, 0)` and on `(0, ∞)`.  A negative `n` rejects an operand
that holds 0, and a larger `|n|` is rejected. -/
def pownSmall (logTab expTab : Array UInt64) (a : Interval) (n : Int64) : Interval :=
  if a.status == 0 && -9007199254740992 ≤ n && n ≤ 9007199254740992 then
    let y := n.toFloat
    if n == 0 then ⟨0, 1.0, 1.0⟩
    else if (n.toUInt64 &&& 1) == 0 then
      let b := abs a
      if 0 < n then
        increasing b (Pow.powWith logTab expTab b.lo y) (Pow.powWith logTab expTab b.hi y)
      else if 0 < b.lo then
        decreasing b (Pow.powWith logTab expTab b.lo y) (Pow.powWith logTab expTab b.hi y)
      else rejected
    else if 0 < n then
      increasing a (Pow.powWith logTab expTab a.lo y) (Pow.powWith logTab expTab a.hi y)
    else if 0 < a.lo || a.hi < 0 then
      decreasing a (Pow.powWith logTab expTab a.lo y) (Pow.powWith logTab expTab a.hi y)
    else rejected
  else rejected

/-- The 2048th powers of the points of an interval, by eleven interval squarings. -/
def sq2048 (a : Interval) : Interval := sq (sq (sq (sq (sq (sq (sq (sq (sq (sq (sq a))))))))))

/-- The integer power `x ^ n` for every `Int64` exponent: `pownSmall` for `|n| ≤ 2 ^ 53`, and
otherwise `(x ^ k) ^ 2048 · x ^ l` with `k = n / 2048` and `l = n % 2048`, truncated, so that
`n = 2048 k + l` and `|k| ≤ 2 ^ 52`. -/
def pownIWith (logTab expTab : Array UInt64) (a : Interval) (n : Int64) : Interval :=
  if -9007199254740992 ≤ n && n ≤ 9007199254740992 then pownSmall logTab expTab a n
  else
    mul (sq2048 (pownSmall logTab expTab a (n / 2048))) (pownSmall logTab expTab a (n % 2048))

def pownI (a : Interval) (n : Int64) : Interval := pownIWith Pow.powLogTable Exp.expTable a n

/-- The real power `x ^ y` on a box of bases at or above 0 and exponents, for bases above 0 or
exponents above 0: the smallest and the largest of the values at the four corners, each moved two
steps outward, since the power is monotone in each argument. -/
def powIWith (logTab expTab : Array UInt64) (a b : Interval) : Interval :=
  if 0 < a.lo || (0 ≤ a.lo && 0 < b.lo) then
    let p1 := Pow.powWith logTab expTab a.lo b.lo
    let p2 := Pow.powWith logTab expTab a.lo b.hi
    let p3 := Pow.powWith logTab expTab a.hi b.lo
    let p4 := Pow.powWith logTab expTab a.hi b.hi
    join (a.status == 0 && b.status == 0)
      (extreme false (outward2 false p1) (outward2 false p2) (outward2 false p3)
        (outward2 false p4))
      (extreme true (outward2 true p1) (outward2 true p2) (outward2 true p3) (outward2 true p4))
  else rejected

def powI (a b : Interval) : Interval := powIWith Pow.powLogTable Exp.expTable a b

/-! ### Tangent -/

/-- The tangent on an interval that holds no pole `π/2 + kπ`, where it increases.  With `w` an
upper bound of the width, the operand holds no pole when `w ≤ 1.5` and the result's ends are in
order, since a pole within 1.5 of both ends makes the tangent at least `0.07` at the lower end and
at most `-0.07` at the upper end; when it lies within `[-c, c]` for the double `c` below `π/2`;
or when `w` is at most the double below `π` and the upper bound of the tangent at the lower end
lies at or below the lower bound at the upper end, since the tangent increases between poles and
has period `π`.  Any other operand is rejected. -/
def tanIWith (inv half : Array UInt64) (a : Interval) : Interval :=
  let tl := Tan.tanWith inv half a.lo
  let th := Tan.tanWith inv half a.hi
  let r := increasing a tl th
  let w := outSub true a.hi a.lo
  let ul := outward2 true tl
  let lh := outward2 false th
  if r.status == 0 && w.status == 0 then
    if w.value ≤ 1.5 && r.lo ≤ r.hi then r
    else if -Float.ofBits 0x3FF921FB54442D18 ≤ a.lo && a.hi ≤ Float.ofBits 0x3FF921FB54442D18 then r
    else if w.value ≤ Float.ofBits 0x400921FB54442D18 && ul.status == 0 && lh.status == 0 &&
        ul.value ≤ lh.value then r
    else rejected
  else rejected

def tanI (a : Interval) : Interval := tanIWith Trig.invPi Trig.halfPi a

/-! ### Two arguments -/

/-- `atan2 y x`, the angle of the point `(x, y)` in `(-π, π]`, on a box that meets neither the
origin nor the negative x-axis, where the angle is undefined or jumps by `2π`.  Each case of the
box's position fixes the corners at which the angle takes its least and greatest values: right of
the y-axis the angle increases with `y` and, for fixed `y`, decreases with `x` above the x-axis and
increases below it; above the x-axis it decreases with `x`; below it it increases with `x`.  The
library's `atan2` at those corners is within two steps of the nearest-even rounding, so each moves
three steps outward. -/
def atan2I (y x : Interval) : Interval :=
  if y.status == 0 && x.status == 0 then
    if 0 < x.lo then
      let xl := if 0 ≤ y.lo then x.hi else x.lo
      let xh := if 0 ≤ y.hi then x.lo else x.hi
      join true (outward3 false (Atan.atan2 y.lo xl)) (outward3 true (Atan.atan2 y.hi xh))
    else if 0 < y.lo then
      let yl := if 0 ≤ x.hi then y.lo else y.hi
      join true (outward3 false (Atan.atan2 yl x.hi)) (outward3 true (Atan.atan2 y.lo x.lo))
    else if y.hi < 0 then
      let yh := if 0 ≤ x.hi then y.hi else y.lo
      join true (outward3 false (Atan.atan2 y.hi x.lo)) (outward3 true (Atan.atan2 yh x.hi))
    else rejected
  else rejected

/-- `√(x² + y²)` from the squares of the absolute values, clamped at 0 before the square root,
since outward rounding moves a square of 0 below 0. -/
def hypotCore (a b : Interval) : Interval :=
  let q := add (sq a) (sq b)
  sqrt (clamp q 0 q.hi)

/-- The point interval of `2 ^ 600`. -/
abbrev scaleUp : Interval := ⟨0, Float.ofBits 0x6570000000000000, Float.ofBits 0x6570000000000000⟩

/-- The point interval of `2 ^ -600`. -/
abbrev scaleDown : Interval :=
  ⟨0, Float.ofBits 0x1A70000000000000, Float.ofBits 0x1A70000000000000⟩

/-- `√(x² + y²)`.  When the larger magnitude of the operands exceeds `2 ^ 500`, the operands are
scaled by `2 ^ -600` and the result by `2 ^ 600`, so that the squares do not overflow, and when it
lies below `2 ^ -500`, the operands are scaled by `2 ^ 600` and the result by `2 ^ -600`, so that
the squares do not underflow to 0. -/
def hypotI (a b : Interval) : Interval :=
  let m := fmax (abs a).hi (abs b).hi
  if m ≤ Float.ofBits 0x5F30000000000000 then
    if Float.ofBits 0x20B0000000000000 ≤ m then hypotCore a b
    else mul (hypotCore (mul a scaleUp) (mul b scaleUp)) scaleDown
  else mul (hypotCore (mul a scaleDown) (mul b scaleDown)) scaleUp

end Library.Numerics.Interval
