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

end Library.Numerics.Interval
