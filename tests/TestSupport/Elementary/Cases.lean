module

public import Library.Numerics.Interval.Elementary.Program
public import TestSupport.Host

@[expose] public section

/-! The cases of the module `libelementary`: each line calls an export of
`Library.Numerics.Interval.Elementary.compiled` with intervals as `status lo hi` words, and the
expected result is native Lean's.  The operands hold points, wide intervals, the ends of each
domain and intervals across them, intervals that hold the minima of `cosh` and of the even powers,
intervals next to and across the poles of `tan`, boxes in each quadrant and across each half-axis
for `atan2`, boxes that meet the negative x-axis or hold the origin, operands whose results
overflow, and empty, rejected, and disjoint operands of the set operations. -/

namespace TestSupport.Elementary.Cases

open TestSupport.Host Library.Numerics.Interval

def iv (lo hi : Float) : Interval := ⟨0, lo, hi⟩

def pt (x : Float) : Interval := ⟨0, x, x⟩

/-- The next double above `x` and below it, for finite `x`. -/
def up (x : Float) : Float := Float.ofBits (Library.Numerics.Bounds.nextUpBits x.toBits)
def down (x : Float) : Float := Float.ofBits (Library.Numerics.Bounds.nextDownBits x.toBits)

def args (a : Interval) : List String := [u a.status, fl a.lo, fl a.hi]

def result (r : Interval) : String := s!"{r.status} {r.lo.toBits} {r.hi.toBits}"

def kind : String := "list:i64,f64,f64"

def one (name : String) (f : Interval → Interval) (xs : List Interval) : IO Unit :=
  for a in xs do
    line "libelementary" name kind (args a) (result (f a))

def two (name : String) (f : Interval → Interval → Interval) (xs : List (Interval × Interval)) :
    IO Unit :=
  for (a, b) in xs do
    line "libelementary" name kind (args a ++ args b) (result (f a b))

/-- Operands that every function receives: points, wide intervals, a rejected interval, the empty
set, and records with a nonfinite end or with `lo > hi`. -/
def common : List Interval :=
  [pt 0.0, pt (-0.0), pt 0.5, pt 1.0, pt (-1.0), pt 2.0, pt (-3.75), pt 10.0, pt 1e-300,
    pt 5e-324, pt 1e300, pt (-1e300), iv (-1.0) 2.0, iv (-10.0) 10.0, iv 0.1 0.2, iv 1e-10 1e10,
    iv (-1e300) 1e300, iv (-0.0) 0.0, iv 0.0 0.0, ⟨1, 0.0, 0.0⟩, ⟨2, 0.0, 0.0⟩, ⟨0, 1.0, inf⟩,
    ⟨0, nan, 1.0⟩, ⟨0, 2.0, 1.0⟩]

def expOps : List Interval :=
  [iv 700.0 709.7, iv 709.0 710.0, pt 709.782712893384, iv (-750.0) (-740.0), iv (-746.0) (-745.0),
    iv (-1.0) 1.0]

def expm1Ops : List Interval :=
  [iv (-40.0) (-30.0), iv 700.0 709.7, iv 709.0 710.0, iv (-1e-20) 1e-20, iv (-1.0) 1.0]

def exp2Ops : List Interval :=
  [iv 1023.0 1023.9, iv 1023.5 1024.0, iv 1024.0 1025.0, iv (-1080.0) (-1070.0), iv (-0.5) 0.5]

def exp10Ops : List Interval :=
  [iv 307.0 308.0, iv 308.0 308.25, iv 308.3 309.0, iv (-330.0) (-320.0), iv (-0.5) 0.5]

def log1pOps : List Interval :=
  [iv (-1.0) 0.0, iv (up (-1.0)) 0.0, iv (-0.99999) 1.0, iv (-2.0) 1.0, iv 0.0 1e300,
    iv (-1e-20) 1e-20, iv 1e300 1.7e308, pt (up (-1.0))]

def logOps : List Interval :=
  [iv 0.0 1.0, iv (-0.0) 1.0, iv 5e-324 1.0, iv (-1.0) 1.0, iv 1e-300 1e300, pt 1.0, pt 2.0,
    pt 10.0, iv 0.5 2.0, iv 1.0 1.7976931348623157e308, iv (down 1.0) (up 1.0)]

def atanOps : List Interval :=
  [iv 1e300 1.7976931348623157e308, iv (-1e20) 1e20, iv (-1e-300) 1e-300, iv 0.9 1.1]

def unitOps : List Interval :=
  [iv (-1.0) 1.0, iv (up (-1.0)) (down 1.0), iv (down (-1.0)) 0.0, iv 0.5 (up 1.0), iv 0.99 1.0,
    iv (-1.0) (-0.99), pt (-1.0), pt 1.0, iv (-1e-300) 1e-300, iv 2.0 3.0]

def hyperbolicOps : List Interval :=
  [iv (-700.0) 700.0, iv (-710.0) 710.0, iv 710.0 710.5, iv (-711.0) (-710.0), iv (-3.0) (-2.0),
    iv 2.0 3.0, iv (-1.0) 2.0, iv (-2.0) 1.0, iv (-20.0) 20.0, iv (-1e-300) 1e-300,
    iv (-710.0) 1.0, iv 22.0 30.0]

def erfOps : List Interval :=
  [iv (-6.0) 6.0, iv 26.0 28.0, iv 27.0 30.0, iv (-30.0) (-26.0), iv (-1e-300) 1e-300,
    iv 0.4 0.6]

def tanOps : List Interval :=
  [pt 1.5707963267948966, pt 1.5707963267948968, pt 1e20, pt 1e300, iv 1.5 1.6, iv 1.0 1.57,
    iv 1.0 1.5707963267948966, iv 1.5707963267948968 2.0, iv (-1.5) 1.5, iv 1.6 3.1,
    iv (-3.1) (-1.6), iv 0.0 3.14, iv 0.0 10.0, iv (-1.5707963267948966) 1.5707963267948966,
    iv 4.0 4.7, iv 4.0 4.75, iv 1e20 (up 1e20), iv (-0.1) 1.4, iv 1.6 4.6,
    iv (-1.5707963267948966) 1.5707963267948963, iv 1.5707963267948968 4.71238898038469,
    iv (-4.71238898038469) (-1.5707963267948968), iv (-1.5707963267948968) 1.0]

def pownOps : List Interval :=
  [iv (-2.0) 3.0, iv (-3.0) (-2.0), iv 2.0 3.0, iv 0.0 0.0, iv (-0.0) 0.0, iv 0.0 2.0,
    iv (-2.0) 0.0, iv (-1.0) 1.0, pt 1e200, iv 0.5 0.75, iv (-0.75) (-0.5), pt (-1.0),
    pt (up 1.0), pt (down (-1.0)), iv (down 1.0) (up 1.0), ⟨1, 0.0, 0.0⟩, ⟨2, 0.0, 0.0⟩]

def exponents : List Int64 :=
  [0, 1, 2, 3, 4, 5, -1, -2, -3, -4, 64, -64, 1075, 9007199254740992, -9007199254740992,
    9007199254740993, -9007199254740993, 9007199254742017, 4611686018427387904,
    -4611686018427387905, Int64.minValue, Int64.maxValue]

def powOps : List (Interval × Interval) :=
  [(iv 2.0 3.0, iv 1.0 2.0), (iv 0.5 2.0, iv (-1.0) 1.0), (iv 0.0 2.0, iv 0.5 1.0),
    (iv 0.0 2.0, iv 0.0 1.0), (iv (-0.0) 2.0, iv 0.5 1.0), (iv (-1.0) 2.0, iv 1.0 2.0),
    (pt 1e300, pt 2.0), (iv 0.25 0.5, iv (-3.0) (-2.0)), (pt 2.0, pt 0.5), (pt 0.0, pt 3.0),
    (iv 1.0 1.0, iv (-1e300) 1e300), (iv 0.5 4.0, iv 2.5 3.5), (iv 1e-300 1e-200, iv 0.5 0.5),
    (iv 2.0 3.0, ⟨1, 0.0, 0.0⟩), (⟨2, 0.0, 0.0⟩, iv 1.0 2.0), (iv 10.0 10.0, iv 300.0 310.0)]

def atan2Ops : List (Interval × Interval) :=
  [(iv 1.0 2.0, iv 1.0 2.0), (iv 1.0 2.0, iv (-2.0) (-1.0)), (iv (-2.0) (-1.0), iv (-2.0) (-1.0)),
    (iv (-2.0) (-1.0), iv 1.0 2.0), (iv (-1.0) 1.0, iv 1.0 2.0), (iv 1.0 2.0, iv (-1.0) 1.0),
    (iv (-2.0) (-1.0), iv (-1.0) 1.0), (iv (-1.0) 1.0, iv (-2.0) (-1.0)),
    (pt 0.0, iv (-2.0) (-1.0)), (pt (-0.0), pt (-1.0)), (iv (-1.0) 1.0, iv (-1.0) 1.0),
    (iv 0.0 1.0, iv 1.0 2.0),
    (pt 0.0, iv 1.0 2.0), (pt (-0.0), pt 1.0), (iv 1.0 2.0, pt 0.0), (iv (-2.0) (-1.0), pt 0.0),
    (iv (-1.0) (-0.0), iv 1.0 2.0), (iv 0.0 1.0, iv (-2.0) (-1.0)), (iv 0.0 1.0, iv 0.0 1.0),
    (pt 1e300, pt 1e-300), (pt (-1e300), pt 1e-300), (pt 1e-300, pt (-1e300)),
    (iv 1e-300 1e300, iv (-1e300) 1e300), (pt 3.0, pt 4.0), (pt 1.0, pt (-1.0)),
    (⟨1, 0.0, 0.0⟩, pt 1.0), (pt 1.0, ⟨2, 0.0, 0.0⟩)]

def hypotOps : List (Interval × Interval) :=
  [(pt 3.0, pt 4.0), (iv (-1.0) 2.0, iv (-3.0) 1.0), (pt 1e300, pt 1e300),
    (iv 1e300 1e301, iv (-1e300) 1e300), (pt 1e-300, pt 1e-300), (iv (-1e-310) 1e-310, pt 1e-320),
    (iv 1e308 1.7e308, iv 1e308 1e308), (pt 0.0, pt 0.0), (pt (-0.0), pt 0.0),
    (iv (-2.0) (-1.0), pt 0.0), (pt 1e200, pt 1e-200), (iv 0.0 1e-300, iv 0.0 1.0),
    (iv 2e150 3e150, iv 2e150 3e150), (pt (Float.ofBits 0x6570000000000000), pt 0.0),
    (pt (Float.ofBits 0x7E70000000000000), iv 1.0 2.0),
    (pt (Float.ofBits 0x7FD0000000000000), pt (Float.ofBits 0x7FD0000000000000)),
    (pt 3.0, ⟨1, 0.0, 0.0⟩), (⟨2, 0.0, 0.0⟩, pt 4.0)]

def setOps : List (Interval × Interval) :=
  let xs := [iv 1.0 2.0, iv 3.0 4.0, iv 1.5 3.5, iv 2.0 3.0, pt 2.0, iv (-1e300) 1e300,
    iv (-0.0) 0.0, ⟨1, 0.0, 0.0⟩, ⟨2, 0.0, 0.0⟩, ⟨0, 2.0, 1.0⟩, ⟨0, nan, 1.0⟩, ⟨0, 1.0, inf⟩]
  xs.flatMap fun a => xs.map fun b => (a, b)

def cases : IO Unit := do
  one "expI" expI (common ++ expOps)
  one "expm1I" expm1I (common ++ expm1Ops)
  one "exp2I" exp2I (common ++ exp2Ops)
  one "exp10I" exp10I (common ++ exp10Ops)
  one "log1pI" log1pI (common ++ log1pOps)
  one "log2I" log2I (common ++ logOps)
  one "log10I" log10I (common ++ logOps)
  one "atanI" atanI (common ++ atanOps)
  one "asinI" asinI (common ++ unitOps)
  one "acosI" acosI (common ++ unitOps)
  one "sinhI" sinhI (common ++ hyperbolicOps)
  one "coshI" coshI (common ++ hyperbolicOps)
  one "tanhI" tanhI (common ++ hyperbolicOps)
  one "erfI" erfI (common ++ erfOps)
  one "erfcI" erfcI (common ++ erfOps)
  one "tanI" tanI (common ++ tanOps)
  for a in common ++ pownOps do
    for n in exponents do
      line "libelementary" "pownI" kind (args a ++ [u n.toUInt64]) (result (pownI a n))
  two "powI" powI powOps
  two "atan2I" atan2I atan2Ops
  two "hypotI" hypotI hypotOps
  two "hypotCore" hypotCore hypotOps
  two "hull" hull setOps
  two "intersection" intersection setOps
  two "meet" meet setOps

end TestSupport.Elementary.Cases
