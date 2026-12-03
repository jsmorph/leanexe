module

public import Library.Numerics.Float64.Rounding.Program
public import TestSupport.Numerics.Reference
public meta import Library.Numerics.Float64.Rounding.Program
public meta import TestSupport.Numerics.Reference

@[expose] public section

/-! A native check of the rounding and exponent functions of `Library.Numerics.Float64.Rounding`
against references computed with Lean's integers from the exact value `m · 2 ^ e` of each
argument: the integer quotients of `m` by `2 ^ -e` for `floor`, `ceil`, `trunc`, `round`, and
`rint`, with the sign of the argument on a zero result; the binary logarithm of `|m|` plus `e` for
`ilogb`, `logb`, and `frexp`; and `m · 2 ^ (e + n)` rounded to the nearest double for `ldexp` and
`scalbn`.  The functions are exact, so every result must equal its reference bit for bit.  It
also compares, for information, Lean's `Float.floor`, `Float.ceil`, and `Float.round`, which call
the C library.  The arguments are hashed doubles over all exponents, halfway cases, the doubles
next to integers and next to `2 ^ 52`, subnormals, and the special values; the exponents of
`ldexp` run over the ends of the binary64 range and of `Int64`.  Run with
`lake env lean --run`. -/

namespace TestSupport.Numerics.RoundingAccuracy

open TestSupport.Numerics Reference
open Library.Numerics.Float64

def nanF : Float := Float.ofBits 0x7FF8000000000000

/-- `x` itself for an infinity or a NaN, the canonical NaN for the latter. -/
def passThrough (x : Float) : Float := if x.isNaN then nanF else x

/-- The double of the integer `q`, with the sign of `x` when `q` is 0. -/
def integral (x : Float) (q : Int) : Float :=
  if q == 0 then (if x.toBits >>> 63 == 1 then -0.0 else 0.0) else toFloat q 0

/-- The reference of a rounding function given the rounding `r` of `m / 2 ^ k` for `k > 0`. -/
def rounded (r : Int → Nat → Int) (x : Float) : Float :=
  if x.isNaN || x.isInf then passThrough x
  else
    let (m, e) := exactValue x
    if e ≥ 0 then x else integral x (r m (-e).toNat)

def floorR (m : Int) (k : Nat) : Int := m.fdiv (2 ^ k)
def ceilR (m : Int) (k : Nat) : Int := -((-m).fdiv (2 ^ k))
def truncR (m : Int) (k : Nat) : Int := m.tdiv (2 ^ k)
def roundR (m : Int) (k : Nat) : Int :=
  let a := (2 * m.natAbs + 2 ^ k) / 2 ^ (k + 1)
  if m < 0 then -(a : Int) else a
def rintR (m : Int) (k : Nat) : Int :=
  let q := m.natAbs / 2 ^ k
  let r := m.natAbs % 2 ^ k
  let a := if 2 * r > 2 ^ k || (2 * r == 2 ^ k && q % 2 == 1) then q + 1 else q
  if m < 0 then -(a : Int) else a

/-- `⌊log₂ |x|⌋` of a finite nonzero `x`. -/
def logOf (x : Float) : Int :=
  let (m, e) := exactValue x
  (Nat.log2 m.natAbs : Int) + e

def ilogbRef (x : Float) : Int64 :=
  if x.isNaN || x.isInf then 2147483647
  else if x == 0.0 then -2147483647
  else Int64.ofInt (logOf x)

def logbRef (x : Float) : Float :=
  if x.isNaN then nanF
  else if x.isInf then Float.ofBits 0x7FF0000000000000
  else if x == 0.0 then Float.ofBits 0xFFF0000000000000
  else toFloat (logOf x) 0

def frexpRef (x : Float) : Float × Int64 :=
  if x.isNaN || x.isInf || x == 0.0 then (passThrough x, 0)
  else
    let (m, e) := exactValue x
    let k := logOf x + 1
    (toFloat m (e - k), Int64.ofInt k)

/-- `x · 2 ^ n` rounded to the nearest double, with the exponent clamped to `[-3000, 3000]`,
beyond which the result is the same zero or infinity. -/
def ldexpRef (x : Float) (n : Int64) : Float :=
  if x.isNaN || x.isInf || x == 0.0 then passThrough x
  else
    let (m, e) := exactValue x
    let r := toFloat m (e + max (-3000) (min 3000 n.toInt))
    if r == 0.0 then (if m < 0 then -0.0 else 0.0) else r

def args : Array Float :=
  let halves := (Array.range 4001).map fun i => (UInt64.ofNat i).toFloat * 0.5 - 1000.0
  let nearIntegers := (Array.range 2000).flatMap fun i =>
    near ((UInt64.ofNat i).toFloat + 0.5) ++ near ((UInt64.ofNat i).toFloat)
  let edges := #[4503599627370495.5, 4503599627370496.0, 9007199254740991.0, 0.49999999999999994,
    Float.ofBits 1, Float.ofBits 0x000FFFFFFFFFFFFF, Float.ofBits 0x0010000000000000,
    Float.ofBits 0x7FEFFFFFFFFFFFFF].flatMap near
  let special := #[0.0, -0.0, Float.ofBits 0x7FF0000000000000, Float.ofBits 0xFFF0000000000000,
    nanF]
  hashed 100000 23 0 2047 ++ hashed 50000 29 1000 80 ++ halves ++ nearIntegers ++
    edges ++ edges.map (- ·) ++ special

def exponents : Array Int64 :=
  #[0, 1, -1, 52, -52, 53, 1023, 1024, -1022, -1023, -1074, -1075, -1076, 2046, -2046, 2098, -2098,
    2147483647, -2147483648, 9223372036854775807, -9223372036854775808]

end TestSupport.Numerics.RoundingAccuracy

open TestSupport.Numerics TestSupport.Numerics.Reference TestSupport.Numerics.RoundingAccuracy
  Library.Numerics.Float64 in
def main : IO UInt32 := do
  let mut library : Tally := {}
  let mut count := 0
  for x in args do
    for (name, y, ref) in [("floor", Rounding.floor x, rounded floorR x),
        ("ceil", Rounding.ceil x, rounded ceilR x), ("trunc", Rounding.trunc x, rounded truncR x),
        ("round", Rounding.round x, rounded roundR x), ("rint", Rounding.rint x, rounded rintR x),
        ("logb", Rounding.logb x, logbRef x)] do
      unless y.toBits == ref.toBits do
        IO.eprintln s!"fail: {name} at bits {x.toBits}: {y.toBits}, the reference {ref.toBits}"
        return 1
      count := count + 1
    library := library.add (Float.floor x) (rounded floorR x)
    library := library.add (Float.ceil x) (rounded ceilR x)
    library := library.add (Float.round x) (rounded roundR x)
    unless Rounding.ilogb x == ilogbRef x do
      IO.eprintln s!"fail: ilogb at bits {x.toBits}: {Rounding.ilogb x}, the reference {ilogbRef x}"
      return 1
    let (f, k) := Rounding.frexp x
    let (rf, rk) := frexpRef x
    unless f.toBits == rf.toBits && k == rk do
      IO.eprintln s!"fail: frexp at bits {x.toBits}: ({f.toBits}, {k}), the reference ({rf.toBits}, {rk})"
      return 1
    count := count + 2
  for x in args.extract 0 20000 ++ args.extract (args.size - 100) args.size do
    for n in exponents do
      let ref := ldexpRef x n
      for (name, y) in [("ldexp", Rounding.ldexp x n), ("scalbn", Rounding.scalbn x n)] do
        unless y.toBits == ref.toBits do
          IO.eprintln s!"fail: {name} at bits {x.toBits} and {n}: {y.toBits}, the reference {ref.toBits}"
          return 1
        count := count + 1
  IO.println s!"rounding accuracy: {count} results equal their references"
  IO.println s!"rounding accuracy: the C library's floor, ceil, and round lie within \
    {units library.worst} of the references, {library.unequal} of them unequal\
    {library.unorderedNote}"
  return 0
