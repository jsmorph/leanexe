module

public import Library.Numerics.Float64.Remainder.Program
public import TestSupport.Numerics.Reference
public meta import Library.Numerics.Float64.Remainder.Program
public meta import TestSupport.Numerics.Reference

@[expose] public section

/-! A native check of `fmod`, `remainder`, and `remquo` of `Library.Numerics.Float64.Remainder`
against references computed with Lean's integers.  For finite `x = a · 2 ^ e` and finite nonzero
`y = b · 2 ^ e` on a common scale, `fmod` is `a - trunc (a / b) · b` and `remainder` is
`a - n b` with `n` the integer nearest to `a / b`, the even one at a tie; both are exact doubles,
with the sign of `x` when zero, and `remquo`'s integer is `|n| mod 2 ^ 31` with the sign of
`x / y`.  Every result must equal its reference bit for bit.  Lean's `Float` has no `fmod` that
calls the C library, so the check reports no library results.  The arguments are pairs of hashed doubles over all exponents, pairs within a few binades, the
halfway quotients `(2 k + 1) / 2`, quotients near the largest finite double over the smallest
subnormal, and the special values.  Run with `lake env lean --run`. -/

namespace TestSupport.Numerics.RemainderAccuracy

open TestSupport.Numerics Reference
open Library.Numerics.Float64

def nanF : Float := Float.ofBits 0x7FF8000000000000

def invalid (x y : Float) : Bool := x.isNaN || y.isNaN || x.isInf || y == 0.0

/-- `(a, b, e)` with `x = a · 2 ^ e` and `y = b · 2 ^ e`. -/
def common (x y : Float) : Int × Int × Int :=
  let (mx, ex) := exactValue x
  let (my, ey) := exactValue y
  let e := min ex ey
  (mx * 2 ^ (ex - e).toNat, my * 2 ^ (ey - e).toNat, e)

/-- The double of `r · 2 ^ e`, with the sign of `x` when `r` is 0. -/
def signed (x : Float) (r e : Int) : Float :=
  if r == 0 then (if x.toBits >>> 63 == 1 then -0.0 else 0.0) else toFloat r e

def fmodRef (x y : Float) : Float :=
  if invalid x y then nanF
  else if y.isInf then x
  else
    let (a, b, e) := common x y
    signed x (a.tmod b) e

/-- The remainder and the nearest quotient `n`. -/
def remainderRef (x y : Float) : Float × Int :=
  if invalid x y then (nanF, 0)
  else if y.isInf then (x, 0)
  else
    let (a, b, e) := common x y
    let q0 : Nat := a.natAbs / b.natAbs
    let r0 : Nat := a.natAbs % b.natAbs
    let up := 2 * r0 > b.natAbs || (2 * r0 == b.natAbs && q0 % 2 == 1)
    let q : Nat := if up then q0 + 1 else q0
    let r : Int := if up then (r0 : Int) - (b.natAbs : Int) else (r0 : Int)
    let sx : Int := if a < 0 then -1 else 1
    let sq : Int := if (a < 0) == (b < 0) then 1 else -1
    (signed x (sx * r) e, sq * (q : Int))

def quoRef (x y : Float) : Int64 :=
  let (_, n) := remainderRef x y
  let a : Int := ((n.natAbs % 2 ^ 31 : Nat) : Int)
  Int64.ofInt (if (x.toBits >>> 63) == (y.toBits >>> 63) then a else -a)

def args : Array (Float × Float) :=
  let hashedPairs := (Array.range 60000).map fun i =>
    ((hashed 1 (UInt64.ofNat (2 * i + 5)) 0 2047)[0]!, (hashed 1 (UInt64.ofNat (2 * i + 6)) 0 2047)[0]!)
  let close := (Array.range 40000).map fun i =>
    ((hashed 1 (UInt64.ofNat (2 * i + 301)) 1010 30)[0]!, (hashed 1 (UInt64.ofNat (2 * i + 302)) 1015 8)[0]!)
  let ties := (Array.range 3000).flatMap fun k =>
    let t := (UInt64.ofNat (2 * k + 1)).toFloat
    #[(t, 2.0), (-t, 2.0), (t * 0.75, 1.5), (t, -2.0), (t * 1e-300, 2e-300)]
  let top := Float.ofBits 0x7FEFFFFFFFFFFFFF
  let edges : Array (Float × Float) :=
    #[(top, Float.ofBits 1), (top, 3.0), (top, 0.75), (1e308, 1e-308), (Float.ofBits 1, top),
      (0.0, 1.0), (-0.0, 1.0), (1.0, 0.0), (Float.ofBits 0x7FF0000000000000, 1.0),
      (1.0, Float.ofBits 0x7FF0000000000000), (nanF, 1.0), (1.0, nanF),
      (Float.ofBits 0x0010000000000001, Float.ofBits 2), (9007199254740993.0, 2.0)]
  hashedPairs ++ close ++ ties ++ edges

end TestSupport.Numerics.RemainderAccuracy

open TestSupport.Numerics TestSupport.Numerics.RemainderAccuracy Library.Numerics.Float64 in
def main : IO UInt32 := do
  for (x, y) in args do
    let f := Remainder.fmod x y
    let fr := fmodRef x y
    unless f.toBits == fr.toBits do
      IO.eprintln s!"fail: fmod at bits {x.toBits} {y.toBits}: {f.toBits}, the reference {fr.toBits}"
      return 1
    let r := Remainder.remainder x y
    let (rr, _) := remainderRef x y
    unless r.toBits == rr.toBits do
      IO.eprintln s!"fail: remainder at bits {x.toBits} {y.toBits}: {r.toBits}, the reference {rr.toBits}"
      return 1
    let (r2, q) := Remainder.remquo x y
    unless r2.toBits == rr.toBits && q == quoRef x y do
      IO.eprintln s!"fail: remquo at bits {x.toBits} {y.toBits}: ({r2.toBits}, {q}), the reference ({rr.toBits}, {quoRef x y})"
      return 1
  IO.println s!"remainder accuracy: {4 * args.size} results equal their references"
  return 0
