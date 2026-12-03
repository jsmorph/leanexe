module

public import Library.Numerics.Float64.LogSumExp.Program
public import TestSupport.Numerics.RootReference
public meta import Library.Numerics.Float64.LogSumExp.Program
public meta import TestSupport.Numerics.RootReference

@[expose] public section

/-! A native check of `logistic`, `log1pexp`, and `logsumexp` of
`Library.Numerics.Float64.LogSumExp` against references computed with Lean's integers at 480 bits
after the point.  The logistic function's reference is `2 ^ a / (2 ^ a + v)` for `e ^ -x = v · 2 ^ -a`
from `Reference.exp`, and `log1pexp`'s is `Reference.log` of `1 + e ^ -|x|`, plus `x` for
`x > 0`, or the series `t - t² / 2 + t³ / 3 - t⁴ / 4` of `log (1 + t)` for `t = e ^ -|x| < e ^ -36`.
The proved bounds are five steps for the logistic function and seven for `log1pexp`; the check
exits with an error at the first result beyond them and reports the largest distance.  For
`logsumexp` it computes `L = m + log Σ e ^ (x - m)` at the same precision and requires
`|r - L| ≤ (2 n + 8) / 2 ^ 53 + |L| / 2 ^ 53`, the proved bound, and two steps where
`|L| ≥ 2 n + 8`.  The arguments of the scalar functions are hashed doubles over all exponents,
evenly spaced values from -760 to 760 and from -40 to 40, and the special values; the arrays are
hashed arrays of 1 to 64 elements over several ranges, arrays of `n` copies of `-log n` whose `L`
is near 0, arrays mixing negative infinity, arrays of one large element and many small ones, and
one array of 4,096 elements.  Run with `lake env lean --run`. -/

namespace TestSupport.Numerics.LogSumExpAccuracy

open TestSupport.Numerics Reference RootReference
open Library.Numerics.Float64

def Q : Nat := 480

def nanF : Float := Float.ofBits 0x7FF8000000000000

/-- `e ^ (-|x|)` as `(v, a)` for `v · 2 ^ -a`, for finite `|x| < 1100`. -/
def expNegAbs (x : Float) : Int × Nat :=
  let (v, s) := Reference.exp (-(scaled x.abs Q)) Q
  if s ≥ 0 then (v * 2 ^ s.toNat, 0) else (v, (-s).toNat)

def logisticRef (x : Float) : Float :=
  if x.isNaN then nanF
  else if x.isInf then (if x > 0.0 then 1.0 else 0.0)
  else if x > 800.0 then 1.0
  else if x < -800.0 then 0.0
  else
    let (v, a) := expNegAbs x
    if x < 0.0 then quotient false v.toNat (2 ^ a + v.toNat) 0
    else quotient false (2 ^ a) (2 ^ a + v.toNat) 0

/-- `log (1 + e ^ -|x|) · 2 ^ Q`, truncated, within `2 ^ 14` units. -/
def logOnePlus (x : Float) : Int :=
  let (v, a) := expNegAbs x
  if x.abs > 36.0 then
    -- `t = v / 2 ^ a < 2 ^ -51`: four terms of the series, with an error below `t ^ 5`
    let t : Int := v
    let num := 12 * t * 2 ^ (3 * a) - 6 * t ^ 2 * 2 ^ (2 * a) + 4 * t ^ 3 * 2 ^ a - 3 * t ^ 4
    num * 2 ^ Q / (12 * 2 ^ (4 * a))
  else Reference.log (2 ^ a + v.toNat) (-(a : Int)) Q

def log1pexpRef (x : Float) : Float :=
  if x.isNaN then nanF
  else if x.isInf then (if x > 0.0 then x else 0.0)
  else if x > 800.0 then x
  else if x < -800.0 then 0.0
  else if x.abs > 36.0 && x < 0.0 then
    let (v, a) := expNegAbs x
    let t : Nat := v.toNat
    let num : Int := 12 * t * 2 ^ (3 * a) - 6 * t ^ 2 * 2 ^ (2 * a) + 4 * t ^ 3 * 2 ^ a - 3 * t ^ 4
    quotient false num.toNat (12 * 2 ^ (4 * a)) 0
  else
    let l := logOnePlus x
    toFloat (if x > 0.0 then scaled x Q + l else l) (-(Q : Int))

/-- `L · 2 ^ Q` for an array whose elements are finite or negative infinity, at least one finite;
the logarithm of a sum of 0 would not terminate. -/
def lseScaled (xs : Array Float) : Int :=
  let fin := xs.filter fun x => !x.isInf
  let m := fin.foldl (fun a x => if x > a then x else a) fin[0]!
  let mq := scaled m Q
  let s := fin.foldl (fun acc x =>
    let d := scaled x Q - mq
    if d < -(1100 * 2 ^ Q : Int) then acc
    else
      let (v, sh) := Reference.exp d Q
      acc + shift v (sh + Q)) (0 : Int)
  mq + Reference.log s.toNat (-(Q : Int)) Q

def scalarArgs : Array Float :=
  let special : Array Float :=
    #[0.0, -0.0, Float.ofBits 1, -(Float.ofBits 1), 1e-300, -1e-300, 36.0, -36.0, 36.5, -36.5,
      709.0, -709.0, 745.0, -745.0, 800.5, -800.5, 1e300, -1e300, Float.ofBits 0x7FEFFFFFFFFFFFFF,
      Float.ofBits 0x7FF0000000000000, Float.ofBits 0xFFF0000000000000, nanF]
  hashed 30000 37 0 2047 ++ hashed 30000 41 900 140 ++ evenly 20000 (-760.0) 760.0 ++
    evenly 20000 (-40.0) 40.0 ++ special

def arrays : Array (Array Float) :=
  let ranges : Array (Float × Float) :=
    #[(-1.0, 1.0), (-50.0, 50.0), (-1000.0, 1000.0), (700.0, 710.0), (-1e300, 1e300), (-1e-10, 1e-10)]
  let hashedArrays := (Array.range 3000).map fun i =>
    let (lo, hi) := ranges[i % ranges.size]!
    let n := i % 64 + 1
    (Array.range n).map fun k =>
      let h := (UInt64.ofNat (64 * i + k) + 97) * 0x9e3779b97f4a7c15
      lo + (hi - lo) * ((h >>> 11).toFloat / 9007199254740992.0)
  let cancelling := (Array.range 199).map fun i =>
    let n := i + 2
    Array.replicate n (-(Float.log (UInt64.ofNat n).toFloat))
  let mixed := (Array.range 200).map fun i =>
    (Array.range (i % 20 + 1)).map fun k =>
      if k % 3 == 1 then Float.ofBits 0xFFF0000000000000 else (UInt64.ofNat (k * i)).toFloat * 0.37 - 20.0
  let dominant := (Array.range 100).map fun i =>
    #[(UInt64.ofNat i).toFloat * 10.0 - 500.0] ++ Array.replicate (i + 1) ((UInt64.ofNat i).toFloat * 10.0 - 540.0)
  let long := #[(Array.range 4096).map fun k => (UInt64.ofNat ((k * 2654435761) % 10007)).toFloat / 100.0 - 50.0]
  hashedArrays ++ cancelling ++ mixed ++ dominant ++ long

end TestSupport.Numerics.LogSumExpAccuracy

open TestSupport.Numerics TestSupport.Numerics.Reference TestSupport.Numerics.LogSumExpAccuracy
  Library.Numerics.Float64 in
def main : IO UInt32 := do
  let mut logistic : Tally := {}
  let mut log1pexp : Tally := {}
  for x in scalarArgs do
    let y := LogSumExp.logistic x
    let ref := logisticRef x
    unless (distance y ref).any (· ≤ 5) do
      IO.eprintln s!"fail: logistic at bits {x.toBits}: {y.toBits}, the reference {ref.toBits}"
      return 1
    logistic := logistic.add y ref
    let z := LogSumExp.log1pexp x
    let ref := log1pexpRef x
    unless (distance z ref).any (· ≤ 7) do
      IO.eprintln s!"fail: log1pexp at bits {x.toBits}: {z.toBits}, the reference {ref.toBits}"
      return 1
    log1pexp := log1pexp.add z ref
  let mut worstRatio : Float := 0.0
  let mut steps : Tally := {}
  for xs in arrays do
    -- the theorem's domain: some element is finite
    unless xs.any (fun x => !x.isInf && !x.isNaN) do continue
    let r := LogSumExp.logsumexp xs
    let lq := lseScaled xs
    let n : Int := xs.size
    -- `2 ^ 53 |r - L| ≤ (2 n + 8) + |L|`, at the scale `2 ^ Q`, with 4 units for the truncations
    let diff := (scaled r Q - lq).natAbs
    let bound : Int := (2 * n + 8) * 2 ^ Q + lq.natAbs
    unless 2 ^ 53 * ((diff : Int) - 4) ≤ bound do
      IO.eprintln s!"fail: logsumexp of {xs.size} elements from bits {xs[0]!.toBits}: {r.toBits}, L = {toFloat lq (-(Q : Int))}"
      return 1
    let ratio := (toFloat (2 ^ 53 * (diff : Int)) 0) / (toFloat bound 0)
    if ratio > worstRatio then worstRatio := ratio
    if 2 ^ Q * (2 * n + 8) ≤ lq.natAbs then
      let ref := toFloat lq (-(Q : Int))
      unless (distance r ref).any (· ≤ 2) do
        IO.eprintln s!"fail: logsumexp of {xs.size} elements from bits {xs[0]!.toBits}: {r.toBits}, the reference {ref.toBits}"
        return 1
      steps := steps.add r ref
  IO.println s!"logsumexp accuracy: {scalarArgs.size} results of logistic lie within \
    {units logistic.worst} of the reference, {logistic.unequal} of them unequal, and of log1pexp \
    within {units log1pexp.worst}, {log1pexp.unequal} of them unequal"
  IO.println s!"logsumexp accuracy: {arrays.size} sums lie within {worstRatio} of the proved bound \
    (2 n + 8) / 2 ^ 53 + |L| / 2 ^ 53, and those with |L| ≥ 2 n + 8 within {units steps.worst} \
    of the reference, {steps.unequal} of them unequal"
  return 0
