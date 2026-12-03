module

public import Library.Numerics.Float64.Exp.Program
public import Library.Numerics.Float64.Log.Program
public import Library.Numerics.Float64.Log1p.Program
public import LeanExe.Dialect.Loop

@[expose] public section

/-! Programs of the verified compiler: the logistic function `1 / (1 + e ^ -x)`, `log1pexp x =
log (1 + e ^ x)`, and `logsumexp xs = log (Σ e ^ xs[i])`, built from the library's `exp`, `log`,
and `log1p`.  Each evaluates the exponential only at arguments of at most 0, so no exponential
overflows.  The logistic function computes `e = exp (-|x|)` and returns `e / (1 + e)` for
negative `x` and `1 / (1 + e)` otherwise.  `log1pexp` computes `l = log1p (exp (-|x|))` and
returns `l` for `x ≤ 0` and `x + l` otherwise, from `log (1 + e ^ x) = x + log (1 + e ^ -x)`.
`logsumexp` finds the largest element `m`, ignoring NaNs, and returns `m + log s`, where `s` sums
`exp (x - m)` over the elements other than negative infinity; the term of `m` is 1, so `s ≥ 1`.
A NaN element gives a NaN, an element of positive infinity otherwise gives positive infinity,
and an empty array or one whose elements are all negative infinity gives negative infinity.
The programs are the repository's own. -/

namespace Library.Numerics.Float64.LogSumExp

open Library.Numerics.Float64

/-- `1 / (1 + e ^ -x)` with the table `tab` of `exp`. -/
def logisticWith (tab : Array UInt64) (x : Float) : Float :=
  let e := Exp.expWith tab (-x.abs)
  let s := 1.0 + e
  if x < 0.0 then e / s else 1.0 / s

/-- The logistic function `1 / (1 + e ^ -x)`. -/
def logistic (x : Float) : Float := logisticWith Exp.expTable x

/-- `log (1 + e ^ x)` with the table `tab` of `exp`. -/
def log1pexpWith (tab : Array UInt64) (x : Float) : Float :=
  let l := Log1p.log1p (Exp.expWith tab (-x.abs))
  if x ≤ 0.0 then l else x + l

/-- `log (1 + e ^ x)`. -/
def log1pexp (x : Float) : Float := log1pexpWith Exp.expTable x

/-- The largest element of `xs` other than a NaN, negative infinity for none, and whether `xs`
holds a NaN. -/
def scan (xs : Array Float) : Float × Bool :=
  LeanExe.loop xs.size.toUInt64 (Float.ofBits 0xFFF0000000000000, false) fun i acc =>
    let x := xs[i.toNat]!
    (if x > acc.1 then x else acc.1,
      acc.2 || (x.toBits &&& 0x7FFFFFFFFFFFFFFF) > 0x7FF0000000000000)

/-- The sum of `exp (x - m)` over the elements `x` of `xs` other than negative infinity, with the
table `tab` of `exp`. -/
def sumShiftedWith (tab : Array UInt64) (xs : Array Float) (m : Float) : Float :=
  LeanExe.loop xs.size.toUInt64 0.0 fun i s =>
    let x := xs[i.toNat]!
    if x.toBits == 0xFFF0000000000000 then s else s + Exp.expWith tab (x - m)

/-- `log (Σ e ^ xs[i])` with the table `etab` of `exp` and the tables `ltab` and `ltab2` of
`log`. -/
def logsumexpWith (etab ltab ltab2 : Array UInt64) (xs : Array Float) : Float :=
  let r := scan xs
  let m := r.1
  if r.2 then Float.ofBits 0x7FF8000000000000
  else if m.toBits == 0xFFF0000000000000 || m.toBits == 0x7FF0000000000000 then m
  else m + Log.logWith ltab ltab2 (sumShiftedWith etab xs m)

/-- `log (Σ e ^ xs[i])`. -/
def logsumexp (xs : Array Float) : Float :=
  logsumexpWith Exp.expTable Log.logTable Log.logTable2 xs

end Library.Numerics.Float64.LogSumExp
