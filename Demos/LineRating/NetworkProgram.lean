module

public import LeanExe.Base
public import LeanExe.Dialect.Loop

@[expose] public section

/-! The network flow check, in the verified compiler's dialect.

`checkWith grid xs` decides whether every injection in the box of the input `xs` keeps the DC
power flow of every line of the network `grid` within the line's limit in the input.  The grid
table holds the power transfer distribution factors (PTDFs) of the network for a fixed slack bus:
the flow on line `l` is the sum over the other buses `k` of `PTDF[l][k]` times the injection at
`k`.  The worst flows of a line over a box are sums, over the buses, of the larger and the smaller
of the products at the ends of the bus's interval, and the check compares them with the limit.
PTDFs are in parts per million, injections and limits in kW, and a signed quantity is the word of
an `Int64`.  The limits are the operator's, for example the dynamic ratings of
`Demos/LineRating/Program.lean` converted from amperes at a voltage and power factor bound.

| Grid word | Field |
|---|---|
| 0 | Layout version, 1 |
| 1 | Number of lines `L`, at most 16 |
| 2 | Number of buses other than the slack `K`, at most 16 |
| 3 + l K + k | `PTDF[l][k]`, ppm, as `Int64` |

| Input word | Field |
|---|---|
| 0 | Layout version, 1 |
| 1 + 2k, 2 + 2k | Injection interval of bus `k`, kW, as `Int64` |
| 1 + 2K + l | Limit of line `l`, kW |

The result is acceptance, or the first condition that fails, with the least overloaded line for
the status `overload`. -/

namespace Demos.LineRating.Network

/-- The check's status: acceptance, or the first condition that fails. -/
inductive Status where
  | accepted
  | length
  | version
  | range
  | order
  | overload
  deriving Inhabited, DecidableEq, Repr

/-- The check's result: the status, and the least overloaded line for `overload`, else 0. -/
structure Check where
  status : Status
  line : UInt64
  deriving Inhabited, DecidableEq, Repr

@[inline] def word (xs : Array UInt64) (i : UInt64) : UInt64 := xs[i.toNat]!

/-- Lower end of the injection interval of bus `k`. -/
@[inline] def injLow (xs : Array UInt64) (k : UInt64) : Int64 := (word xs (1 + 2 * k)).toInt64

/-- Upper end of the injection interval of bus `k`. -/
@[inline] def injHigh (xs : Array UInt64) (k : UInt64) : Int64 := (word xs (2 + 2 * k)).toInt64

/-- Limit of line `l`. -/
@[inline] def limitOf (grid xs : Array UInt64) (l : UInt64) : UInt64 :=
  word xs (1 + 2 * word grid 2 + l)

/-- `PTDF[l][k]`. -/
@[inline] def ptdf (grid : Array UInt64) (l k : UInt64) : Int64 :=
  (word grid (3 + l * word grid 2 + k)).toInt64

/-- Every injection interval lies within `2 ^ 24` kW of zero. -/
def boxOk (grid xs : Array UInt64) : Bool :=
  LeanExe.loop (word grid 2) true fun k ok =>
    ok && (-16777216 ≤ injLow xs k && injHigh xs k ≤ 16777216)

/-- Every limit is at most `2 ^ 24` kW. -/
def limitsOk (grid xs : Array UInt64) : Bool :=
  LeanExe.loop (word grid 1) true fun l ok => ok && limitOf grid xs l ≤ 16777216

/-- Every injection interval has its lower end at most its upper end. -/
def orderOk (grid xs : Array UInt64) : Bool :=
  LeanExe.loop (word grid 2) true fun k ok => ok && injLow xs k ≤ injHigh xs k

/-- The least and the largest flow of line `l` over the box, ppm·kW. -/
def flowRange (grid xs : Array UInt64) (l : UInt64) : Int64 × Int64 :=
  LeanExe.loop (word grid 2) ((0 : Int64), (0 : Int64)) fun k s =>
    let a := ptdf grid l k * injLow xs k
    let b := ptdf grid l k * injHigh xs k
    (s.1 + min a b, s.2 + max a b)

/-- Both worst flows of line `l` lie within its limit. -/
def lineOk (grid xs : Array UInt64) (l : UInt64) : Bool :=
  let r := flowRange grid xs l
  let lim := (limitOf grid xs l).toInt64 * 1000000
  (-lim) ≤ r.1 && r.2 ≤ lim

/-- The least line that fails `lineOk`, or `L` when none does. -/
def firstOverload (grid xs : Array UInt64) : UInt64 :=
  LeanExe.loop (word grid 1) (word grid 1) fun l f =>
    if f == word grid 1 && !lineOk grid xs l then l else f

/-- The decision for the box and limits `xs` under the network `grid`. -/
def checkWith (grid xs : Array UInt64) : Check :=
  if xs.size.toUInt64 != 1 + 2 * word grid 2 + word grid 1 then ⟨.length, 0⟩
  else if word xs 0 != 1 then ⟨.version, 0⟩
  else if !(boxOk grid xs && limitsOk grid xs) then ⟨.range, 0⟩
  else if !orderOk grid xs then ⟨.order, 0⟩
  else
    let f := firstOverload grid xs
    if f == word grid 1 then ⟨.accepted, 0⟩ else ⟨.overload, f⟩

end Demos.LineRating.Network
