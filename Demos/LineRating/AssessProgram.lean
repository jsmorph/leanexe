module

public import Demos.LineRating.Program
public import Demos.LineRating.NetworkProgram
public import LeanExe.Dialect.Build

@[expose] public section

/-! The combined assessment of a window, in the verified compiler's dialect.

`assessWith line grid rule xs` rates the six lines of the network `grid` from their snapshots in
`xs` under the profile table `line`, converts each rating to a limit in kW by the rule table
`rule`, and checks the injection box of `xs` against those limits and the rule's limits of the
grid's three transformers, so that one call decides a window.  A rating of `r` A has the power
`⌊r F / 10⁶⌋` kW for the rule's factor `F` in mW per A, and its limit is that power less the
rule's margin `M`, or 0 when the power is below `M`.

| Rule word | Field |
|---|---|
| 0 | Layout version, 1 |
| 1 | Factor `F`, mW per A |
| 2 | Margin `M`, kW |
| 3, 4, 5 | Limits of the grid's lines 6, 7, and 8, the transformers, kW |

| Input word | Field |
|---|---|
| 0 | Layout version, 1 |
| 1 + 10 l to 10 + 10 l | Line `l`'s rating input, `l` from 0 to 5, whose word 9 names line `l` |
| 61 + 2k, 62 + 2k | Injection interval of bus `k`, for `k` from 0 to 7, kW, as `Int64` |

| Result word | Field |
|---|---|
| 0 | Status, the index of its constructor in `AssessStatus` |
| 1 | The line of the first fault, or the check's line for `check`, else 0 |
| 2 + 4l, 3 + 4l, 4 + 4l, 5 + 4l | Line `l`'s rating status, rating in A, expiry in s, limit in kW |
| 26, 27 | The network check's status and line |

The status is acceptance, or the first condition that fails.  The conditions are the input's
length of 77 words, its version, a fault of the least line with one, and the network check.  A
line's fault is its rating rejected, its input naming another line, or its power below the
margin, in that order.  For the check's rejection the result names the check's line, the least
overloaded line for an overload and 0 for the check's other statuses.  The check runs whenever the length and the version are valid, with a
limit of 0 for a line whose rating was rejected, whose input names another line, or whose power
is below the margin, so its result also shows whether the box lets such a line carry flow.  A line
whose input names another line keeps the rating of that input, under the named line's profile. -/

namespace Demos.LineRating

/-- The assessment's status: acceptance, or the first condition that fails. -/
inductive AssessStatus where
  | accepted
  | length
  | version
  | rating
  | index
  | saturated
  | check
  deriving Inhabited, DecidableEq, Repr

/-- One line's result: its rating's status, its rating in A, the rating's expiry in s, and its
limit in kW. -/
structure LineResult where
  status : Status
  rating : UInt64
  expiry : UInt64
  limit : UInt64
  deriving Inhabited, DecidableEq, Repr

/-- The assessment's result: its status, the line of the first fault or of the check's overload,
the six lines' results, and the network check's result. -/
structure Assessment where
  status : AssessStatus
  line : UInt64
  line0 : LineResult
  line1 : LineResult
  line2 : LineResult
  line3 : LineResult
  line4 : LineResult
  line5 : LineResult
  check : Network.Check
  deriving Inhabited, DecidableEq, Repr

/-- The rating input of line `l`, input words `1 + 10 l` to `10 + 10 l`. -/
def snapshotAt (xs : Array UInt64) (l : UInt64) : Array UInt64 :=
  LeanExe.build 10 fun j => word xs (1 + 10 * l + j)

/-- The power in kW of a rating of `r` A at the rule's factor, rounded down. -/
def ratedPower (rule : Array UInt64) (r : UInt64) : UInt64 := r * word rule 1 / 1000000

/-- The limit in kW of a rating of `r` A: its power less the rule's margin, or 0 when the power is
below the margin. -/
def convertLimit (rule : Array UInt64) (r : UInt64) : UInt64 :=
  if ratedPower rule r < word rule 2 then 0 else ratedPower rule r - word rule 2

/-- Line `l`'s result: the rating of its input, and the limit of that rating when the input names
line `l`, else 0. -/
def lineResult (line rule xs : Array UInt64) (l : UInt64) : LineResult :=
  let d := rateWith line (snapshotAt xs l)
  { status := d.status, rating := d.rating, expiry := d.expiry,
    limit := if word xs (10 + 10 * l) == l then convertLimit rule d.rating else 0 }

/-- The network check's input: version 1, the box of input words 61 to 76, the six lines' limits,
and the rule's limits of the transformers. -/
def checkInputOf (rule xs : Array UInt64) (l0 l1 l2 l3 l4 l5 : UInt64) : Array UInt64 :=
  LeanExe.build 26 fun j =>
    if j == 0 then 1
    else if j ≤ 16 then word xs (60 + j)
    else if j == 17 then l0
    else if j == 18 then l1
    else if j == 19 then l2
    else if j == 20 then l3
    else if j == 21 then l4
    else if j == 22 then l5
    else word rule (j - 20)

/-- Line `l`'s fault: 0 for none, 1 for a rejected rating, 2 for an input that names another
line, and 3 for a power below the margin. -/
def faultOf (rule xs : Array UInt64) (l : UInt64) (r : LineResult) : UInt64 :=
  if r.status = .accepted then
    if word xs (10 + 10 * l) != l then 2
    else if ratedPower rule r.rating < word rule 2 then 3
    else 0
  else 1

/-- The status of a fault. -/
def faultStatus (f : UInt64) : AssessStatus :=
  if f == 1 then .rating else if f == 2 then .index else .saturated

/-- The result of an input rejected for its length or version: each line's status and the check's
status name that condition, and every other word is 0. -/
def rejectAssess (s : AssessStatus) (ls : Status) (cs : Network.Status) : Assessment :=
  let r : LineResult := { status := ls, rating := 0, expiry := 0, limit := 0 }
  { status := s, line := 0, line0 := r, line1 := r, line2 := r, line3 := r, line4 := r,
    line5 := r, check := { status := cs, line := 0 } }

/-- The assessment of the window `xs`. -/
def assessWith (line grid rule xs : Array UInt64) : Assessment :=
  if xs.size.toUInt64 != 77 then rejectAssess .length .length .length
  else if word xs 0 != 1 then rejectAssess .version .version .version
  else
    let r0 := lineResult line rule xs 0
    let r1 := lineResult line rule xs 1
    let r2 := lineResult line rule xs 2
    let r3 := lineResult line rule xs 3
    let r4 := lineResult line rule xs 4
    let r5 := lineResult line rule xs 5
    let c := Network.checkWith grid
      (checkInputOf rule xs r0.limit r1.limit r2.limit r3.limit r4.limit r5.limit)
    let f0 := faultOf rule xs 0 r0
    let f1 := faultOf rule xs 1 r1
    let f2 := faultOf rule xs 2 r2
    let f3 := faultOf rule xs 3 r3
    let f4 := faultOf rule xs 4 r4
    let f5 := faultOf rule xs 5 r5
    let s : AssessStatus × UInt64 :=
      if f0 != 0 then (faultStatus f0, 0)
      else if f1 != 0 then (faultStatus f1, 1)
      else if f2 != 0 then (faultStatus f2, 2)
      else if f3 != 0 then (faultStatus f3, 3)
      else if f4 != 0 then (faultStatus f4, 4)
      else if f5 != 0 then (faultStatus f5, 5)
      else if c.status = .accepted then (.accepted, 0)
      else (.check, c.line)
    { status := s.1, line := s.2, line0 := r0, line1 := r1, line2 := r2, line3 := r3,
      line4 := r4, line5 := r5, check := c }

end Demos.LineRating
