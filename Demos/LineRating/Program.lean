module

public import LeanExe.Base
public import LeanExe.Dialect.Loop

@[expose] public section

/-! The line rating authorizer, in the verified compiler's dialect.

`rateWith line xs` computes the steady-state rating of one overhead line for one window from the
sensor intervals of the snapshot `xs`, under the profile table `line`.  The table describes lines
that share a conductor and a cooling table and differ in the azimuth of their critical spans, and
input word 9 names the line.  The rating is the largest current below `2 ^ 14` A at which the heat
balance of the conductor at its maximum temperature `T_max` loses heat for every weather that the
intervals admit: Joule heating at the resistance bound, plus solar heating at the irradiance bound,
stays below the cooling at the wind speed bound, the least attack angle of the wind direction
interval, and the ambient bound.
`shortWith line xs` computes, for a proposed current above the rating, the time for which the
conductor stays at or below `T_max` when it starts from the snapshot's temperature bound, with no
credit for cooling.  Temperatures are in centikelvin (cK), resistance in nΩ/m, heat in nW/m, heat
capacity in nJ/(m·cK), cooling coefficients in nW/(m·cK), wind speed in cm/s, irradiance in
W/m², the product of absorptivity and diameter in μm, wind directions and azimuths in tenths of a
degree clockwise from north, attack angles in tenths of a degree, currents in A, and times in s.

| Profile word | Field |
|---|---|
| 0 | Layout version, 3 |
| 1 | Maximum conductor temperature `T_max` |
| 2 | Resistance bound `R_max` for conductor temperatures up to `T_max` |
| 3 | Absorptivity times diameter `αD` |
| 4, 5 | Ambient range of the cooling table |
| 6 | Window length |
| 7 | Heat capacity bound `C_min` |
| 8 | Number `E` of table entries, at most 256 |
| 9 | Number of lines, at most 16 |
| 10 + 3j, 11 + 3j, 12 + 3j | Entry `j`: wind speed, least attack angle, and cooling coefficient |
| 10 + 3E + k | Azimuth of line `k`'s critical span, below 1,800 |

| Input word | Field |
|---|---|
| 0 | Layout version, 3 |
| 1 | Snapshot time `t_m` |
| 2 | Conductor temperature bound at `t_m` |
| 3, 4 | Ambient temperature interval |
| 5 | Wind speed lower bound |
| 6 | Irradiance upper bound |
| 7, 8 | Wind direction interval: its start, below 3,600, and its width clockwise, at most 3,600 |
| 9 | Line index, below the table's number of lines |
| 10 | Proposed short-term current, read only by `shortWith` |

The least attack angle of the direction interval is the least angle between a direction in the
interval and the axis of the named line's critical span, folded into 0° to 90°: 0 when the
interval contains the azimuth or its reverse, and otherwise the smaller fold of the interval's two
ends.  The
cooling coefficient at a wind speed bound `v` and an attack angle `φ` is the largest coefficient
of the entries whose speed is at most `v` and whose angle is at most `φ`, or 0 when no entry
qualifies. -/

namespace Demos.LineRating

/-- The decision's status: acceptance, or the first condition that fails, in the order `length`,
`version`, `range`, `line`, `order`, `ambient`, `hot`, and `noRating`.  `line`, a line index at
or above the table's number of lines, is the last constructor, so that the others keep their
indices of layout version 2. -/
inductive Status where
  | accepted
  | length
  | version
  | range
  | order
  | ambient
  | hot
  | noRating
  | line
  deriving Inhabited, DecidableEq, Repr

/-- The rating's result.  A rejection has rating and expiry 0. -/
structure Decision where
  status : Status
  rating : UInt64
  expiry : UInt64
  deriving Inhabited, DecidableEq, Repr

/-- The short-term result: the duration for which the proposed current is allowed, and its end.
A rejection has duration and end 0. -/
structure Short where
  status : Status
  duration : UInt64
  ends : UInt64
  deriving Inhabited, DecidableEq, Repr

/-- Bound of times, `2 ^ 40` s. -/
def timeBound : UInt64 := 1099511627776

/-- Bound of temperatures, `2 ^ 16` cK, and of wind speeds, `2 ^ 16` cm/s. -/
def tempBound : UInt64 := 65536

/-- Bound of irradiance, `2 ^ 11` W/m². -/
def irrBound : UInt64 := 2048

/-- Exclusive bound of currents, `2 ^ 14` A. -/
def currentBound : UInt64 := 16384

/-- Exclusive bound of directions and bound of widths, 3,600 tenths of a degree. -/
def dirBound : UInt64 := 3600

@[inline] def word (xs : Array UInt64) (i : UInt64) : UInt64 := xs[i.toNat]!

/-- Input words 1 to 8 lie in their ranges. -/
def rangeOk (xs : Array UInt64) : Bool :=
  word xs 1 < timeBound && word xs 2 ≤ tempBound && word xs 3 ≤ tempBound &&
    word xs 4 ≤ tempBound && word xs 5 ≤ tempBound && word xs 6 ≤ irrBound &&
    word xs 7 < dirBound && word xs 8 ≤ dirBound

/-- The ambient interval lies within the cooling table's ambient range. -/
def ambientOk (line xs : Array UInt64) : Bool :=
  word line 4 ≤ word xs 3 && word xs 4 ≤ word line 5

/-- The azimuth of the critical span of the line that input word 9 names. -/
@[inline] def lineAzimuth (line xs : Array UInt64) : UInt64 :=
  word line (10 + 3 * word line 8 + word xs 9)

/-- The least attack angle of the direction interval against the axis of the critical span of the
line that word 9 names.  `d` is the clockwise offset from the interval's start to the next
direction of the axis: the interval contains a direction of the axis when `d` is at most its
width, and otherwise the least angle is the smaller of the distances from the start back to the
previous direction of the axis and from the end to the next. -/
def attack (line xs : Array UInt64) : UInt64 :=
  let d := (lineAzimuth line xs + 3600 - word xs 7) % 1800
  if d ≤ word xs 8 then 0 else min (1800 - d) (d - word xs 8)

/-- The cooling coefficient at the wind speed bound `v` and the attack angle `φ`: the largest
coefficient of the entries whose speed is at most `v` and whose angle is at most `φ`, or 0. -/
def coolCoeff (line : Array UInt64) (v φ : UInt64) : UInt64 :=
  LeanExe.loop (word line 8) 0 fun j h =>
    if word line (10 + 3 * j) ≤ v && word line (11 + 3 * j) ≤ φ then
      max h (word line (12 + 3 * j))
    else h

/-- Cooling at `T_max`, nW/m, at the snapshot's wind speed bound, the least attack angle of its
direction interval, and its ambient bound. -/
def heatOut (line xs : Array UInt64) : UInt64 :=
  coolCoeff line (word xs 5) (attack line xs) * (word line 1 - word xs 4)

/-- Solar heating, nW/m, at the irradiance bound. -/
def solarIn (line xs : Array UInt64) : UInt64 := 1000 * word line 3 * word xs 6

/-- The steady-state test at current `i`: Joule heating at the resistance bound plus solar heating
stays below the cooling. -/
def passes (line : Array UInt64) (solar out i : UInt64) : Bool :=
  i * i * word line 2 + solar < out

/-- The largest current below `2 ^ 14` A that passes, by bisection from the pair `(0, 2 ^ 14)`:
the first component passes, and the second is `2 ^ 14` or fails. -/
def search (line : Array UInt64) (solar out : UInt64) : UInt64 :=
  (LeanExe.loop 14 ((0 : UInt64), currentBound) fun _ s =>
    if passes line solar out ((s.1 + s.2) / 2) then ((s.1 + s.2) / 2, s.2)
    else (s.1, (s.1 + s.2) / 2)).1

def reject (s : Status) : Decision := { status := s, rating := 0, expiry := 0 }

/-- The steady-state rating for the snapshot `xs` under the profile table `line`. -/
def rateWith (line xs : Array UInt64) : Decision :=
  if xs.size.toUInt64 != 10 then reject .length
  else if word xs 0 != 3 then reject .version
  else if !rangeOk xs then reject .range
  else if !(word xs 9 < word line 9) then reject .line
  else if !(word xs 3 ≤ word xs 4) then reject .order
  else if !ambientOk line xs then reject .ambient
  else if !(word xs 2 ≤ word line 1) then reject .hot
  else
    let solar := solarIn line xs
    let out := heatOut line xs
    if !passes line solar out 0 then reject .noRating
    else { status := .accepted, rating := search line solar out,
           expiry := word xs 1 + word line 6 }

def rejectShort (s : Status) : Short := { status := s, duration := 0, ends := 0 }

/-- The time, at most the window, for which the conductor stays at or below `T_max` at the current
`i` from the start temperature `T₀`, the larger of the conductor's and the ambient bounds: the
largest `d` with `(i² R_max + q_s) d < C_min (T_max - T₀)`, or the window when the heating is 0,
or 0 when `T₀ = T_max`. -/
def duration (line xs : Array UInt64) (i : UInt64) : UInt64 :=
  let heat := i * i * word line 2 + solarIn line xs
  let budget := word line 7 * (word line 1 - max (word xs 2) (word xs 4))
  if budget == 0 then 0
  else if heat == 0 then word line 6
  else min (word line 6) ((budget - 1) / heat)

/-- The short-term duration of the proposed current in word 10 of the snapshot `xs`. -/
def shortWith (line xs : Array UInt64) : Short :=
  if xs.size.toUInt64 != 11 then rejectShort .length
  else if word xs 0 != 3 then rejectShort .version
  else if !(rangeOk xs && word xs 10 < currentBound) then rejectShort .range
  else if !(word xs 9 < word line 9) then rejectShort .line
  else if !(word xs 3 ≤ word xs 4) then rejectShort .order
  else if !ambientOk line xs then rejectShort .ambient
  else if !(word xs 2 ≤ word line 1) then rejectShort .hot
  else
    let d := duration line xs (word xs 10)
    { status := .accepted, duration := d, ends := word xs 1 + d }

end Demos.LineRating
