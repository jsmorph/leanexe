module

public import LeanExe.Base
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! The thermal model of an overhead conductor and the tests of the line rating authorizer, in
integers and reals, independent of the program and its word layout.

The model is the transient heat balance of IEEE Std 738-2012 per unit length of conductor:
`C · dT/dt = I² R(T) + q_s - q_cool(T)`, with `C` the heat capacity, `T` the conductor
temperature, `I` the current, `R` the resistance, `q_s` the solar heating, and `q_cool` the
convective and radiative cooling.  A trajectory gives these quantities as functions of time in
seconds, with the cooling a function of time and conductor temperature, so that the premises can
state what the cooling would be at a temperature that the conductor does not reach.  The units
are those of the program: temperatures in cK, resistance in nΩ/m, heat in nW/m, heat capacity in
nJ/(m·cK), wind speed in cm/s, irradiance in W/m², absorptivity times diameter in μm, and wind
directions, azimuths, and attack angles in tenths of a degree.

A wind direction and the azimuth of the conductor's critical span are bearings clockwise from
north.  The attack angle of a wind direction is its angle to the conductor's axis, folded into 0°
to 90°: `AttackAtLeast a φ θ` states that the direction `θ` lies at least `φ` from every direction
`a + 180° k` of the axis.  A snapshot's direction interval runs clockwise from its start over its
width, and `InArc` states that a direction lies in it modulo 360°.  `leastAttack` computes the
least attack angle over an interval, and `coolCoeff` looks up the largest coefficient of the
entries whose wind speed and attack angle are at most the bounds.

`ModelUntil` states the premises from the snapshot's time to a time `t`: the snapshot's bounds of
temperature, ambient, wind speed, wind direction, and irradiance; the heat balance with a right
derivative of the temperature; the bounds of resistance; solar heating at most the absorbed
irradiance; and the cooling table as lower bounds of the cooling at `T_max`.  `ShortUntil` adds
the premises of the short-term rule: cooling at least 0 at every temperature at or above ambient,
and a heat capacity at least the profile's bound. -/

namespace Demos.LineRating.Spec

/-- The conductor's limits and parameters, and its cooling table. -/
structure Profile where
  /-- Maximum conductor temperature, cK. -/
  tMax : ℕ
  /-- Resistance bound for conductor temperatures from `ambMin` to `tMax`, nΩ/m. -/
  resMax : ℕ
  /-- Absorptivity times diameter, μm. -/
  absorb : ℕ
  /-- Ambient range over which the cooling table holds, cK. -/
  ambMin : ℕ
  ambMax : ℕ
  /-- Window length, s. -/
  window : ℕ
  /-- Heat capacity bound, nJ/(m·cK). -/
  capMin : ℕ
  /-- Number of entries of the cooling table. -/
  entries : ℕ
  /-- Azimuth of the critical span's axis, tenths of a degree. -/
  azimuth : ℕ
  /-- Wind speed of entry `j`, cm/s. -/
  speed : ℕ → ℕ
  /-- Least attack angle of entry `j`, tenths of a degree. -/
  angle : ℕ → ℕ
  /-- Cooling coefficient of entry `j`, nW/(m·cK). -/
  coeff : ℕ → ℕ

/-- The sensor intervals of a snapshot, which the premises state over its window. -/
structure Snapshot where
  /-- Snapshot time `t_m`, s. -/
  time : ℕ
  /-- Conductor temperature bound at `time`, cK. -/
  tempHigh : ℕ
  /-- Ambient temperature interval, cK. -/
  ambLow : ℕ
  ambHigh : ℕ
  /-- Wind speed lower bound, cm/s. -/
  windLow : ℕ
  /-- Irradiance upper bound, W/m². -/
  irrHigh : ℕ
  /-- Start of the wind direction interval, tenths of a degree. -/
  dirStart : ℕ
  /-- Width of the wind direction interval, clockwise from its start, tenths of a degree. -/
  dirWidth : ℕ

/-- The direction `θ` lies in the interval that runs clockwise from `s` over the width `w`,
modulo 3,600 tenths of a degree. -/
def InArc (s w : ℕ) (θ : ℝ) : Prop :=
  ∃ k : ℤ, (s : ℝ) ≤ θ + 3600 * k ∧ θ + 3600 * k ≤ s + w

/-- The direction `θ` lies at least `φ` from every direction `a + 1800 k` of an axis of azimuth
`a`: its attack angle against the axis is at least `φ`. -/
def AttackAtLeast (a φ : ℕ) (θ : ℝ) : Prop :=
  ∀ k : ℤ, (φ : ℝ) ≤ |θ - a - 1800 * k|

/-- The least attack angle against an axis of azimuth `a` over the interval from `s` of width `w`.
With `d` the clockwise offset from `s` to the next direction of the axis, for a start at most
`a + 3600`, it is 0 when `d` is at most `w`, so that the interval contains a direction of the
axis, and otherwise the smaller of the distance `1800 - d` from `s` back to the previous direction
of the axis and the distance `d - w` from the interval's end to the next. -/
def leastAttack (a s w : ℕ) : ℕ :=
  let d := (a + 3600 - s) % 1800
  if d ≤ w then 0 else min (1800 - d) (d - w)

/-- The cooling coefficient at wind speed bound `v` and attack angle bound `φ`: the largest
coefficient of the entries whose speed is at most `v` and whose angle is at most `φ`, or 0 when
none is. -/
def coolCoeff (p : Profile) (v φ : ℕ) : ℕ :=
  Nat.fold p.entries
    (fun j _ h => if p.speed j ≤ v ∧ p.angle j ≤ φ then max h (p.coeff j) else h) 0

/-- Solar heating at the irradiance bound, nW/m. -/
def solarHigh (p : Profile) (q : Snapshot) : ℕ := 1000 * p.absorb * q.irrHigh

/-- Cooling at `T_max` at the wind speed bound, the least attack angle of the direction interval,
and the ambient bound, nW/m. -/
def heatOut (p : Profile) (q : Snapshot) : ℕ :=
  coolCoeff p q.windLow (leastAttack p.azimuth q.dirStart q.dirWidth) * (p.tMax - q.ambHigh)

/-- The steady-state test at current `i`: Joule heating at the resistance bound plus solar heating
stays below the cooling at `T_max`. -/
def Passes (p : Profile) (q : Snapshot) (i : ℕ) : Prop :=
  i ^ 2 * p.resMax + solarHigh p q < heatOut p q

/-- The start of the short-term rule's ramp: the larger of the conductor and ambient bounds. -/
def start (q : Snapshot) : ℕ := max q.tempHigh q.ambHigh

/-- The short-term test of current `i` for `d` seconds: `d = 0`, or the heating at the bounds
over `d` seconds stays below the heat that raises a capacity of `C_min` from the ramp's start to
`T_max`. -/
def ShortOk (p : Profile) (q : Snapshot) (i d : ℕ) : Prop :=
  d = 0 ∨ (i ^ 2 * p.resMax + solarHigh p q) * d < p.capMin * (p.tMax - start q)

/-- Conductor and weather quantities as functions of time in seconds. -/
structure Trajectory where
  /-- Conductor temperature, cK. -/
  temp : ℝ → ℝ
  /-- Right derivative of the conductor temperature, cK/s. -/
  rate : ℝ → ℝ
  /-- Conductor current, A. -/
  current : ℝ → ℝ
  /-- Ambient temperature, cK. -/
  ambient : ℝ → ℝ
  /-- Wind speed, cm/s. -/
  wind : ℝ → ℝ
  /-- Wind direction, the bearing from which the wind blows, as a vane reports it, in tenths of a
  degree clockwise from north.  The attack angle does not depend on the convention, but the
  direction premise compares the direction with the snapshot's interval in it. -/
  direction : ℝ → ℝ
  /-- Irradiance, W/m². -/
  irradiance : ℝ → ℝ
  /-- Solar heating, nW/m. -/
  solar : ℝ → ℝ
  /-- Resistance at a conductor temperature, nΩ/m. -/
  resistance : ℝ → ℝ
  /-- Convective and radiative cooling at a time and a conductor temperature, nW/m. -/
  cooling : ℝ → ℝ → ℝ
  /-- Heat capacity, nJ/(m·cK). -/
  capacity : ℝ

namespace Trajectory

/-- The premises of the model from the snapshot's time to `t`. -/
structure ModelUntil (x : Trajectory) (p : Profile) (q : Snapshot) (t : ℝ) : Prop where
  /-- The conductor temperature at the snapshot's time is at most the snapshot's bound. -/
  temp_start : x.temp q.time ≤ q.tempHigh
  /-- The conductor temperature is continuous. -/
  continuous : ContinuousOn x.temp (Set.Icc (q.time : ℝ) t)
  /-- `rate` is the right derivative of the temperature. -/
  deriv : ∀ u ∈ Set.Ico (q.time : ℝ) t, HasDerivWithinAt x.temp (x.rate u) (Set.Ici u) u
  /-- The heat balance. -/
  balance : ∀ u ∈ Set.Ico (q.time : ℝ) t, x.capacity * x.rate u =
    x.current u ^ 2 * x.resistance (x.temp u) + x.solar u - x.cooling u (x.temp u)
  /-- The heat capacity is positive. -/
  capacity : 0 < x.capacity
  /-- The resistance lies between 0 and its bound from the table's least ambient to `T_max`. -/
  resistance : ∀ T ∈ Set.Icc (p.ambMin : ℝ) p.tMax,
    0 ≤ x.resistance T ∧ x.resistance T ≤ p.resMax
  /-- The ambient temperature lies in the snapshot's interval. -/
  ambient : ∀ u ∈ Set.Icc (q.time : ℝ) t,
    (q.ambLow : ℝ) ≤ x.ambient u ∧ x.ambient u ≤ q.ambHigh
  /-- The wind speed is at least the snapshot's bound. -/
  wind : ∀ u ∈ Set.Icc (q.time : ℝ) t, (q.windLow : ℝ) ≤ x.wind u
  /-- The wind direction lies in the snapshot's interval. -/
  direction : ∀ u ∈ Set.Icc (q.time : ℝ) t, InArc q.dirStart q.dirWidth (x.direction u)
  /-- The irradiance is at most the snapshot's bound. -/
  irradiance : ∀ u ∈ Set.Icc (q.time : ℝ) t, x.irradiance u ≤ q.irrHigh
  /-- Solar heating is at most the absorbed irradiance: 1,000 nW/m per μm of `αD` per W/m². -/
  solar : ∀ u ∈ Set.Icc (q.time : ℝ) t, x.solar u ≤ 1000 * p.absorb * x.irradiance u
  /-- At wind speeds at least an entry's speed, attack angles at least its angle, and ambient
  temperatures in the table's range, the cooling at `T_max` is at least the entry's coefficient
  times the difference from ambient. -/
  cooling : ∀ j < p.entries, ∀ u ∈ Set.Icc (q.time : ℝ) t, (p.speed j : ℝ) ≤ x.wind u →
    AttackAtLeast p.azimuth (p.angle j) (x.direction u) →
    (p.ambMin : ℝ) ≤ x.ambient u → x.ambient u ≤ p.ambMax →
    (p.coeff j : ℝ) * (p.tMax - x.ambient u) ≤ x.cooling u p.tMax

/-- The premises of the short-term rule beyond `ModelUntil`. -/
structure ShortUntil (x : Trajectory) (p : Profile) (q : Snapshot) (t : ℝ) : Prop
    extends ModelUntil x p q t where
  /-- Cooling is at least 0 at every conductor temperature at or above ambient. -/
  cooling_nonneg : ∀ u ∈ Set.Icc (q.time : ℝ) t, ∀ T, x.ambient u ≤ T → 0 ≤ x.cooling u T
  /-- The heat capacity is at least the profile's bound. -/
  capacity_low : (p.capMin : ℝ) ≤ x.capacity

/-- The current stays within `i` in magnitude from the snapshot's time to `t`. -/
def Carries (x : Trajectory) (q : Snapshot) (i : ℕ) (t : ℝ) : Prop :=
  ∀ u ∈ Set.Icc (q.time : ℝ) t, |x.current u| ≤ i

end Trajectory

end Demos.LineRating.Spec
