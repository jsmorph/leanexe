module

public import Demos.LineRating.Line
public import Demos.LineRating.Rate

@[expose] public section

/-! The line rating authorizer under the test lines' profile table.  `lineProfile k` is the profile
of line `k`, and every theorem states its premises and results under the profile of the line that
the input names.  `line_valid` proves that the table satisfies the profile's validity condition,
`line_count` and `line_azimuths` state its six lines and their azimuths, and `line_low_wind` that
the table gives no credit for the attack angle at wind speed bounds below 0.5 m/s.  `rate_sound`
states that an accepted rating keeps the conductor at or below `T_max` for every trajectory that
meets the model's premises and carries at most the rating, `rate_rating` that the rating passes
the steady-state test and is the largest current below `2 ^ 14` A that does, and `rate_admits`
that the premises can hold.  `short_sound`, `short_duration`, and `short_admits` state the same of
the short-term duration, and `lineProfile_eq` that the lines' profiles differ in the azimuth
alone. -/

namespace Demos.LineRating.Theorems

open Spec Words Rate Set

/-- The profile of test line `k`: the Drake conductor and its cooling table, with the azimuth of
line `k`'s critical span. -/
abbrev lineProfile (k : ℕ) : Profile := profileOf line k

theorem line_valid : LineValid line := by
  constructor <;> decide +kernel

/-- The test lines' profiles differ from line 4's in the azimuth alone. -/
theorem lineProfile_eq (k : ℕ) :
    lineProfile k = { lineProfile 4 with azimuth := (lineProfile k).azimuth } :=
  profileOf_eq line k 4

/-- The table holds six lines. -/
theorem line_count : (line)[9]!.toNat = 6 := by
  decide +kernel

/-- The azimuths of the six lines' critical spans, in tenths of a degree, those of the lines 4–5,
4–6, 5–7, 6–9, 7–8, and 8–9 of the console's WSCC grid in that order. -/
theorem line_azimuths :
    (lineProfile 0).azimuth = 1170 ∧ (lineProfile 1).azimuth = 670 ∧
      (lineProfile 2).azimuth = 1640 ∧ (lineProfile 3).azimuth = 130 ∧
      (lineProfile 4).azimuth = 770 ∧ (lineProfile 5).azimuth = 1050 := by
  decide +kernel

/-- At a wind speed bound below 50 cm/s, each test line's cooling coefficient at every attack
angle bound is the coefficient at an attack angle of 0. -/
theorem line_low_wind {v : ℕ} (hv : v < 50) (k φ : ℕ) :
    Spec.coolCoeff (lineProfile k) v φ = Spec.coolCoeff (lineProfile k) v 0 :=
  lowWind_of (by decide +kernel) hv k φ

/-- The authorizer returns a rating exactly when the input is valid, the conductor's bound is at
most `T_max`, and current 0 passes the steady-state test under the profile of the line that the
input names. -/
theorem rate_iff {xs : Array UInt64} : (rate xs).status = .accepted ↔
    xs.size.toUInt64 = 10 ∧ InputValid line xs ∧
      (snapshotOf xs).tempHigh ≤ (lineProfile (lineOf xs)).tMax ∧
      Passes (lineProfile (lineOf xs)) (snapshotOf xs) 0 :=
  rateWith_iff line_valid

/-- An accepted rating passes the steady-state test, lies below `2 ^ 14` A, is at least every
current below `2 ^ 14` A that passes, and expires at the end of the window. -/
theorem rate_rating {xs : Array UInt64} (h : (rate xs).status = .accepted) :
    Passes (lineProfile (lineOf xs)) (snapshotOf xs) (rate xs).rating.toNat ∧
      (rate xs).rating.toNat < 2 ^ 14 ∧
      (∀ i < 2 ^ 14, Passes (lineProfile (lineOf xs)) (snapshotOf xs) i →
        i ≤ (rate xs).rating.toNat) ∧
      (rate xs).expiry.toNat = (snapshotOf xs).time + (lineProfile (lineOf xs)).window :=
  rateWith_rating line_valid h

/-- Every trajectory that meets the model's premises until `t` under the profile of the line that
the input names and carries at most an accepted rating stays at or below `T_max` at every time
from the snapshot's time to `t`. -/
theorem rate_sound {xs : Array UInt64} (h : (rate xs).status = .accepted) {x : Trajectory}
    {t : ℝ} (hx : x.ModelUntil (lineProfile (lineOf xs)) (snapshotOf xs) t)
    (hI : x.Carries (snapshotOf xs) (rate xs).rating.toNat t) :
    ∀ u ∈ Icc ((snapshotOf xs).time : ℝ) t, x.temp u ≤ (lineProfile (lineOf xs)).tMax :=
  rateWith_sound line_valid h hx hI

/-- For a valid input and every time `t`, some trajectory meets the short-term premises under the
named line's profile until `t` and carries no current. -/
theorem input_admits {xs : Array UInt64} (hv : InputValid line xs) (t : ℝ) :
    ∃ x : Trajectory, x.ShortUntil (lineProfile (lineOf xs)) (snapshotOf xs) t ∧
      ∀ i, x.Carries (snapshotOf xs) i t :=
  inputValid_admits line_valid hv t

/-- For an accepted rating and every time `t`, some trajectory meets the model's premises until
`t` and carries at most the rating, so `rate_sound` is not vacuous. -/
theorem rate_admits {xs : Array UInt64} (h : (rate xs).status = .accepted) (t : ℝ) :
    ∃ x : Trajectory, x.ModelUntil (lineProfile (lineOf xs)) (snapshotOf xs) t ∧
      x.Carries (snapshotOf xs) (rate xs).rating.toNat t := by
  obtain ⟨_, hv, _, _⟩ := rate_iff.mp h
  obtain ⟨x, hx, hc⟩ := input_admits hv t
  exact ⟨x, hx.toModelUntil, hc _⟩

/-- The short-term rule returns a duration exactly when the input of eleven words is valid, the
proposed current lies below `2 ^ 14` A, and the conductor's bound is at most `T_max`. -/
theorem short_iff {xs : Array UInt64} : (short xs).status = .accepted ↔
    xs.size.toUInt64 = 11 ∧ InputValid line xs ∧ currentOf xs < 2 ^ 14 ∧
      (snapshotOf xs).tempHigh ≤ (lineProfile (lineOf xs)).tMax :=
  shortWith_iff

/-- An accepted duration passes the short-term test, lies within the window, is at least every
duration within the window that passes, and ends at the snapshot's time plus the duration. -/
theorem short_duration {xs : Array UInt64} (h : (short xs).status = .accepted) :
    ShortOk (lineProfile (lineOf xs)) (snapshotOf xs) (currentOf xs) (short xs).duration.toNat ∧
      (short xs).duration.toNat ≤ (lineProfile (lineOf xs)).window ∧
      (∀ e ≤ (lineProfile (lineOf xs)).window,
        ShortOk (lineProfile (lineOf xs)) (snapshotOf xs) (currentOf xs) e →
          e ≤ (short xs).duration.toNat) ∧
      (short xs).ends.toNat = (snapshotOf xs).time + (short xs).duration.toNat :=
  shortWith_duration line_valid h

/-- Every trajectory that meets the short-term premises until `t` under the profile of the line
that the input names, no later than the end of an accepted duration, and carries at most the
proposed current stays at or below `T_max` at every time from the snapshot's time to `t`. -/
theorem short_sound {xs : Array UInt64} (h : (short xs).status = .accepted) {x : Trajectory}
    {t : ℝ} (ht : t ≤ (snapshotOf xs).time + (short xs).duration.toNat)
    (hx : x.ShortUntil (lineProfile (lineOf xs)) (snapshotOf xs) t)
    (hI : x.Carries (snapshotOf xs) (currentOf xs) t) :
    ∀ u ∈ Icc ((snapshotOf xs).time : ℝ) t, x.temp u ≤ (lineProfile (lineOf xs)).tMax :=
  shortWith_sound line_valid h ht hx hI

/-- For an accepted duration and every time `t`, some trajectory meets the short-term premises
until `t` and carries at most the proposed current, so `short_sound` is not vacuous. -/
theorem short_admits {xs : Array UInt64} (h : (short xs).status = .accepted) (t : ℝ) :
    ∃ x : Trajectory, x.ShortUntil (lineProfile (lineOf xs)) (snapshotOf xs) t ∧
      x.Carries (snapshotOf xs) (currentOf xs) t := by
  obtain ⟨_, hv, _, _⟩ := short_iff.mp h
  obtain ⟨x, hx, hc⟩ := input_admits hv t
  exact ⟨x, hx, hc _⟩

end Demos.LineRating.Theorems
