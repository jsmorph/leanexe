module

public import Demos.LineRating.Line
public import Demos.LineRating.Rate

@[expose] public section

/-! The line rating authorizer under the test line's profile table.  `line_valid` proves that the
table satisfies the profile's validity condition, and `line_low_wind` that the table gives no
credit for the attack angle at wind speed bounds below 0.5 m/s.  `rate_sound` states that an
accepted rating keeps the conductor at or below `T_max` for every trajectory that meets the
model's premises and carries at most the rating, `rate_rating` that the rating passes the
steady-state test and is the largest current below `2 ^ 14` A that does, and `rate_admits` that
the premises can hold.
`short_sound`, `short_duration`, and `short_admits` state the same of the short-term duration. -/

namespace Demos.LineRating.Theorems

open Spec Words Rate Set

theorem line_valid : LineValid line := by
  constructor <;> decide +kernel

/-- At a wind speed bound below 50 cm/s, the test line's cooling coefficient at every attack angle
bound is the coefficient at an attack angle of 0. -/
theorem line_low_wind {v : ℕ} (hv : v < 50) (φ : ℕ) :
    Spec.coolCoeff (profileOf line) v φ = Spec.coolCoeff (profileOf line) v 0 := by
  have htab : ∀ j < (profileOf line).entries, (profileOf line).speed j < 50 →
      (profileOf line).angle j = 0 := by
    decide +kernel
  exact coolCoeff_angle_zero (fun j hj hs => htab j hj (by omega)) φ

/-- The authorizer returns a rating exactly when the input is valid, the conductor's bound is at
most `T_max`, and current 0 passes the steady-state test. -/
theorem rate_iff {xs : Array UInt64} : (rate xs).status = .accepted ↔
    xs.size.toUInt64 = 9 ∧ InputValid line xs ∧
      (snapshotOf xs).tempHigh ≤ (profileOf line).tMax ∧
      Passes (profileOf line) (snapshotOf xs) 0 :=
  rateWith_iff line_valid

/-- An accepted rating passes the steady-state test, lies below `2 ^ 14` A, is at least every
current below `2 ^ 14` A that passes, and expires at the end of the window. -/
theorem rate_rating {xs : Array UInt64} (h : (rate xs).status = .accepted) :
    Passes (profileOf line) (snapshotOf xs) (rate xs).rating.toNat ∧
      (rate xs).rating.toNat < 2 ^ 14 ∧
      (∀ i < 2 ^ 14, Passes (profileOf line) (snapshotOf xs) i → i ≤ (rate xs).rating.toNat) ∧
      (rate xs).expiry.toNat = (snapshotOf xs).time + (profileOf line).window :=
  rateWith_rating line_valid h

/-- Every trajectory that meets the model's premises until `t` and carries at most an accepted
rating stays at or below `T_max` at every time from the snapshot's time to `t`. -/
theorem rate_sound {xs : Array UInt64} (h : (rate xs).status = .accepted) {x : Trajectory}
    {t : ℝ} (hx : x.ModelUntil (profileOf line) (snapshotOf xs) t)
    (hI : x.Carries (snapshotOf xs) (rate xs).rating.toNat t) :
    ∀ u ∈ Icc ((snapshotOf xs).time : ℝ) t, x.temp u ≤ (profileOf line).tMax :=
  rateWith_sound line_valid h hx hI

theorem input_admits {xs : Array UInt64} (hv : InputValid line xs) (t : ℝ) :
    ∃ x : Trajectory, x.ShortUntil (profileOf line) (snapshotOf xs) t ∧
      ∀ i, x.Carries (snapshotOf xs) i t :=
  inputValid_admits line_valid hv t

/-- For an accepted rating and every time `t`, some trajectory meets the model's premises until
`t` and carries at most the rating, so `rate_sound` is not vacuous. -/
theorem rate_admits {xs : Array UInt64} (h : (rate xs).status = .accepted) (t : ℝ) :
    ∃ x : Trajectory, x.ModelUntil (profileOf line) (snapshotOf xs) t ∧
      x.Carries (snapshotOf xs) (rate xs).rating.toNat t := by
  obtain ⟨_, hv, _, _⟩ := rate_iff.mp h
  obtain ⟨x, hx, hc⟩ := input_admits hv t
  exact ⟨x, hx.toModelUntil, hc _⟩

/-- The short-term rule returns a duration exactly when the input of ten words is valid, the
proposed current lies below `2 ^ 14` A, and the conductor's bound is at most `T_max`. -/
theorem short_iff {xs : Array UInt64} : (short xs).status = .accepted ↔
    xs.size.toUInt64 = 10 ∧ InputValid line xs ∧ currentOf xs < 2 ^ 14 ∧
      (snapshotOf xs).tempHigh ≤ (profileOf line).tMax :=
  shortWith_iff

/-- An accepted duration passes the short-term test, lies within the window, is at least every
duration within the window that passes, and ends at the snapshot's time plus the duration. -/
theorem short_duration {xs : Array UInt64} (h : (short xs).status = .accepted) :
    ShortOk (profileOf line) (snapshotOf xs) (currentOf xs) (short xs).duration.toNat ∧
      (short xs).duration.toNat ≤ (profileOf line).window ∧
      (∀ e ≤ (profileOf line).window, ShortOk (profileOf line) (snapshotOf xs) (currentOf xs) e →
        e ≤ (short xs).duration.toNat) ∧
      (short xs).ends.toNat = (snapshotOf xs).time + (short xs).duration.toNat :=
  shortWith_duration line_valid h

/-- Every trajectory that meets the short-term premises until `t`, no later than the end of an
accepted duration, and carries at most the proposed current stays at or below `T_max` at every
time from the snapshot's time to `t`. -/
theorem short_sound {xs : Array UInt64} (h : (short xs).status = .accepted) {x : Trajectory}
    {t : ℝ} (ht : t ≤ (snapshotOf xs).time + (short xs).duration.toNat)
    (hx : x.ShortUntil (profileOf line) (snapshotOf xs) t)
    (hI : x.Carries (snapshotOf xs) (currentOf xs) t) :
    ∀ u ∈ Icc ((snapshotOf xs).time : ℝ) t, x.temp u ≤ (profileOf line).tMax :=
  shortWith_sound line_valid h ht hx hI

/-- For an accepted duration and every time `t`, some trajectory meets the short-term premises
until `t` and carries at most the proposed current, so `short_sound` is not vacuous. -/
theorem short_admits {xs : Array UInt64} (h : (short xs).status = .accepted) (t : ℝ) :
    ∃ x : Trajectory, x.ShortUntil (profileOf line) (snapshotOf xs) t ∧
      x.Carries (snapshotOf xs) (currentOf xs) t := by
  obtain ⟨_, hv, _, _⟩ := short_iff.mp h
  obtain ⟨x, hx, hc⟩ := input_admits hv t
  exact ⟨x, hx, hc _⟩

end Demos.LineRating.Theorems
