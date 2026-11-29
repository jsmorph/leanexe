module

public import Demos.LineRating.NetworkGrid
public import Demos.LineRating.NetworkCheck
public import Demos.LineRating.Theorems

@[expose] public section

/-! The network check under the test grid, and its composition with the line rating authorizer.
`grid_valid` proves that the table satisfies the grid's validity condition.  `check_iff`,
`check_overload`, and `check_sound` state the check's acceptance condition, the line that it
names on an overload, and the bound of every line's DC flow by its limit for every injection in
an accepted box.  `network_safe` states that when each line of the test grid is a test line whose
rating `rate` accepted, and each line's limit in an accepted box, converted to amperes by a factor
`κ` that bounds the line's current by its flow, is at most that rating, every line's conductor
stays at or below `T_max` for every injection in the box. -/

namespace Demos.LineRating.Network.Theorems

open _root_.Demos.LineRating.Network.Spec _root_.Demos.LineRating.Network.Words Set
open Demos.LineRating.Spec (Trajectory)

theorem grid_valid : GridValid grid := by
  constructor <;> decide +kernel

theorem grid_lines : (gridOf grid).lines = 5 := rfl

/-- The check accepts exactly when the input has `1 + 2K + L` words, is valid, and keeps every
line secure. -/
theorem check_iff {xs : Array UInt64} : (check xs).status = .accepted ↔
    xs.size.toUInt64 = 1 + 2 * word grid 2 + word grid 1 ∧ BoxValid grid xs ∧
      Secure (gridOf grid) (boxOf grid xs) :=
  checkWith_iff grid_valid

/-- A rejection for overload names the least line that is not secure. -/
theorem check_overload {xs : Array UInt64} (h : (check xs).status = .overload) :
    (check xs).line.toNat < 5 ∧
      ¬ LineSecure (gridOf grid) (boxOf grid xs) (check xs).line.toNat ∧
      ∀ l < (check xs).line.toNat, LineSecure (gridOf grid) (boxOf grid xs) l :=
  checkWith_overload grid_valid h

/-- An accepted box keeps every line's DC flow within its limit for every injection in the
box. -/
theorem check_sound {xs : Array UInt64} (h : (check xs).status = .accepted) {p : ℕ → ℝ}
    (hp : InBox (gridOf grid) (boxOf grid xs) p) :
    ∀ l < 5, |flow (gridOf grid) p l| ≤ (boxOf grid xs).limit l :=
  checkWith_sound grid_valid h hp

/-- Every line of the test grid stays at or below the test line's `T_max` at every time up to
`t`, when the check accepted the box `xs`, each line `l` has a rating that `rate` accepted for its
snapshot `ys l`, its limit times `κ` is at most that rating, its current is at most `κ` times its
DC flow in magnitude, the injections lie in the box, and its trajectory meets the model's
premises.  Every line takes the test line's profile, so the premises state each line's cooling
against the test line's azimuth of 77°. -/
theorem network_safe {xs : Array UInt64} (h : (check xs).status = .accepted)
    {ys : ℕ → Array UInt64} (hr : ∀ l < 5, (rate (ys l)).status = .accepted)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hlim : ∀ l < 5, κ * (boxOf grid xs).limit l ≤ (rate (ys l)).rating.toNat)
    {X : ℕ → Trajectory} {inj : ℝ → ℕ → ℝ} {t : ℝ}
    (hx : ∀ l < 5,
      (X l).ModelUntil (LineRating.Words.profileOf line) (LineRating.Words.snapshotOf (ys l)) t)
    (hcur : ∀ l < 5, ∀ u ∈ Icc ((LineRating.Words.snapshotOf (ys l)).time : ℝ) t,
      |(X l).current u| ≤ κ * |flow (gridOf grid) (inj u) l|)
    (hinj : ∀ l < 5, ∀ u ∈ Icc ((LineRating.Words.snapshotOf (ys l)).time : ℝ) t,
      InBox (gridOf grid) (boxOf grid xs) (inj u)) :
    ∀ l < 5, ∀ u ∈ Icc ((LineRating.Words.snapshotOf (ys l)).time : ℝ) t,
      (X l).temp u ≤ (LineRating.Words.profileOf line).tMax := by
  have hsec := (check_iff.mp h).2.2
  refine secure_lines_safe (g := gridOf grid) hsec (P := fun _ => LineRating.Words.profileOf line)
    (Q := fun l => LineRating.Words.snapshotOf (ys l)) (r := fun l => (rate (ys l)).rating.toNat)
    (κ := fun _ => κ) (X := X) (inj := inj)
    (fun l hl => (LineRating.Theorems.rate_rating (hr l hl)).1)
    (fun l hl => (LineRating.Theorems.rate_iff.mp (hr l hl)).2.2.1)
    (fun l hl => (LineRating.Theorems.rate_iff.mp (hr l hl)).2.1.ambRange)
    hx (fun l hl => ⟨hκ, hlim l hl⟩) hcur hinj

end Demos.LineRating.Network.Theorems
