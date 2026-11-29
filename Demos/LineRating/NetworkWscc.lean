module

public import Demos.LineRating.NetworkTheorems

@[expose] public section

/-! The network check under the WSCC 9-bus grid.  `wscc_valid` proves that the table satisfies the
grid's validity condition, and `checkWscc_iff`, `checkWscc_overload`, and `checkWscc_sound`
restate the test grid's theorems for the table `wscc`. -/

namespace Demos.LineRating.Network.Wscc

open _root_.Demos.LineRating.Network.Spec _root_.Demos.LineRating.Network.Words

theorem wscc_valid : GridValid wscc := by
  constructor <;> decide +kernel

theorem wscc_lines : (gridOf wscc).lines = 9 := rfl

theorem wscc_buses : (gridOf wscc).buses = 8 := rfl

/-- The check accepts exactly when the input has 26 words, is valid, and keeps every line
secure. -/
theorem checkWscc_iff {xs : Array UInt64} : (checkWscc xs).status = .accepted ↔
    xs.size.toUInt64 = 26 ∧ BoxValid wscc xs ∧ Secure (gridOf wscc) (boxOf wscc xs) :=
  checkWith_iff wscc_valid

/-- A rejection for overload names the least line that is not secure. -/
theorem checkWscc_overload {xs : Array UInt64} (h : (checkWscc xs).status = .overload) :
    (checkWscc xs).line.toNat < 9 ∧
      ¬ LineSecure (gridOf wscc) (boxOf wscc xs) (checkWscc xs).line.toNat ∧
      ∀ l < (checkWscc xs).line.toNat, LineSecure (gridOf wscc) (boxOf wscc xs) l :=
  checkWith_overload wscc_valid h

/-- An accepted box keeps every line's flow in the table's model within its limit for every
injection in the box. -/
theorem checkWscc_sound {xs : Array UInt64} (h : (checkWscc xs).status = .accepted)
    {p : ℕ → ℝ} (hp : InBox (gridOf wscc) (boxOf wscc xs) p) :
    ∀ l < 9, |flow (gridOf wscc) p l| ≤ (boxOf wscc xs).limit l :=
  checkWith_sound wscc_valid h hp

end Demos.LineRating.Network.Wscc
