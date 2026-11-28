module

public import Demos.LineRating.Line
import all Init.Data.Nat.Fold

@[expose] public section

/-! The worked example of `Demos/LineRating/README.md`, evaluated by the kernel under the test
line's profile table.  Temperatures are in cK, 27,315 cK being 0 °C, wind speeds in cm/s, and
irradiance in W/m².  `tests/linerating/ieee738.py rate` and `short` give the same decisions. -/

namespace Demos.LineRating.Examples

/-- A summer afternoon: conductor at most 60 °C, ambient 35 to 40 °C, wind at least 0.61 m/s,
irradiance at most 1,000 W/m².  The rating is 778 A, and expires 900 s after the snapshot. -/
theorem example_summer :
    rate #[1, 1800000000, 33315, 30815, 31315, 61, 1000] = ⟨.accepted, 778, 1800000900⟩ := by
  decide +kernel

/-- A cold, windy day: conductor at most 20 °C, ambient 0 to 5 °C, wind at least 3 m/s,
irradiance at most 300 W/m².  The rating is 1,307 A. -/
theorem example_cold :
    rate #[1, 0, 29315, 27315, 27815, 300, 300] = ⟨.accepted, 1307, 900⟩ := by
  decide +kernel

/-- Calm night: ambient 0 to 5 °C, no wind credit, no sun.  The rating is 1,156 A. -/
theorem example_calm :
    rate #[1, 0, 29315, 27315, 27815, 0, 0] = ⟨.accepted, 1156, 900⟩ := by
  decide +kernel

/-- A conductor bound of 101 °C, above `T_max`, gives no rating. -/
theorem example_hot :
    (rate #[1, 0, 37415, 30815, 31315, 61, 1000]).status = .hot := by
  decide +kernel

/-- An ambient bound of 55 °C, outside the cooling table's range, gives no rating. -/
theorem example_ambient :
    (rate #[1, 0, 33315, 30815, 32815, 61, 1000]).status = .ambient := by
  decide +kernel

/-- An input of eight words gives no rating. -/
theorem example_length :
    (rate #[1, 0, 33315, 30815, 31315, 61, 1000, 0]).status = .length := by
  decide +kernel

/-- On the summer afternoon, 1,300 A from a conductor at most 60 °C is allowed for 286 s. -/
theorem example_short :
    short #[1, 0, 33315, 30815, 31315, 61, 1000, 1300] = ⟨.accepted, 286, 286⟩ := by
  decide +kernel

/-- From a conductor at most 90 °C, the same current is allowed for 71 s. -/
theorem example_short_warm :
    short #[1, 0, 36315, 30815, 31315, 61, 1000, 1300] = ⟨.accepted, 71, 71⟩ := by
  decide +kernel

/-- From a conductor at `T_max`, no time is allowed. -/
theorem example_short_full :
    short #[1, 0, 37315, 30815, 31315, 61, 1000, 1300] = ⟨.accepted, 0, 0⟩ := by
  decide +kernel

/-- With no current and no sun, the whole window is allowed. -/
theorem example_short_idle :
    short #[1, 0, 29315, 27315, 27815, 300, 0, 0] = ⟨.accepted, 900, 900⟩ := by
  decide +kernel

/-- A proposed current of `2 ^ 14` A is out of range. -/
theorem example_short_range :
    (short #[1, 0, 33315, 30815, 31315, 61, 1000, 16384]).status = .range := by
  decide +kernel

end Demos.LineRating.Examples
