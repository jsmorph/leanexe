module

public import Demos.LineRating.Line
import all Init.Data.Nat.Fold

@[expose] public section

/-! The worked example of `Demos/LineRating/README.md`, evaluated by the kernel under the test
lines' profile table.  Temperatures are in cK, 27,315 cK being 0 °C, wind speeds in cm/s,
irradiance in W/m², and wind directions in tenths of a degree.  The examples name line 4, 7–8,
the test line of layout version 2, unless they state another.  The examples from
`example_summer` to `example_short_range` give the interval of every direction, from 0° over
360°, so that the attack angle is 0.
`tests/linerating/ieee738.py rate` and `short` give the same decisions. -/

namespace Demos.LineRating.Examples

/-- A summer afternoon: conductor at most 60 °C, ambient 35 to 40 °C, wind at least 0.61 m/s,
irradiance at most 1,000 W/m².  The rating is 778 A, and expires 900 s after the snapshot. -/
theorem example_summer :
    rate #[3, 1800000000, 33315, 30815, 31315, 61, 1000, 0, 3600, 4] =
      ⟨.accepted, 778, 1800000900⟩ := by
  decide +kernel

/-- A cold, windy day: conductor at most 20 °C, ambient 0 to 5 °C, wind at least 3 m/s,
irradiance at most 300 W/m².  The rating is 1,307 A. -/
theorem example_cold :
    rate #[3, 0, 29315, 27315, 27815, 300, 300, 0, 3600, 4] = ⟨.accepted, 1307, 900⟩ := by
  decide +kernel

/-- Calm night: ambient 0 to 5 °C, no wind credit, no sun.  The rating is 1,156 A. -/
theorem example_calm :
    rate #[3, 0, 29315, 27315, 27815, 0, 0, 0, 3600, 4] = ⟨.accepted, 1156, 900⟩ := by
  decide +kernel

/-- A conductor bound of 101 °C, above `T_max`, gives no rating. -/
theorem example_hot :
    (rate #[3, 0, 37415, 30815, 31315, 61, 1000, 0, 3600, 4]).status = .hot := by
  decide +kernel

/-- An ambient bound of 55 °C, outside the cooling table's range, gives no rating. -/
theorem example_ambient :
    (rate #[3, 0, 33315, 30815, 32815, 61, 1000, 0, 3600, 4]).status = .ambient := by
  decide +kernel

/-- An input of eleven words gives no rating. -/
theorem example_length :
    (rate #[3, 0, 33315, 30815, 31315, 61, 1000, 0, 3600, 4, 0]).status = .length := by
  decide +kernel

/-- On the summer afternoon, 1,300 A from a conductor at most 60 °C is allowed for 286 s. -/
theorem example_short :
    short #[3, 0, 33315, 30815, 31315, 61, 1000, 0, 3600, 4, 1300] = ⟨.accepted, 286, 286⟩ := by
  decide +kernel

/-- From a conductor at most 90 °C, the same current is allowed for 71 s. -/
theorem example_short_warm :
    short #[3, 0, 36315, 30815, 31315, 61, 1000, 0, 3600, 4, 1300] = ⟨.accepted, 71, 71⟩ := by
  decide +kernel

/-- From a conductor at `T_max`, no time is allowed. -/
theorem example_short_full :
    short #[3, 0, 37315, 30815, 31315, 61, 1000, 0, 3600, 4, 1300] = ⟨.accepted, 0, 0⟩ := by
  decide +kernel

/-- With no current and no sun, the whole window is allowed. -/
theorem example_short_idle :
    short #[3, 0, 29315, 27315, 27815, 300, 0, 0, 3600, 4, 0] = ⟨.accepted, 900, 900⟩ := by
  decide +kernel

/-- A proposed current of `2 ^ 14` A is out of range. -/
theorem example_short_range :
    (short #[3, 0, 33315, 30815, 31315, 61, 1000, 0, 3600, 4, 16384]).status = .range := by
  decide +kernel

/-- A direction interval that starts at 360°, outside the range, gives no rating. -/
theorem example_direction_range :
    (rate #[3, 0, 33315, 30815, 31315, 61, 1000, 3600, 0, 4]).status = .range := by
  decide +kernel

/-- A direction interval wider than 360° is out of range. -/
theorem example_width_range :
    (rate #[3, 0, 33315, 30815, 31315, 61, 1000, 0, 3601, 4]).status = .range := by
  decide +kernel

/-- The console's default scenario at 16:45, on line 4, 7–8, whose critical span has the azimuth
77°: conductor at most 70 °C, an assumed bound, and ambient 35.6 to 37.4 °C, wind at
least 0.6 m/s, and irradiance at most 709 W/m², the scenario's weather from 16:45 to 17:00 with
the console's sensor margins and no noise.  The interval is the Hollis vane's faulty reading of
336°, 90° off the true wind, widened by 25° on each side without the forecast's range, which the
console's rule would add: from 311° clockwise to 1°, which lies at least 54° from the axis.  The
table's entry for 0.6 m/s and 50° gives 959 A. -/
theorem example_cross :
    rate #[3, 60300, 34315, 30875, 31055, 60, 709, 3110, 500, 4] = ⟨.accepted, 959, 61200⟩ := by
  decide +kernel

/-- The same window with the true wind of 246°: the interval from 221° to 271° contains the
reverse of the azimuth, 257°, so the attack angle is 0, and the rating is 843 A. -/
theorem example_axis :
    rate #[3, 60300, 34315, 30875, 31055, 60, 709, 2210, 500, 4] = ⟨.accepted, 843, 61200⟩ := by
  decide +kernel

/-- A line index of 6, beyond the table's six lines, gives no rating. -/
theorem example_line_range :
    (rate #[3, 60300, 34315, 30875, 31055, 60, 709, 3110, 500, 6]).status = .line := by
  decide +kernel

/-- The same weather rates lines differently through their azimuths.  On line 1, 4–6, whose axis
runs at 67° and 247°, the faulty interval of `example_cross`, from 311° to 1°, lies at least 64°
from the axis, and the table's entry for 0.6 m/s and 60° gives 975 A.  On line 2, 5–7, whose axis
runs at 164° and 344°, the interval contains 344°, so the attack angle is 0 and the rating is
843 A, that of the interval of every direction.  The interval of `example_axis`, from 221° to
271°, lies at least 57° from the axis of line 2, and the entry for 0.6 m/s and 50° gives
959 A. -/
theorem example_lines :
    rate #[3, 60300, 34315, 30875, 31055, 60, 709, 3110, 500, 1] = ⟨.accepted, 975, 61200⟩ ∧
      rate #[3, 60300, 34315, 30875, 31055, 60, 709, 3110, 500, 2] = ⟨.accepted, 843, 61200⟩ ∧
      rate #[3, 60300, 34315, 30875, 31055, 60, 709, 2210, 500, 2] = ⟨.accepted, 959, 61200⟩ := by
  decide +kernel

/-- The faulty interval on lines 0, 3, and 5, 4–5 at 117°, 6–9 at 13°, and 8–9 at 105°, which
lies at least 14°, 12°, and 26° from their axes. -/
theorem example_lines_rest :
    rate #[3, 60300, 34315, 30875, 31055, 60, 709, 3110, 500, 0] = ⟨.accepted, 846, 61200⟩ ∧
      rate #[3, 60300, 34315, 30875, 31055, 60, 709, 3110, 500, 3] = ⟨.accepted, 846, 61200⟩ ∧
      rate #[3, 60300, 34315, 30875, 31055, 60, 709, 3110, 500, 5] = ⟨.accepted, 858, 61200⟩ := by
  decide +kernel

/-- The line index is checked before the ambient interval: an index of 6 with an ambient bound of
55 °C gives `line`, and the short-term rule checks the index as well. -/
theorem example_line_order :
    (rate #[3, 0, 33315, 30815, 32815, 61, 1000, 0, 3600, 6]).status = .line ∧
      (short #[3, 0, 33315, 30815, 31315, 61, 1000, 0, 3600, 6, 1300]).status = .line := by
  decide +kernel

/-- Against an azimuth of 0°, the interval from 359.9° over 0.2° contains the axis. -/
theorem example_attack_zero :
    attack #[3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] #[3, 0, 0, 0, 0, 0, 0, 3599, 2, 0] = 0 := by
  decide +kernel

/-- Against an azimuth of 0°, the interval from 350° to 355° lies at least 5° from the axis. -/
theorem example_attack_wrap :
    attack #[3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] #[3, 0, 0, 0, 0, 0, 0, 3500, 50, 0] = 50 := by
  decide +kernel

/-- Against an azimuth of 179.9°, whose reverse is 359.9°, the interval from 0° to 10° lies at
least 0.1° from the axis. -/
theorem example_attack_reverse :
    attack #[3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1799] #[3, 0, 0, 0, 0, 0, 0, 0, 100, 0] = 1 := by
  decide +kernel

/-- Against line 4's azimuth of 77°, the interval from 77.1° over 179.8° ends at 256.9°,
0.1° before the reverse of the azimuth, and lies at least 0.1° from the axis. -/
theorem example_attack_near :
    attack line #[3, 0, 0, 0, 0, 0, 0, 771, 1798, 4] = 1 := by
  decide +kernel

/-- Below a wind speed bound of 0.5 m/s the table gives no credit for the attack angle: the
cross-wind interval of `example_cross` at 0.49 m/s gives the rating of every direction. -/
theorem example_low_wind :
    rate #[3, 60300, 34315, 30875, 31055, 49, 709, 3110, 500, 4] = ⟨.accepted, 843, 61200⟩ ∧
      rate #[3, 60300, 34315, 30875, 31055, 49, 709, 0, 3600, 4] = ⟨.accepted, 843, 61200⟩ := by
  decide +kernel

end Demos.LineRating.Examples
