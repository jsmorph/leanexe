module

public import Demos.LineRating.Line
import all Init.Data.Nat.Fold

@[expose] public section

/-! The worked example of `Demos/LineRating/README.md`, evaluated by the kernel under the test
line's profile table.  Temperatures are in cK, 27,315 cK being 0 °C, wind speeds in cm/s, and
irradiance in W/m², and wind directions in tenths of a degree.  The examples from
`example_summer` to `example_short_range` give the interval of every direction, from 0° over
360°, so that the attack angle is 0.
`tests/linerating/ieee738.py rate` and `short` give the same decisions. -/

namespace Demos.LineRating.Examples

/-- A summer afternoon: conductor at most 60 °C, ambient 35 to 40 °C, wind at least 0.61 m/s,
irradiance at most 1,000 W/m².  The rating is 778 A, and expires 900 s after the snapshot. -/
theorem example_summer :
    rate #[2, 1800000000, 33315, 30815, 31315, 61, 1000, 0, 3600] =
      ⟨.accepted, 778, 1800000900⟩ := by
  decide +kernel

/-- A cold, windy day: conductor at most 20 °C, ambient 0 to 5 °C, wind at least 3 m/s,
irradiance at most 300 W/m².  The rating is 1,307 A. -/
theorem example_cold :
    rate #[2, 0, 29315, 27315, 27815, 300, 300, 0, 3600] = ⟨.accepted, 1307, 900⟩ := by
  decide +kernel

/-- Calm night: ambient 0 to 5 °C, no wind credit, no sun.  The rating is 1,156 A. -/
theorem example_calm :
    rate #[2, 0, 29315, 27315, 27815, 0, 0, 0, 3600] = ⟨.accepted, 1156, 900⟩ := by
  decide +kernel

/-- A conductor bound of 101 °C, above `T_max`, gives no rating. -/
theorem example_hot :
    (rate #[2, 0, 37415, 30815, 31315, 61, 1000, 0, 3600]).status = .hot := by
  decide +kernel

/-- An ambient bound of 55 °C, outside the cooling table's range, gives no rating. -/
theorem example_ambient :
    (rate #[2, 0, 33315, 30815, 32815, 61, 1000, 0, 3600]).status = .ambient := by
  decide +kernel

/-- An input of ten words gives no rating. -/
theorem example_length :
    (rate #[2, 0, 33315, 30815, 31315, 61, 1000, 0, 3600, 0]).status = .length := by
  decide +kernel

/-- On the summer afternoon, 1,300 A from a conductor at most 60 °C is allowed for 286 s. -/
theorem example_short :
    short #[2, 0, 33315, 30815, 31315, 61, 1000, 0, 3600, 1300] = ⟨.accepted, 286, 286⟩ := by
  decide +kernel

/-- From a conductor at most 90 °C, the same current is allowed for 71 s. -/
theorem example_short_warm :
    short #[2, 0, 36315, 30815, 31315, 61, 1000, 0, 3600, 1300] = ⟨.accepted, 71, 71⟩ := by
  decide +kernel

/-- From a conductor at `T_max`, no time is allowed. -/
theorem example_short_full :
    short #[2, 0, 37315, 30815, 31315, 61, 1000, 0, 3600, 1300] = ⟨.accepted, 0, 0⟩ := by
  decide +kernel

/-- With no current and no sun, the whole window is allowed. -/
theorem example_short_idle :
    short #[2, 0, 29315, 27315, 27815, 300, 0, 0, 3600, 0] = ⟨.accepted, 900, 900⟩ := by
  decide +kernel

/-- A proposed current of `2 ^ 14` A is out of range. -/
theorem example_short_range :
    (short #[2, 0, 33315, 30815, 31315, 61, 1000, 0, 3600, 16384]).status = .range := by
  decide +kernel

/-- A direction interval that starts at 360°, outside the range, gives no rating. -/
theorem example_direction_range :
    (rate #[2, 0, 33315, 30815, 31315, 61, 1000, 3600, 0]).status = .range := by
  decide +kernel

/-- A direction interval wider than 360° is out of range. -/
theorem example_width_range :
    (rate #[2, 0, 33315, 30815, 31315, 61, 1000, 0, 3601]).status = .range := by
  decide +kernel

/-- The console's default scenario at 16:45, on line 7–8, whose critical span has the test line's
azimuth of 77°: conductor at most 70 °C, an assumed bound, and ambient 35.6 to 37.4 °C, wind at
least 0.6 m/s, and irradiance at most 709 W/m², the scenario's weather from 16:45 to 17:00 with
the console's sensor margins and no noise.  The interval is the Hollis vane's faulty reading of
336°, 90° off the true wind, widened by 25° on each side without the forecast's range, which the
console's rule would add: from 311° clockwise to 1°, which lies at least 54° from the axis.  The
table's entry for 0.6 m/s and 50° gives 959 A. -/
theorem example_cross :
    rate #[2, 60300, 34315, 30875, 31055, 60, 709, 3110, 500] = ⟨.accepted, 959, 61200⟩ := by
  decide +kernel

/-- The same window with the true wind of 246°: the interval from 221° to 271° contains the
reverse of the azimuth, 257°, so the attack angle is 0, and the rating is 843 A. -/
theorem example_axis :
    rate #[2, 60300, 34315, 30875, 31055, 60, 709, 2210, 500] = ⟨.accepted, 843, 61200⟩ := by
  decide +kernel

/-- Against an azimuth of 0°, the interval from 359.9° over 0.2° contains the axis. -/
theorem example_attack_zero :
    attack #[2, 0, 0, 0, 0, 0, 0, 0, 0, 0] #[2, 0, 0, 0, 0, 0, 0, 3599, 2] = 0 := by
  decide +kernel

/-- Against an azimuth of 0°, the interval from 350° to 355° lies at least 5° from the axis. -/
theorem example_attack_wrap :
    attack #[2, 0, 0, 0, 0, 0, 0, 0, 0, 0] #[2, 0, 0, 0, 0, 0, 0, 3500, 50] = 50 := by
  decide +kernel

/-- Against an azimuth of 179.9°, whose reverse is 359.9°, the interval from 0° to 10° lies at
least 0.1° from the axis. -/
theorem example_attack_reverse :
    attack #[2, 0, 0, 0, 0, 0, 0, 0, 0, 1799] #[2, 0, 0, 0, 0, 0, 0, 0, 100] = 1 := by
  decide +kernel

/-- Against the test line's azimuth of 77°, the interval from 77.1° over 179.8° ends at 256.9°,
0.1° before the reverse of the azimuth, and lies at least 0.1° from the axis. -/
theorem example_attack_near :
    attack line #[2, 0, 0, 0, 0, 0, 0, 771, 1798] = 1 := by
  decide +kernel

/-- Below a wind speed bound of 0.5 m/s the table gives no credit for the attack angle: the
cross-wind interval of `example_cross` at 0.49 m/s gives the rating of every direction. -/
theorem example_low_wind :
    rate #[2, 60300, 34315, 30875, 31055, 49, 709, 3110, 500] = ⟨.accepted, 843, 61200⟩ ∧
      rate #[2, 60300, 34315, 30875, 31055, 49, 709, 0, 3600] = ⟨.accepted, 843, 61200⟩ := by
  decide +kernel

end Demos.LineRating.Examples
