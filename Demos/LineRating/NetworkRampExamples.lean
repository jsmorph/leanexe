module

public import Demos.LineRating.NetworkGrid
import all Init.Data.Nat.Fold

@[expose] public section

/-! The boxes of a ramp under the WSCC grid, evaluated by the kernel.  The dispatcher moves Birch
at bus 2 from 370 MW to 410 MW and Cedar at bus 3 from 275 MW to 235 MW, each within 10 MW, while
the loads at buses 5, 6, and 8 stay at 330 MW, 240 MW, and 275 MW within 2 %.  Every line's limit
is 281,875 kW, the rating 1,307 A at 138 kV less 68 kW, and the transformers' limits are
237,500 kW, 427,500 kW, and 308,750 kW.  The check accepts the box of each schedule, so
`Demos.LineRating.Network.Ramp.checkWscc_ramp_dc` bounds every flow along the ramp.  It rejects
the box that covers both schedules, whose corner with both generators at their least, 360 MW and
225 MW, makes the slack bus supply 276.9 MW through the transformer 1–4. -/

namespace Demos.LineRating.Network.RampExamples

/-- The limits of the examples, kW: six lines at 1,307 A and the three transformers. -/
def limits : Array UInt64 :=
  #[281875, 281875, 281875, 281875, 281875, 281875, 237500, 427500, 308750]

/-- The box of the schedule before the ramp, Birch 370 MW and Cedar 275 MW. -/
def before : Array UInt64 :=
  #[1, 360000, 380000, 265000, 285000, 0, 0, 18446744073709215016, 18446744073709228216,
    18446744073709306816, 18446744073709316416, 0, 0, 18446744073709271116, 18446744073709282116,
    0, 0]

/-- The box of the schedule after the ramp, Birch 410 MW and Cedar 235 MW. -/
def after : Array UInt64 :=
  #[1, 400000, 420000, 225000, 245000, 0, 0, 18446744073709215016, 18446744073709228216,
    18446744073709306816, 18446744073709316416, 0, 0, 18446744073709271116, 18446744073709282116,
    0, 0]

/-- The box that covers both schedules. -/
def cover : Array UInt64 :=
  #[1, 360000, 420000, 225000, 285000, 0, 0, 18446744073709215016, 18446744073709228216,
    18446744073709306816, 18446744073709316416, 0, 0, 18446744073709271116, 18446744073709282116,
    0, 0]

/-- The check accepts the box before the ramp. -/
theorem example_ramp_before : checkWscc (before ++ limits) = ⟨.accepted, 0⟩ := by
  decide +kernel

/-- The check accepts the box after the ramp. -/
theorem example_ramp_after : checkWscc (after ++ limits) = ⟨.accepted, 0⟩ := by
  decide +kernel

/-- The check rejects the box that covers both schedules, at the transformer 1–4. -/
theorem example_ramp_cover : checkWscc (cover ++ limits) = ⟨.overload, 6⟩ := by
  decide +kernel

end Demos.LineRating.Network.RampExamples
