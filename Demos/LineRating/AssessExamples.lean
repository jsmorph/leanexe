module

public import Demos.LineRating.AssessRule
import all Init.Data.Nat.Fold

@[expose] public section

/-! The combined assessment of `Demos/LineRating/README.md`, evaluated by the kernel.  Each window
gives the six lines the same sensor bounds with all directions of the wind, each input naming its
line, and the box of the console's dispatch: Birch at bus 2 injects 360 to 380 MW and Cedar at bus
3 265 to 285 MW, and the loads at buses 5, 6, and 8 withdraw 330 MW, 240 MW, and 275 MW within
2 %.  On a cold day, ambient 0 to 5 °C, wind of at least 3 m/s, and irradiance of at most
300 W/m², every line is rated 1,307 A, whose limit is 281,875 kW, and the assessment accepts.  On
a summer afternoon, ambient 35 to 40 °C, wind of at least 0.61 m/s, and irradiance of at most
1,000 W/m², every line is rated 778 A, whose limit is 167,760 kW, and the check finds line 5–7
overloaded. -/

namespace Demos.LineRating.AssessExamples

/-- The box of the console's dispatch, kW. -/
def dispatch : Array UInt64 :=
  #[360000, 380000, 265000, 285000,
    0, 0, 18446744073709215016, 18446744073709228216,
    18446744073709306816, 18446744073709316416, 0, 0,
    18446744073709271116, 18446744073709282116, 0, 0]

/-- The six lines' inputs on a cold day. -/
def cold : Array UInt64 :=
  #[3, 0, 29315, 27315, 27815, 300, 300, 0, 3600, 0,
    3, 0, 29315, 27315, 27815, 300, 300, 0, 3600, 1,
    3, 0, 29315, 27315, 27815, 300, 300, 0, 3600, 2,
    3, 0, 29315, 27315, 27815, 300, 300, 0, 3600, 3,
    3, 0, 29315, 27315, 27815, 300, 300, 0, 3600, 4,
    3, 0, 29315, 27315, 27815, 300, 300, 0, 3600, 5]

/-- The six lines' inputs on a summer afternoon. -/
def summer : Array UInt64 :=
  #[3, 0, 33315, 30815, 31315, 61, 1000, 0, 3600, 0,
    3, 0, 33315, 30815, 31315, 61, 1000, 0, 3600, 1,
    3, 0, 33315, 30815, 31315, 61, 1000, 0, 3600, 2,
    3, 0, 33315, 30815, 31315, 61, 1000, 0, 3600, 3,
    3, 0, 33315, 30815, 31315, 61, 1000, 0, 3600, 4,
    3, 0, 33315, 30815, 31315, 61, 1000, 0, 3600, 5]

/-- On a cold day the assessment accepts the dispatch, with every line at 1,307 A until 900 s and
281,875 kW. -/
theorem example_assess_cold :
    assess (#[1] ++ cold ++ dispatch) =
      { status := .accepted, line := 0,
        line0 := ⟨.accepted, 1307, 900, 281875⟩, line1 := ⟨.accepted, 1307, 900, 281875⟩,
        line2 := ⟨.accepted, 1307, 900, 281875⟩, line3 := ⟨.accepted, 1307, 900, 281875⟩,
        line4 := ⟨.accepted, 1307, 900, 281875⟩, line5 := ⟨.accepted, 1307, 900, 281875⟩,
        check := ⟨.accepted, 0⟩ } := by
  decide +kernel

/-- On a summer afternoon the check rejects the dispatch at line 5–7, line 2, with every line at
778 A until 900 s and 167,760 kW. -/
theorem example_assess_summer :
    assess (#[1] ++ summer ++ dispatch) =
      { status := .check, line := 2,
        line0 := ⟨.accepted, 778, 900, 167760⟩, line1 := ⟨.accepted, 778, 900, 167760⟩,
        line2 := ⟨.accepted, 778, 900, 167760⟩, line3 := ⟨.accepted, 778, 900, 167760⟩,
        line4 := ⟨.accepted, 778, 900, 167760⟩, line5 := ⟨.accepted, 778, 900, 167760⟩,
        check := ⟨.overload, 2⟩ } := by
  decide +kernel

/-- An input of 76 words is rejected. -/
theorem example_assess_length :
    (assess (#[1] ++ cold ++ dispatch.pop)).status = .length := by
  decide +kernel

end Demos.LineRating.AssessExamples
