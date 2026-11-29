module

public import Demos.LineRating.NetworkGrid
import all Init.Data.Nat.Fold

@[expose] public section

/-! The network examples of `Demos/LineRating/README.md`, evaluated by the kernel under the test
grid and the WSCC 9-bus grid.

Under the test grid, bus 1 injects 300 to 600 MW, bus 2 withdraws 200 to 500 MW, and bus 3
withdraws up to 300 MW, in kW as `Int64` words.  The limits 279,714 kW and 469,906 kW are the
ratings 778 A and 1,307 A of `Demos/LineRating/Examples.lean` at 230 kV, converted at a voltage of
0.95 per unit and a power factor of 0.95 by `tests/linerating/ieee738.py limit`.  The worst flows
over the box are 325 MW on line 0–1, 387.5 MW on line 1–2, 137.5 MW on line 2–3, 275 MW on line
3–0, and 250 MW on line 0–2.

Under the WSCC grid, the box is the console's dispatch of `Demos/LineRating/console.md`, section
"Network": Birch at bus 2 injects 360 to 380 MW and Cedar at bus 3 injects 265 to 285 MW, which
are 370 MW and 275 MW within 10 MW, the loads at buses 5, 6, and 8 withdraw 330 MW, 240 MW, and
275 MW within 2 %, and buses 4, 7, and 9 inject 0.  The worst flows over the box are 145.2 MW on
4–5, 91.7 MW on 4–6, 219.0 MW on 5–7, 179.5 MW on 6–9, 177.5 MW on 7–8, 120.9 MW on 8–9,
236.9 MW on 1–4, 380 MW on 2–7, and 285 MW on 3–9.  The limits 281,875 kW, 179,625 kW, and
167,760 kW of the lines are the ratings 1,307 A, 833 A, and 778 A at 138 kV, converted by
`ieee738.py limit` and reduced by 68 kW, as `tests/linerating/linerating.py check` does, to bound
the rounding error of the table's PTDFs.  The limits of the transformers are the former ratings of
250 MVA, 450 MVA, and 325 MVA times 0.95, which these examples keep as inputs; the assessment's rule
in `AssessRule.lean` holds the limits of the approved 275 MVA, 475 MVA, and 350 MVA. -/

namespace Demos.LineRating.Network.Examples

/-- With every line at its summer rating, line 0–1 is the least overloaded line. -/
theorem example_summer :
    check #[1, 300000, 600000, 18446744073709051616, 18446744073709351616,
      18446744073709251616, 0, 279714, 279714, 279714, 279714, 279714] = ⟨.overload, 0⟩ := by
  decide +kernel

/-- With every line at its cold-day rating, every line is secure. -/
theorem example_cold :
    check #[1, 300000, 600000, 18446744073709051616, 18446744073709351616,
      18446744073709251616, 0, 469906, 469906, 469906, 469906, 469906] = ⟨.accepted, 0⟩ := by
  decide +kernel

/-- With lines 0–1 and 1–2 at their cold-day ratings and the rest at the summer rating, every
line is secure. -/
theorem example_mixed :
    check #[1, 300000, 600000, 18446744073709051616, 18446744073709351616,
      18446744073709251616, 0, 469906, 469906, 279714, 279714, 279714] = ⟨.accepted, 0⟩ := by
  decide +kernel

/-- With only line 0–1 at its cold-day rating, line 1–2 is the least overloaded line. -/
theorem example_second :
    check #[1, 300000, 600000, 18446744073709051616, 18446744073709351616,
      18446744073709251616, 0, 469906, 279714, 279714, 279714, 279714] = ⟨.overload, 1⟩ := by
  decide +kernel

/-- An injection interval whose ends are out of order is rejected. -/
theorem example_order :
    (check #[1, 600000, 300000, 18446744073709051616, 18446744073709351616,
      18446744073709251616, 0, 469906, 469906, 469906, 469906, 469906]).status = .order := by
  decide +kernel

/-- An input of eleven words is rejected. -/
theorem example_length :
    (check #[1, 300000, 600000, 18446744073709051616, 18446744073709351616,
      18446744073709251616, 0, 469906, 469906, 469906, 469906]).status = .length := by
  decide +kernel

/-- The version word and the injection box of the console's dispatch, in kW. -/
def dispatch : Array UInt64 :=
  #[1, 360000, 380000, 265000, 285000, 0, 0, 18446744073709215016, 18446744073709228216,
    18446744073709306816, 18446744073709316416, 0, 0, 18446744073709271116, 18446744073709282116,
    0, 0]

/-- With every line at its cold-day rating, every line and transformer is secure. -/
theorem example_wscc_cold :
    checkWscc (dispatch ++ #[281875, 281875, 281875, 281875, 281875, 281875,
      237500, 427500, 308750]) = ⟨.accepted, 0⟩ := by
  decide +kernel

/-- With every line at 833 A, line 5–7 is the least overloaded line. -/
theorem example_wscc_833 :
    checkWscc (dispatch ++ #[179625, 179625, 179625, 179625, 179625, 179625,
      237500, 427500, 308750]) = ⟨.overload, 2⟩ := by
  decide +kernel

/-- With line 5–7 at its cold-day rating and the other lines at 833 A, every line and
transformer is secure. -/
theorem example_wscc_mixed :
    checkWscc (dispatch ++ #[179625, 179625, 281875, 179625, 179625, 179625,
      237500, 427500, 308750]) = ⟨.accepted, 0⟩ := by
  decide +kernel

/-- With line 5–7 at its cold-day rating and the other lines at their summer rating, line 6–9 is
the least overloaded line. -/
theorem example_wscc_summer :
    checkWscc (dispatch ++ #[167760, 167760, 281875, 167760, 167760, 167760,
      237500, 427500, 308750]) = ⟨.overload, 3⟩ := by
  decide +kernel

/-- With the transformer 1–4 limited to 236,899 kW, 1 kW below its worst flow, it is the least
overloaded line. -/
theorem example_wscc_transformer :
    checkWscc (dispatch ++ #[281875, 281875, 281875, 281875, 281875, 281875,
      236899, 427500, 308750]) = ⟨.overload, 6⟩ := by
  decide +kernel

/-- An input of 25 words is rejected. -/
theorem example_wscc_length :
    (checkWscc (dispatch ++ #[281875, 281875, 281875, 281875, 281875, 281875,
      237500, 427500])).status = .length := by
  decide +kernel

end Demos.LineRating.Network.Examples
