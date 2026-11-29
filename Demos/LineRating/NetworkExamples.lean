module

public import Demos.LineRating.NetworkGrid
import all Init.Data.Nat.Fold

@[expose] public section

/-! The network example of `Demos/LineRating/README.md`, evaluated by the kernel under the test
grid.  Bus 1 injects 300 to 600 MW, bus 2 withdraws 200 to 500 MW, and bus 3 withdraws up to
300 MW, in kW as `Int64` words.  The limits 279,714 kW and 469,906 kW are the ratings 778 A and
1,307 A of `Demos/LineRating/Examples.lean` at 230 kV, converted at a voltage of 0.95 per unit and
a power factor of 0.95 by `tests/linerating/ieee738.py limit`.  The worst flows over the box are
325 MW on line 0–1, 387.5 MW on line 1–2, 137.5 MW on line 2–3, 275 MW on line 3–0, and 250 MW on
line 0–2. -/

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

end Demos.LineRating.Network.Examples
