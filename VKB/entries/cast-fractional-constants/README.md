# Casts of inequalities with fractional constants

The entry applies when a hypothesis over ℚ must become the same inequality over ℝ and one side holds a fractional constant such as `1 / 2` or `2⁻¹`, as the bound `|x - round x| ≤ 1 / 2` of `abs_sub_round` does.

`exact_mod_cast h`, with `h : q ≤ 1 / 2` over ℚ and the goal `(q : ℝ) ≤ 1 / 2`, fails with the message that `mod_cast` has type `q ≤ 1 / 2` but is expected to have type `↑q ≤ 1 / 2`: the normalization does not read the real constant `1 / 2` as the cast of the rational one, so the two sides keep different types, and the constant `2⁻¹` fails in the same way.  The same call succeeds when the constant is an integer, as in `q ≤ 2`, and when the goal writes the constant as the cast of a rational, `((1 / 2 : ℚ) : ℝ)`.  In a file that starts with `module`, the error adds the note that `Real.instLE` was not unfolded because its definition is not exposed.  The same failure occurs without the note in a file outside the module system, so the note does not name the cause.

`(Rat.cast_le (K := ℝ)).mpr h` gives the inequality between the casts of both sides, and `push_cast at` that hypothesis gives the goal's form with `1 / 2`, as `Demos.LineRating.Network.DC.approximates_of` does with the bound of `abs_sub_round`.  `norm_num at` the cast hypothesis writes the constant as `2⁻¹` instead, which then differs from a goal that writes `1 / 2`.  The reproduction gives the four cases, and the section "Measurements of the VKB reproductions" of `Demos/LineRating/journal.md` records its runs in a file with the module header and in one without:

```lean
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order

-- Fails: mod_cast has type q ≤ 1 / 2 but is expected to have type ↑q ≤ 1 / 2.
theorem half (q : ℚ) (h : q ≤ 1 / 2) : (q : ℝ) ≤ 1 / 2 := by
  exact_mod_cast h

-- Passes: an integer constant.
theorem two (q : ℚ) (h : q ≤ 2) : (q : ℝ) ≤ 2 := by
  exact_mod_cast h

-- Passes: the constant written as the cast of a rational.
theorem half_of_cast (q : ℚ) (h : q ≤ 1 / 2) : (q : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by
  exact_mod_cast h

-- Passes: `Rat.cast_le`, then `push_cast` on the hypothesis.
theorem gap (q : ℚ) (t : ℤ) (h : |q * 1000000 - t| ≤ 1 / 2) :
    |(q : ℝ) * 1000000 - (t : ℝ)| ≤ 1 / 2 := by
  have hc := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hc
  exact hc
```

The worked example is `Demos.LineRating.Network.DC.approximates_of`, whose proof moves the rounding bound of each PTDF from ℚ to ℝ in this way.
