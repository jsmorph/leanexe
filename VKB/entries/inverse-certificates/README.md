# Linear equations through an inverse certificate

The entry applies to a theorem about every solution of a finite system of linear equations with rational coefficients, such as the DC power flow equations of a grid, when the theorem compares a quantity that the solutions determine, such as a PTDF, with a table or bounds it over ℝ.  The kernel cannot evaluate a solution over ℝ, and an inverse computed inside the proof is evaluated again at each of its uses, so the inverse enters the proof as a literal that a script computes and the kernel checks.

State the equations in the form in which they arise, as `Demos.LineRating.Network.DC.Model.Solves` states the net flow out of each bus as a sum over the branches, and prove once that they are the equations of a matrix, as `Demos.LineRating.Network.DC.outflow_eq` writes the net flow with the susceptance matrix `Demos.LineRating.Network.DC.Model.lap`.  Compute the inverse of the reduced matrix in exact rationals outside Lean, as the command `network` of `tests/linerating/ieee738.py` does, and write it as a literal, as `Demos.LineRating.Network.Wscc.inverseRows` does.  Check both products of the literal with the matrix by `decide +kernel` over `Finset.sum` and `Rat`.  The left product, `Demos.LineRating.Network.DC.LeftInverse`, gives every solution as the inverse times the right side, which `Demos.LineRating.Network.DC.angles_eq` and `Demos.LineRating.Network.DC.flow_eq` state, and the right product, `Demos.LineRating.Network.DC.RightInverse`, gives a solution for every right side, which `Demos.LineRating.Network.DC.solves_of` states.  A further check by `decide +kernel` compares each quantity that the inverse gives with the table, as `Demos.LineRating.Network.Wscc.wscc_rounded` compares each PTDF rounded to ppm with the grid table, and a general lemma such as `Demos.LineRating.Network.DC.approximates_of` turns the checks into the statement over ℝ.  The main statements then name no certificate: `Demos.LineRating.Network.Wscc.wscc_ptdf` states each table entry as the rounded flow of every solution for a unit injection, and `Demos.LineRating.Network.Wscc.wscc_solvable` and `Demos.LineRating.Network.Wscc.wscc_flow_unique` state that solutions exist and that their flows agree.

`decide +kernel` on a proposition that a definition names, such as `Demos.LineRating.Network.DC.LeftInverse` of a model and a literal, fails with `failed to synthesize Decidable`, because instance search does not unfold the definition, and `unfold` before `decide +kernel` gives `Nat.decidableBallLT` the bounded quantifiers.  Mathlib's matrix inverse is `Ring.inverse` of the determinant times the adjugate, and `decide +kernel` fails on a true equation for the inverse of a rational matrix of order 2, with the reduction stuck at `Ring.inverse`.  A wrong literal makes the check fail with the message that `decide` failed to reduce to `true` or `false`, and the elaborator's diagnosis shows the reduction stuck at `Rat.add`, although the kernel evaluates the same sums for the right literal, so the message does not distinguish a wrong certificate from a reduction that cannot proceed.  The kernel normalizes every rational operation, and [the entry on kernel checks over ℚ](../kernel-rational-checks/README.md) describes when integer forms avoid that cost.  The section "Measurements of the VKB reproductions" of `Demos/LineRating/journal.md` records the kernel's time for the WSCC grid's checks, an inverse of order 8 with denominators up to 17,020,000, under 0.5 s for each product at one Lean thread.

The reproduction, the matrix of order 3 with 2 on the diagonal and −1 beside it and its inverse, shows the four cases, and its comments give the result of each theorem in a file that starts with `module` and in one without the module header:

```lean
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Finset

def B (i j : ℕ) : ℚ := if i = j then 2 else if i + 1 = j ∨ j + 1 = i then -1 else 0

def X (i k : ℕ) : ℚ := ([[3/4, 1/2, 1/4], [1/2, 1, 1/2], [1/4, 1/2, 3/4]].getD i []).getD k 0

def LeftInv (n : ℕ) (B X : ℕ → ℕ → ℚ) : Prop :=
  ∀ i < n, ∀ k < n, ∑ j ∈ range n, X i j * B j k = if i = k then 1 else 0

-- Passes.
theorem left_ok : LeftInv 3 B X := by
  unfold LeftInv
  decide +kernel

-- Fails: decide failed to reduce to true or false.
theorem left_bad : LeftInv 3 B (fun i k => if i = 0 ∧ k = 0 then 1 / 2 else X i k) := by
  unfold LeftInv
  decide +kernel

-- Fails: failed to synthesize Decidable (LeftInv 3 B X).
theorem left_folded : LeftInv 3 B X := by
  decide +kernel

-- Fails: decide failed to reduce to true or false.
theorem mathlib_inverse :
    (Matrix.of fun i j : Fin 2 => if i = j then (2 : ℚ) else -1)⁻¹ =
      Matrix.of fun i j => if i = j then 2 / 3 else 1 / 3 := by
  decide +kernel
```

The worked examples are `Demos.LineRating.Network.Wscc.wscc_left`, `Demos.LineRating.Network.Wscc.wscc_right`, and `Demos.LineRating.Network.Wscc.wscc_rounded`, from which `Demos.LineRating.Network.Wscc.wscc_approximates` follows through `Demos.LineRating.Network.DC.approximates_of`.  The section "The network flow check" of `Demos/LineRating/README.md` describes the proof.
