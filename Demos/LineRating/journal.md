# Line rating: journal

The request asked for a program related to a report on grid operators who use sensors and software to raise the capacity of installed transmission lines.  The program chosen is a dynamic line rating authorizer for one conductor, which the user extended in order with a short-term rating and a network flow check.  The user first chose to check the proofs without building the verified compiler's compilation, and later asked for the module to be compiled to WebAssembly and run as a command-line demo.  The demo follows the layout of the energy demo rather than the verified-request skill, whose specifications return words or arrays and whose stages build the compilation.

## Environment

The container had no systemd user bus, so `tools/leanrun` could not create its scope, and the user authorized `LEANRUN_LOCAL=1`.  The proxy refused the Mathlib cache's hosts, so Lake built the closure of `Mathlib.Analysis.Calculus.MeanValue` and the tactics from source on two CPUs, which took about 50 minutes.  The verified compiler's closure, built afterward for the compilation, took about 70 more minutes.  `LeanExe.Dialect.Lemmas` imports all of `Mathlib.Tactic`, whose closure would have added most of Mathlib's tactics and their dependencies to that build, so `Demos/LineRating/Rate.lean` and `Demos/LineRating/NetworkCheck.lean` restate `LeanExe.Dialect.loop_induction` as `loop_inv` and `LeanExe.Dialect.loop_and_iff` as `loop_all`.  After the dependencies, the demo's modules build in under a minute.

## Specification decisions

The thermal model states the cooling as a function of time and conductor temperature, so that the cooling table's premise speaks of the cooling at `T_max` while the conductor is cooler.  The table holds one coefficient per wind speed, the least over the ambient range for parallel wind, because IEEE 738's natural convection has no positive lower bound uniform in the temperature difference, and the barrier argument needs the bound only at `T_max`.  The steady-state test is strict because Mathlib's barrier theorem, `image_le_of_deriv_right_lt_deriv_boundary`, needs a strictly smaller derivative at the boundary, and the non-strict form would need a Lipschitz premise.  The short-term rule gives no credit for cooling and starts its ramp at the larger of the conductor and ambient bounds, so that the cooling along the ramp is at least 0 by a premise that the standard's terms satisfy.

## Failures and their fixes

The kernel rejected every example whose program runs `LeanExe.loop` with `(kernel) application type mismatch` on `id (Eq.refl true)`, while the same statements passed in a file outside the module system.  Core declares `Nat.fold` in a public section without `@[expose]`, so a module that imports it cannot unfold it, and `import all Init.Data.Nat.Fold` in `Demos/LineRating/Examples.lean` and `Demos/LineRating/NetworkExamples.lean` fixed both files.  Other modules of the repository carry the same import, and no VKB entry names it, so the proposal below records it.

The first build of the compilation failed with `cannot evaluate the module: (interpreter) IR of declaration 'Demos.LineRating.Network.grid' not available`.  `verified_compile` evaluates the module during elaboration, which runs the tables' compiled code, and `public meta import` of the modules that define `line` and `grid` fixed it, as the energy demo's compilation does for its site table.  The reflector accepted every definition of the programs on that build, and the compilation took 49 s.

Several parse errors cost a build each.  `until` is a keyword, so the short-term result's field is `ends`.  Mathlib declares the notation `line[R, x, y]`, so `line[1]!` does not parse, and the word-level proofs name the table `tab`.  The fields of a structure instance on continuation lines must start at the column of the first field, so the witness of `Demos.LineRating.Spec.admitted_exists` is the definition `Demos.LineRating.Spec.still`.  A `let` followed on the next line by `-lim ≤ …` parsed as a subtraction, and `(-lim) ≤ …` fixed it.

`omega` failed on `b * n` with `b` a variable and on raw numerals that unification placed in a lemma's statement, so the index lemmas fix the factor 2 and take the offset as `UInt64.ofNat a`.  `simpa using h` left `word xs 0 = 1` against a goal `xs[0]! = 1` once `word_eq` lost its `simp` attribute, and adding `word_eq` to the call fixed it.  `rw [if_neg (by simp …)]` was replaced by `simp` with the conditions as hypotheses in word form, in `Demos.LineRating.Rate.rateWith_eq` and `Demos.LineRating.Network.Words.checkWith_iff`, and `if_pos` and `if_neg` are deprecated in this toolchain in favour of `ite_eq_left` and `ite_eq_right`.  After `simp only [UInt64.le_iff_toNat_le]` rewrote the condition of one `if` under its instance, `split_ifs` split that `if` and left the specification's, and `by_cases` with `simp only [hcond, ↓reduceIte]` closed both.

## WSCC 9-bus grid

The console's design asks for the WSCC 9-bus system, and the user chose to add it as a second table, `wscc`, with its own wrapper and export, `checkWscc`, so that the test grid's examples and theorems stay unchanged.  The design lists the reactances with the bus numbers of Anderson and Fouad.  MATPOWER's `case9`, which cites Chow (1982) and not Anderson and Fouad, holds the same branches and reactances with buses 5 to 9 numbered 9, 5, 8, 7, and 6, as a comparison with [the MATPOWER file](https://github.com/MATPOWER/matpower/blob/master/data/case9.m) shows, so the grid module names both.  `ieee738.py network` computes the PTDFs by Gauss-Jordan elimination in exact rationals and rounds each to the nearest ppm, up at a tie, the rule of Mathlib's `round`.  No entry is a tie, the largest rounding error is 0.468 ppm, and every exact PTDF has the denominator 1,702 or 1.  The compiler numbers a wrapper after the entries, so `checkWscc` is function 24, the indices of `rate`, `short`, and `check` stay 21 to 23, and the table lies at address 4,456 after the test grid's.

The rounding to ppm makes the table's flows differ from the DC model's by at most half a ppm of the injections' magnitudes, which is under 1 kW at the console's dispatch and at most about 67.1 kW for a box at the input's range.  The program stays unchanged, and the theorems in the DC model carry the margin in the premise that the limit plus the margin, times `κ`, is at most the rating.  The console and the driver send line limits reduced by 68 kW, which bounds the margin of every valid box, so that this premise follows from `limit_kw`'s conversion.  The planned `assess` export, which converts ratings to limits inside the program, will subtract the margin there, so that its theorem has no margin premise.

The proof of the table follows from a certificate.  `ieee738.py network` prints the inverse of the reduced susceptance matrix in exact rationals, and the kernel checks by `decide +kernel` that its products with that matrix in both orders are the identity and that every PTDF that it gives rounds to the table's entry, over Mathlib's `Finset.sum` and core's `Rat` arithmetic.  The module with these checks builds in 3.3 s, and a check with a wrong entry fails.  General lemmas of `Demos/LineRating/NetworkDC.lean` turn the checks into statements about every solution of the DC equations, so that the main statements, `wscc_ptdf` and `wscc_approximates`, do not mention the inverse.  The independent review of the statements found none false or vacuous.  On its advice the safety theorems take one premise that at each time some angles solve the model and bound the current, in place of a separate angle trajectory, which made them stronger, and `wscc_flow_unique` states that the injections determine the flows, so that the premise bounds the current by the flow.  The review also proposed `approx_within`, the bound over a box, and `wscc_margin_le`, the bound of 67.1 kW that the driver's reduction of 68 kW rests on.

Two proof steps failed once.  `Finset.sum_div` lives in `Mathlib.Algebra.BigOperators.Field`, which the demo did not import, and `Demos/LineRating/NetworkDC.lean` now imports it and `Mathlib.Data.Rat.Floor`.  `exact_mod_cast` did not move a rational inequality with an absolute value to the reals, with the note that `Real.instLE` is not exposed, and `Rat.cast_le` followed by `push_cast` did.

The work ran on a 20-core host whose clones of leanexe had lost their main repository, so the branch's tree is a clone of a bundle of `fix/linerating-demo`, with `.lake` copied from a built tree at the same toolchain and manifest.  Lake rebuilt only the demo's modules, and the build of the changed modules took 47 s with a peak resident set of 2.8 GB.

## Proposal for the VKB

The VKB check imports every entry's modules, which this container could not build, so the lesson stays a proposal.  Its `entry.json` would be:

```json
{
  "id": "module-hidden-definitions",
  "goals": ["decide +kernel on a program that runs LeanExe.loop, in a module file",
            "(kernel) application type mismatch id (Eq.refl true)"],
  "modules": ["Demos.LineRating.Examples", "Demos.LineRating.NetworkExamples"],
  "declarations": ["LeanExe.loop"],
  "examples": ["Demos.LineRating.Examples.example_summer",
               "Demos.LineRating.Network.Examples.example_summer"]
}
```

Its README would read: A module of Lean's module system imports another module's definitions without their bodies unless the definition is exposed.  Core declares `Nat.fold`, through which `LeanExe.loop` runs, in a public section without `@[expose]`, so the kernel cannot reduce a loop inside a module, and `decide +kernel` on a program that runs one fails with `(kernel) application type mismatch` on `id (Eq.refl true)`, while the same statement passes in a file outside the module system.  `import all Init.Data.Nat.Fold` after the public imports gives the module the body, as `Demos.LineRating.Examples` and `Demos.LineRating.Network.Examples` do.  The failure names no hidden declaration, so a statement that passes under `#eval` and fails under the kernel in a module points to an unexposed definition on the evaluation's path.
