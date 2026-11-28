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
