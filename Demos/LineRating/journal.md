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

## Merge into main

Git merged the demo into main, at Lean v4.36.0 with the module system, without a conflict: the demo adds its own files and one line each to `Demos.lean`, `Demos/Verified.lean`, and `Demos/README.md`, at places that main had not changed.  The build ran on an AArch64 host of 19 CPUs within 32 GiB and 6 CPUs, in a tree whose `.lake` came from a built tree of main with the same toolchain and packages, so that Lake elaborated only the demo's modules and the roots that import them.  It took 58 s with six jobs at one Lean thread each, and its largest process held 3.3 GiB.  The compilation `Demos.LineRating.Verified` took 46 s, `Demos.LineRating.NetworkCheck` 13 s, and every other module of the demo less than 4 s, and no module of the demo warned.  The axiom audit printed 50 reports, 48 that name `propext`, `Classical.choice`, and `Quot.sound` and those of `Demos.LineRating.Theorems.line_valid` and `Demos.LineRating.Network.Theorems.grid_valid`, which name `propext` alone.

`Demos/LineRating/Rate.lean` and `Demos/LineRating/NetworkCheck.lean` now use `LeanExe.Dialect.loop_induction` and `LeanExe.Dialect.loop_and_iff` through `public import LeanExe.Dialect.Lemmas`, and their copies `loop_inv` and `loop_all` are gone.  The import adds all of `Mathlib.Tactic` to the two modules' environments, which the repository builds in any case, since `LeanExe` imports `LeanExe.Dialect.Lemmas`.  Elaborated alone with `lake env lean`, twice each, `Rate.lean` took 4.5 and 5.2 s with the import and 3.6 and 6.1 s with the copies, and `NetworkCheck.lean` 17.3 and 18.0 s against 15.2 and 20.6 s.  The difference in time lies within the spread between runs, and the import raised each process's peak from 1.43 to 1.87 GiB.

The module joins the verified registries: `tests/verified/modules.txt` for the emission, `tests/verified/numerics.txt` for the file theorems, and `tests/verified/no-cases.txt`, since `tests/linerating/linerating.py cases` runs its cases against the Python mirror.  `tests/verified/run.sh` runs the axiom audit of `tests/linerating/Axioms.lean`, and with `--cases linerating` it also checks the file theorems and ends.  The README's commands no longer set `LEANRUN_LOCAL=1`, and its mirror commands `rate`, `short`, and `check`, which gave too few words and so printed the status `length`, now give every word.  The proposal for the VKB became the entry [kernel evaluation of a loop in a module](../../VKB/entries/module-hidden-definitions/README.md), and `VKB/Check.lean` passed with it in 11 s at 10.3 GiB and rejected a copy of the entries in which one of its names did not resolve.

`tools/Emit.lean` wrote `build/verified/linerating.wasm`, 7,617 bytes, in 4.0 s with a peak of 6.1 GiB, and the file theorems checked in 3.6 s at 2.5 GiB.  The translation to C and the bare-metal build of the module cover its 24 functions and exports, and the Clight that `clightgen` reads back matched the translation.  `tests/native/verified.sh` and `tests/baremetal/verified.sh` run no case of the module, whose cases the Python driver holds, so each fails when `--module linerating` selects the module alone, and passes in the full check's groups, whose other modules have cases.

The table gives the checks as the full check runs them, each in a user scope as `tools/check` runs an item: the wall time, the CPU use, which is the CPU time over the wall time, the 90th percentile of the item's runnable threads, sampled every second, and the peak, which is the largest process's resident memory for the Lean checks and the scope's peak for the Python items.  The new items take 1 GiB each and one CPU, or two for `linerating/figure`, the larger of the CPU use and the 90th percentile.  By the same rule, `verified/audit-05`, which holds the line rating audit among four, takes two CPUs.  The emission's peak of 6.1 GiB lies above the 5.6 GB that the manifest gives for the emissions and above the 6G memory high limit of `verified/emit-13`'s Lean commands, under which the emission measured here ran.

| Check | Item | Wall time | CPU use | Runnable threads | Peak |
|---|---|---|---|---|---|
| `tests/verified/run.sh --part emit:linerating`, two Lean threads | `verified/emit-13` | 14.4 s | 1.35 | 3 | 6.1 GiB |
| `--part audit:tests/linerating/Axioms.lean` | `verified/audit-05` | 16.5 s | 1.00 | 2 | 4.3 GiB |
| The four audits of the item | `verified/audit-05` | 26.8 s | 1.00 | 2 | 4.5 GiB |
| `--part file:linerating` | `verified/file-25` | 17.8 s | 0.99 | 2 | 2.5 GiB |
| `linerating.py cases --random 500` | `linerating/cases` | 38.5 s | 0.58 | 1 | 22 MB |
| The README's other commands of `linerating.py` and `ieee738.py` | `linerating/commands` | 0.8 s | 0.93 | 1 | 17 MB |
| `figure.py` and the comparison with `rating.svg`, at two CPUs | `linerating/figure` | 41.4 s | 0.74 | 2 | 19 MB |
| `tests/verified/run.sh --cases linerating` | none | 16.2 s | 0.99 | 1 | 6.1 GiB |

`cases` compared 1,565 cases with the mirror, 546 for `rate`, 508 for `short`, and 511 for `check`, with no difference.  `figure.py` draws the figure of the README from the module's `rate` at every 1 cm/s of the wind bound for three snapshots, 1,803 calls of the Wasmtime host, and requires each result to equal the mirror's.  It writes the same bytes on each run, which the item `linerating/figure` requires of the committed file.

## Wind direction intervals

The console that [its design](console.md) describes needs ratings that credit cross-wind, and the user accepted that document's recommendations: direction words in tenths of a degree, an interval given by its start, below 3,600, and its clockwise width, at most 3,600, both layout versions raised to 2, `short`'s proposed current moved to word 9, the profile's azimuth of the critical span below 1,800, entries as triples of speed, least attack angle, and coefficient, and no angle credit below 0.5 m/s.  The work ran on spark2 in a clone of `fix/linerating-demo` at a2cf4ac04, whose `.lake` came from a built tree of main with the same toolchain, at 3 CPUs and 13 GiB.

The specification states the direction interval with `InArc s w θ`, some `θ + 3600 k` in `[s, s + w]`, and the attack angle with `AttackAtLeast a φ θ`, `φ` at most `|θ − a − 1800 k|` for every integer `k`, which avoids a minimum over the integers and leaves the convention of the wind's bearing out of the angle.  `leastAttack a s w` computes `d = (a + 3600 − s) % 1800` and returns 0 when `d ≤ w` and `min (1800 − d) (d − w)` otherwise, the formula of the program's `attack`.  `leastAttack_le` needs no premise, because a start above `a + 3600` truncates `d` to 0 and the value to 0, while `leastAttack_attained` needs `s ≤ a + 3600`, which the range check gives.  The first statement of the second half was `leastAttack_greatest`, every natural `φ` that each direction reaches is at most `leastAttack`; the review noted that it makes the value the least angle only because the minimum is a whole number of tenths, and `leastAttack_attained`, some direction lies exactly `leastAttack` from an axis direction, replaced it.  The rule of no angle credit below 0.5 m/s lives in the test line's table, whose entries below 0.5 m/s have the angle 0 alone, as console.md proposed, and `line_low_wind` states its consequence for the lookup.  `steady_safe`, `short_safe`, and `admitted_exists` kept their statements, and their proofs changed only in `passes_entry`, the cooling step of `steady_safe`, and the witness's direction.

The coordinator chose the table's resolution so that the console's default scenario comes near the ratings that console.md describes: wind speeds of 0.5 to 2 m/s in steps of 0.1 m/s and 3 and 5 m/s, attack angles of 0° to 90° in steps of 10°, and 0 and 0.3 m/s at 0° alone, 182 entries, with `LineValid` allowing 256.  At 16:45, with the scenario's weather and the console's margins and no noise, the faulty vane's interval from 311° to 1° gives 959 A, the interval that contains the axis gives 843 A, and the standard's formulas at the true weather, 1.0 m/s at 11° from the axis, give 952 A.  console.md's 1,140 A under the fault does not follow from this table at the wind bound of 0.6 m/s that its margins give: the least coefficient over the ambient range and the margin of 0.98 leave 1,074 A even at a bound of 1.0 m/s.  A first table with angles in steps of 15° and speeds 0.5, 0.61, 1, 1.5, 2, 3, and 5 m/s gave 911 A.  Two questions went to the user: the module rates one azimuth, 77°, so `network_safe` assumes it for every line of the test grid and the console cannot rate its other lines, and under console.md's vane and wind rules the faulty interval contains the axis and the wind bound can fall below 0.5 m/s, so the experiment would give no cross-wind credit.

The table's growth from 25 words to hundreds broke three elaborations with "maximum recursion depth has been reached".  The unifier evaluated `line[k]!` on the literal when it compared `(profileOf line).ambMin` with `line[4]!.toNat`, and `example : (profileOf line).entries = (line)[8]!.toNat := rfl` reached the limit by itself, while `decide +kernel` of the same facts passed.  `Theorems.lean` therefore states `line_low_wind` and `input_admits` through `coolCoeff_angle_zero` and `inputValid_admits`, which take a variable table, and `InputValid.ambRange` states the ambient condition as `(profileOf tab).ambMin ≤ (snapshotOf xs).ambLow ∧ …`, definitionally the old one, so that `network_safe` needs no change.  `verified_compile` and `check_call`, whose `by decide` locates the grid's table after the line's, take `set_option maxRecDepth 100000 in`, as other demos with tables do.  The proofs cost four builds: `le_or_lt` is `le_or_gt` in this Mathlib, the axis index of the interval's start plus `d` is `2 − n` and not `n − 2`, and `inputValid_of` and `checks_pass` named the version 1.  `rw [toNat_sub (by …)]` with two subtractions in the goal was replaced by one `have` for each, so that each rewrite's subterm is named.

| Step | Time | Peak |
|---|---|---|
| Build of the line rating targets from the copied `.lake`, 3 threads | 71 s | 2.8 GiB |
| `Demos.LineRating.Examples`, 20 kernel examples, 182 entries | 20 s | |
| 17 of the examples, 51 entries | 1.9 s | |
| `Demos.LineRating.Theorems`, 182 entries (51 entries) | 7.5 s (1.5 s) | |
| `Demos.LineRating.Verified`, 182 entries (51 entries) | 48 s (42 s) | |
| `tests/linerating/Axioms.lean` | 3.7 s | 4.6 GiB |
| `tools/Emit.lean`, 12,353 bytes | 3.6 s | 6.4 GiB |
| `Demos/LineRating/File.lean` | 3.3 s | 2.8 GiB |
| `tests/verified/run.sh --cases linerating` | 15 s | 6.4 GiB |
| `linerating.py cases --random 500` | 33 s | 21 MB |

`cases` compared 1,697 cases with the mirror, 674 for `rate`, 512 for `short`, and 511 for `check`, and 1,039 least attack angles with a scan over every tenth of a degree of the interval, with no difference.  The module holds one azimuth, so the azimuths at 0°, near 90°, and near 180° enter only the scan and the examples of `attack` on hand-made words.  The finer speed steps changed the figure's curves between the old speeds, and `figure.py` drew `rating.svg` again.
