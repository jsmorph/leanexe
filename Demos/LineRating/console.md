# Line rating console

The line rating console is a browser demonstration of the verified line rating module of this directory.  It shows a simulated transmission grid in which the module rates each overhead line every 15 minutes from sensor bounds, checks the network against those ratings, and drives an operator's dispatch, while the page simulates the weather, the sensors, and the conductors' temperatures.  The console lets a user edit the weather, inject faults that break the theorems' premises, and call the module directly with any input words, so that the user can see what the proofs guarantee and where the guarantee ends.  This document specified the console against the branch `linerating-demo` on 28 November 2026, and it now describes the module of the branch `fix/linerating-azimuth`, which joins the WSCC grid, the wind direction intervals, and the per-line azimuths.

## Purpose and scope

The console has a main view, which an operator would watch, and an experiments view, in which a user changes the conditions and tries to make the system fail.  Every rating, short-term duration, and network decision that the console shows is a return value of `linerating.wasm`, the module that `verified_compile` writes for [the compilation](Verified.lean), running in the browser.  Everything else is a simulation written in JavaScript, and the page says so in a permanent line under its header.  The simulation exists to produce sensor readings, to show the conductor temperatures that the theorems bound, and to compare the words sent to the module with the simulation's true values.

The work divides into changes to the Lean programs and the browser page.  The module rates one test conductor with wind direction intervals and checks the four-bus test grid and the WSCC 9-bus grid, the programs that the scenario of the mockups needs, with the limits of the section [Changes to the programs](#changes-to-the-programs).  The section [Open decisions](#open-decisions) lists the choices that the user has not made.  An implementation asks the user about each before it builds the part that depends on it.

## Sources

| Source | Contents |
|---|---|
| [The demo's README](README.md) | The programs, the specification, the theorems, their limits, and the build and test commands |
| [The demo's journal](journal.md) | The build environment, the specification decisions, and the failures and their fixes |
| [The rating program](Program.lean) | `rateWith` and `shortWith`, with the profile and input word layouts |
| [The test line](Line.lean) | The Drake ACSR profile table and the wrappers `rate` and `short` |
| [The network program](NetworkProgram.lean) | `checkWith`, with the grid and input word layouts |
| [The grid tables](NetworkGrid.lean) | The four-bus PTDF table, the WSCC 9-bus PTDF table, and the wrappers `check` and `checkWscc` |
| [The DC model](NetworkDC.lean) | The network's equations from its reactances and the margin of a rounded table |
| [The WSCC module](NetworkWscc.lean) | The proof of the WSCC table from the reactances and `network_wscc_safe` |
| [The assessment program](AssessProgram.lean) | `assessWith`, with the rule, input, and result word layouts |
| [The conversion rule](AssessRule.lean) | The WSCC grid's rule, with the factor, the margin, and the transformers' limits, and the wrapper `assess` |
| [The assessment's theorems](AssessTheorems.lean) | The statuses and results of `assess`, `assess_safe`, and `assess_ramp_safe` |
| [The module theorems](Module.lean) | `linerating_rate`, `linerating_short`, `linerating_check`, `linerating_checkWscc`, and `linerating_assess` |
| [The Python mirror](../../tests/linerating/ieee738.py) | The IEEE 738 heat balance, the table generation, and the programs restated with exact integers |
| [The command-line driver](../../tests/linerating/linerating.py) | Calls of the module in the Wasmtime host and the comparison with the mirror |
| [The browser host of the GPT demo](../../tests/gpt32/browser/hosts.js) | An existing JavaScript host of a leanexe module |
| [The design mockup](https://claude.ai/artifact/EK79WcZfhKuh3tYZhBN1dh) | A Design artifact with the boards "Operator console, 16:45" and "Experiments, 17:10, after a sensor fault" |

The mockup fixes the layout, the controls, and the visual style.  Its numbers are illustrative: some come from the module, some from the DC flow and heat balance calculations that this document specifies, and the ratings that depend on wind direction are estimates made before the module took a direction.  Where the mockup and this document disagree, this document governs, and the section [Corrections to the mockup](#corrections-to-the-mockup) lists the known differences.

## The module today

### Exports and words

The module exports `alloc`, `release`, `memory`, every function of the compilation, and the entries `rate`, `short`, `check`, `checkWscc`, and `assess`.  Each entry takes one array of 64-bit words and returns a tuple of words.  The tables of the test line, the test grid, and the WSCC grid are part of the module's data, so a different conductor or grid requires a new compilation.

| Export | Input words | Result words |
|---|---|---|
| `rate` | 0: version 3.  1: snapshot time, s, below 2⁴⁰.  2: conductor temperature bound, cK, at most 2¹⁶.  3, 4: ambient interval, cK, each at most 2¹⁶.  5: wind speed lower bound, cm/s, at most 2¹⁶.  6: irradiance upper bound, W/m², at most 2¹¹.  7: start of the wind direction interval, tenths of a degree, below 3,600.  8: its width clockwise, tenths of a degree, at most 3,600.  9: line index, below 6: 0 to 5 for 4–5, 4–6, 5–7, 6–9, 7–8, and 8–9. | status, rating in A, expiry in s |
| `short` | The words of `rate`, then 10: proposed current, A, below 2¹⁴. | status, duration in s, end in s |
| `check` | 0: version 1.  Then for each bus other than the slack, the low and high injection, kW, as `Int64` words within 2²⁴ of 0.  Then for each line, its limit, kW, at most 2²⁴. | status, line |
| `checkWscc` | The words of `check` for the WSCC grid's 8 buses besides the slack and 9 lines, 26 words. | status, line |
| `assess` | 0: version 1.  1 + 10l to 10 + 10l: the words 0 to 9 of `rate` for line l, l from 0 to 5, whose word 9 names line l.  61 to 76: the low and high injection of each of the WSCC grid's 8 buses besides the slack, kW, as `Int64` words. | status, line; for each line its rating status, rating in A, expiry in s, and limit in kW; the check's status and line; 28 words |

The status of `rate` and `short` is 0 `accepted` or the index of the first condition that fails, checked in this order: 1 `length`, 2 `version`, 3 `range`, 8 `line` (line index at or above 6), 4 `order` (ambient low above high), 5 `ambient` (outside the table's −40 °C to 50 °C), 6 `hot` (conductor bound above `T_max`, 100 °C), and 7 `noRating` (0 A fails the steady-state test).  In layout version 3, `line` is the last status, so the others keep their indices.  A rejection returns 0 in the other words.  An accepted rating is the largest current below 2¹⁴ A at which Joule heating at the resistance bound plus solar heating at the irradiance bound stays below the table's cooling at `T_max` for the wind bound and the least attack angle of the direction interval against the azimuth of the named line's critical span, and its expiry is the snapshot time plus 900 s.  An accepted short-term duration is the longest time, at most 900 s, for which the conductor stays at or below `T_max` from the larger of the conductor and ambient bounds with no credit for cooling.  The status of `check` and `checkWscc` is 0 `accepted`, 1 `length`, 2 `version`, 3 `range`, 4 `order`, or 5 `overload`, and for `overload` the second word is the least index of a line whose worst-case flow over the box exceeds its limit.  The status of `assess` is 0 `accepted` or the first condition that fails: 1 `length` of 77 words, 2 `version`, then for the least line with a fault, 3 `rating` for a rejected rating, 4 `index` for an input that names another line, or 5 `saturated` for a rating whose power lies below the rule's margin of 68 kW, and otherwise 6 `check` for the check's rejection, with the line of the fault or the check's line in the second word.  The module converts a rating of r A to a limit of ⌊215,718,267 r / 10⁶⌋ kW less 68 kW, and its rule holds the transformers' limits of 261,182 kW, 451,182 kW, and 332,432 kW.

### Theorems

The theorems relate the words to physical statements through premises about a conductor's trajectory.  `rate_sound` states that if `rate` accepts and a trajectory meets `ModelUntil` from the snapshot time to `t` and carries at most the rating, then the conductor temperature stays at or below `T_max` throughout.  `ModelUntil` requires the conductor temperature at the snapshot time to be at most word 2; the ambient temperature to stay in the interval of words 3 and 4; the wind speed to stay at least word 5; the irradiance to stay at most word 6; the wind direction to stay in the interval of words 7 and 8; the cooling at `T_max` to be at least each table entry's coefficient at speeds at least the entry's speed and attack angles at least its angle; and the resistance, heat capacity, and heat balance to have the forms of the specification.  `short_sound` states the same for a proposed current over the accepted duration, under `ShortUntil`, which adds that cooling is non-negative and that the heat capacity is at least the profile's bound.

`check_sound` states that if `check` accepts, every injection vector in the box gives every line a DC flow, in the table's PTDF model, within its limit.  `network_safe` joins the two: when the check accepts, each line's rating was accepted, each limit times a factor κ is at most the line's rating, each line's current is at most κ times its DC flow in magnitude, the injections stay in the box, and each trajectory meets `ModelUntil`, then every line stays at or below `T_max`.  For the WSCC grid, `checkWscc_sound_dc` states the flows in the DC model of the branch reactances, within each line's limit plus the margin of the table's rounding, and `network_wscc_safe` states the same as `network_safe` for lines 4–5 to 8–9 under the premise κ·(limit + margin) ≤ rating.  `network_wscc_safe` requires that line l's snapshot name line l and states its premises under that line's profile, whose azimuth is that of the line's critical span, and `network_safe` states each test grid line's premises under the profile that its snapshot names.  `assess_safe` restates `network_wscc_safe` for an accepted assessment with the premises on the ratings, the line indices, and the limits discharged from the conversion, and `assess_ramp_safe` restates `network_wscc_ramp_safe` for two accepted assessments with the same lines' inputs, so the premises that remain are those of `ModelUntil`, the current at most κ times the DC flow, and the injections in the box or on the ramp between the two boxes.  `linerating_rate`, `linerating_short`, `linerating_check`, `linerating_checkWscc`, and `linerating_assess` state that the module's bytes decode to the module, that its start store is ready, that each export returns the program's result without a trap, and that accepted results satisfy the soundness theorems.  The README's section on the limits of the theorems lists what remains outside them, including Wasmtime's agreement with the formal semantics and the conversion of sensor readings to words.

### Calling the module from JavaScript

The calling convention is that of the Wasmtime host in `tools/wasmtime-host.c`.  An array argument is a block from `alloc`: the length at offset 0 and the words at offsets 8, 16, and onward, little-endian.  The export takes the block's address as an `i64`, which JavaScript passes as a `BigInt`, and returns its tuple as a JavaScript array of `BigInt` values.  The caller releases the argument block after the call, since the call theorems state that a call borrows its arguments and moves no object.  The function `call` below ran in Node 26 against the module of `fix/linerating-azimuth`, instantiated from its bytes with `WebAssembly.instantiate`, and returned `[0n, 778n, 900n]`, the worked example's rating of 778 A until 900 s.

```js
const { instance } = await WebAssembly.instantiateStreaming(fetch(moduleUrl));
const x = instance.exports;

function call(name, words) {
  const ptr = x.alloc(BigInt(8 + 8 * words.length));
  const view = new DataView(x.memory.buffer);
  view.setBigUint64(Number(ptr), BigInt(words.length), true);
  words.forEach((w, i) => view.setBigUint64(Number(ptr) + 8 + 8 * i, BigInt.asUintN(64, BigInt(w)), true));
  const result = x[name](ptr);
  x.release(ptr);
  return result;
}

call("rate", [3, 0, 33315, 30815, 31315, 61, 1000, 0, 3600, 4]);
```

`BigInt.asUintN(64, …)` writes a negative injection as its two's-complement word.  The `DataView` must be created after `alloc`, since an allocation can grow the memory and detach the previous buffer.  The page shows the module's size and its SHA-256, which `crypto.subtle.digest` computes from the fetched bytes, in the provenance line under the header.

## Changes to the programs

### WSCC 9-bus grid

The console's network is the WSCC 9-bus system of Anderson and Fouad, as in MATPOWER's `case9`, with buses numbered as in Anderson and Fouad: generators at buses 1, 2, and 3 connect through step-up transformers to buses 4, 7, and 9, and loads sit at buses 5, 6, and 8.  The branch reactances, per unit on 100 MVA, are 1–4 0.0576, 2–7 0.0625, 3–9 0.0586, 4–5 0.085, 4–6 0.092, 5–7 0.161, 6–9 0.170, 7–8 0.072, and 8–9 0.1008.  The published system runs at 230 kV with loads of 125, 90, and 100 MW, at which Drake lines would carry a fraction of their ratings, so the console runs the network at 138 kV with loads near 330, 240, and 275 MW.  The PTDFs depend only on the reactances, so the rescaling changes no PTDF.

The grid table takes bus 1 as the slack and the other buses in the order 2 to 9, and lists the lines first so that indices 0 to 5 are the dynamically rated lines and 6 to 8 the transformers.  Exact rational arithmetic on the reduced susceptance matrix gives these PTDFs, in ppm rounded to the nearest integer, for an injection at each bus withdrawn at the slack.

| Branch | Bus 2 | Bus 3 | Bus 4 | Bus 5 | Bus 6 | Bus 7 | Bus 8 | Bus 9 |
|---|---|---|---|---|---|---|---|---|
| 4–5 | −638,660 | −384,841 | 0 | −875,147 | −135,135 | −638,660 | −532,902 | −384,841 |
| 4–6 | −361,340 | −615,159 | 0 | −124,853 | −864,865 | −361,340 | −467,098 | −615,159 |
| 5–7 | −638,660 | −384,841 | 0 | 124,853 | −135,135 | −638,660 | −532,902 | −384,841 |
| 6–9 | −361,340 | −615,159 | 0 | −124,853 | 135,135 | −361,340 | −467,098 | −615,159 |
| 7–8 | 361,340 | −384,841 | 0 | 124,853 | −135,135 | 361,340 | −532,902 | −384,841 |
| 8–9 | 361,340 | −384,841 | 0 | 124,853 | −135,135 | 361,340 | 467,098 | −384,841 |
| 1–4 | −1,000,000 | −1,000,000 | −1,000,000 | −1,000,000 | −1,000,000 | −1,000,000 | −1,000,000 | −1,000,000 |
| 2–7 | 1,000,000 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 3–9 | 0 | 1,000,000 | 0 | 0 | 0 | 0 | 0 | 0 |

A positive flow runs from the branch's first bus to its second.  The table fits the program's limits of 16 lines and 16 buses, and the check's input has 1 + 2·8 + 9 = 26 words.  The branch `fix/linerating-grid` adds the grid as a second table with the export `checkWscc`, keeps the test grid and its theorems, and computes the table with `ieee738.py network` from the reactances.

The rounding to ppm makes the table's flows differ from the DC model's by at most half a ppm of each injection, and the theorems now cover it.  [The DC model](NetworkDC.lean) states the flows of the reactances, `checkWscc_sound_dc` bounds every line's flow in that model by its limit plus `margin`, the rounding error over the box, and `wscc_margin_le` bounds the margin by 8 · 2²⁴ / (2 · 10⁶) = 67.108864 kW for every box that the check's range tests accept.  `network_wscc_safe` takes the premise κ·(limit + margin) ≤ rating, so the driver's `check --grid wscc` sends each line's limit converted from its rating by the rule of `limit_kw` and reduced by 68 kW, from which the premise follows.  The reduction does not cover a rating of 0 A, whose converted limit lies below 68 kW and becomes 0, so that the premise fails.  `assess` converts the ratings in the program and rejects a window with such a line with the status `saturated`, and the console sends every window to `assess`.

### Wind direction intervals

The program of `linerating-demo` assumed wind parallel to the conductor, the case of least forced convection, and its table had one coefficient per wind speed.  The console needs the program to credit cross-wind, because the scenario turns on a wind that veers toward a line's axis.  The extension adds to the profile the azimuth of the line's critical span and makes the cooling table two-dimensional, and adds to the input a wind direction interval.  The program computes the least attack angle between the wind and the conductor over the interval and looks up the coefficient for the speed bound and that angle.

The layouts raised both layout versions to 2.  The input gained word 7, the start of the direction interval, and word 8, its width, both in tenths of a degree, with the start below 3,600 and the width at most 3,600, and `short` moved its proposed current to word 9.  The interval runs clockwise from the start, so 3,500 with width 400 means 350° to 30° and needs no special case.  The profile gains the azimuth of the critical span, in tenths of a degree below 1,800, and its entries become triples of speed, least attack angle, and coefficient.

The least attack angle is the smallest angle between a direction in the interval and the conductor's axis, folded into 0° to 90°.  It is 0 when the interval contains the azimuth or its reverse, which includes every interval of width at least 180°, and otherwise it is the smaller fold of the interval's two ends.  The coefficient is the largest coefficient of the entries whose speed is at most the speed bound and whose angle is at most the least attack angle, or 0 when none qualifies.  The specification's snapshot gains the interval, `ModelUntil` gains the premise that the wind direction stays in the interval, and the cooling premise becomes: at wind speeds at least an entry's speed and attack angles at least its angle, the cooling at `T_max` is at least the entry's coefficient times the difference from ambient.

The branch `fix/linerating-direction` implements the extension with these layouts and the user's choices of tenths of a degree and of no angle credit below 0.5 m/s, and [the README](README.md) states its theorems.  `leastAttack_le` and `leastAttack_attained` state that the computed angle is the least attack angle over the interval, `coolCoeff_mono` that the lookup does not decrease in either bound, and `steady_safe`, `short_safe`, and the module theorems keep their statements, with the direction in the premises.  The table's correctness with respect to IEEE 738 stays a premise.  `ieee738.py` generates the entries: IEEE 738's angle factor, K = 1.194 − cos φ + 0.194 cos 2φ + 0.368 sin 2φ, increases on 0° to 90°, so the entry at angle φ takes the least cooling over the ambient range at that angle and the entry's speed, with the margin of 0.98.  The test line's table holds attack angles of 0° to 90° in steps of 10° at wind speeds of 0.5 to 2 m/s in steps of 0.1 m/s and at 3 and 5 m/s, and the angle 0° alone at 0 and 0.3 m/s, 182 entries.

Version 2 held one azimuth, 77°, that of line 7–8, and the user chose per-line azimuths: the branch `fix/linerating-azimuth` raises both layouts to version 3.  The profile table holds the number of lines in word 9 and the azimuths of their critical spans after the entries, and the input names the line in word 9, with `short`'s proposed current moving to word 10.  The test lines' table holds the six lines of [Network](#network), 4–5, 4–6, 5–7, 6–9, 7–8, and 8–9, at 117°, 67°, 164°, 13°, 77°, and 105°, so the console sends each line's index with its words.  At 16:45 in the default scenario, with the scenario's weather from 16:45 to 17:00, the console's margins, and no noise, line 7–8 is rated 959 A for the faulty vane's interval from 311° to 1° and 843 A for an interval that contains the axis, line 4–6 975 A and line 5–7 843 A for the faulty interval, and the standard's formulas give 952 A at the true wind of 1.0 m/s, 11° from the axis.  The estimate of 1,140 A in [Conductor temperature](#conductor-temperature) does not follow from the table at the wind bound of 0.6 m/s, and the user chose that a sensor's fault also shifts its station's forecast, so that the interval sent holds the faulty direction; [Conductor temperature](#conductor-temperature) gives the experiment's outcomes.

### A combined assessment

The command-line driver converts a rating in amperes to a limit in kW with `limit_kw`, at 0.95 per unit voltage and power factor 0.95, outside the proofs.  The user chose an export `assess` that decides a window in one call, and the branch `fix/linerating-assess` adds it.  `assess` takes the six lines' rating inputs and the injection box, rates each line, converts each rating to a limit by a rule in the module's data, ⌊215,718,267 r / 10⁶⌋ kW less 68 kW for a rating of r A, and runs the WSCC check with the rule's transformer limits.  `assess_safe` is `network_wscc_safe` with the premises on the ratings, the line indices, and the limits proved, and `kappa_bound` reduces the premise on the current to a line-to-line voltage of at least 0.95 · 138 kV and a power factor of at least 0.95.  The console decides every window with `assess`: the dispatcher's candidates, the check of the schedule with the ratings in force, and both boxes of a ramp, which `assess_ramp_safe` covers when the two assessments hold the same lines' inputs.  The page no longer converts ratings to limits, and it calls `rate` and `short` only from the panel that calls the module directly and `short` for a short-term current.

### A proof of the PTDF table

The branch `fix/linerating-grid` proves the WSCC table from the grid's reactances.  [The WSCC module](NetworkWscc.lean) holds a rational matrix, which the kernel multiplies with the reduced susceptance matrix in both orders to check that it is the inverse, and checks every table entry against the PTDF that the inverse gives, rounded to the nearest ppm.  `wscc_approximates` states that the table approximates the DC model within the margin, and `wscc_ptdf` states each entry's origin.  The test grid's table stays a premise of `check_sound` and `network_safe`.

### Procedure for each change

Each change to a program follows the existing procedure of the demo.  The implementation edits the specification, the program, and the proofs; builds them with `tools/leanrun`; adds examples by `decide +kernel`, with `import all Init.Data.Nat.Fold` in example modules; and extends `tests/linerating/Axioms.lean`, whose every theorem must depend only on `propext`, `Classical.choice`, and `Quot.sound`.  A change of the compilation's function list changes the function indices of the exports, which `Module.lean` states, so the export theorems need new indices.  The implementation then updates `ieee738.py` and `linerating.py` to the new layouts, runs `uv run tests/linerating/linerating.py cases --random 500` until the module agrees with the mirror on every case, and updates the README and the journal.

## Simulation

### Time

The simulation runs over one scenario day, with the time word counting seconds from midnight.  Rating windows start at :00, :15, :30, and :45, and the simulation advances the grid and the sensors in steps of 10 s and the conductor temperatures in substeps of 1 s.  The playback speeds are 60 times and 900 times real time, and the step buttons move by one window.  The simulation is deterministic, given the scenario, the user's edits, the faults with their times, and a seed for the noise, so stepping back recomputes from midnight to the earlier time, and a counterfactual run with the same seed and no faults gives the comparison curve of the experiments view.

### Network

| Site | Buses | Role | Limits |
|---|---|---|---|
| Alder GS | 1, 4 | Generator, slack, most expensive | 200 MW to 250 MW, transformer T1 275 MVA |
| Birch GS | 2, 7 | Generator, cheapest | 100 MW to 450 MW, transformer T2 475 MVA |
| Cedar GS | 3, 9 | Generator | 50 MW to 325 MW, transformer T3 350 MVA |
| Elm Grove | 5 | Load | 330 MW at the daily peak |
| Fairview | 6 | Load | 240 MW at the daily peak |
| Hollis | 8 | Load | 275 MW at the daily peak |

The loads follow one daily shape, a factor for each hour that the page interpolates linearly, times the load level of the operator panel.  The factors from hour 0 to hour 23 are 0.62, 0.58, 0.56, 0.55, 0.56, 0.60, 0.66, 0.72, 0.78, 0.83, 0.87, 0.91, 0.94, 0.96, 0.98, 0.99, 1.00, 1.00, 0.98, 0.94, 0.88, 0.80, 0.72, and 0.66.  The physical flows come from the exact PTDFs in floating point, and each line's current is its flow divided by √3 times 138 kV times a voltage-and-power-factor product of 0.97 in normal operation.  At Birch 370 MW, Cedar 275 MW, and the peak loads, the flows are 7–8 165.6 MW, 8–9 −109.4 MW, 6–9 −165.6 MW, 4–6 74.4 MW, 4–5 125.6 MW, and 5–7 −204.4 MW, with Alder at 200 MW, which a unit test should reproduce.

The map places the sites at these coordinates on an 820 × 560 canvas with y downward: Birch (150, 150), Hollis (420, 90), Cedar (690, 160), Fairview (640, 380), Alder (430, 470), and Elm Grove (210, 360).  Each line's azimuth, the bearing of its chord on the map, serves as the azimuth of its critical span: 7–8 077°, 8–9 105°, 6–9 013°, 4–6 067°, 4–5 117°, and 5–7 164°, each with its reverse.  The mockup draws each line through intermediate vertices and a line monitor at its middle.

### Weather and scenarios

Three weather stations report ambient temperature, wind speed, wind direction, and irradiance: Hollis WX near Hollis, Cedar WX east of 6–9, and Elm Grove WX west of 4–5.  Each line takes the bounds of its station, and a line between stations takes the worse bound of the two in each quantity: 7–8 from Hollis; 8–9 from Hollis and Cedar; 6–9 and 4–6 from Cedar; and 4–5 and 5–7 from Elm Grove.  The worse bound is the wider ambient interval, the lower wind speed, the union of the direction intervals, and the higher irradiance.

A scenario gives each station hourly values, which the page interpolates linearly, except that a scenario can mark a step, such as the wind veer at 16:30 of the default scenario.  The default scenario, "Hot afternoon, wind veers at 16:30", gives Hollis WX these values, and the other stations follow Hollis with offsets: Cedar WX 0.7 °C warmer, 0.6 m/s windier, and 10° clockwise, and Elm Grove WX 1.0 °C warmer, 0.2 m/s windier, and 5° clockwise.

| Hour | Ambient, °C | Wind, m/s | From, ° | Irradiance, W/m² |
|---|---|---|---|---|
| 0 | 24.0 | 2.6 | 300 | 0 |
| 3 | 22.3 | 2.7 | 302 | 0 |
| 6 | 23.4 | 3.0 | 298 | 20 |
| 9 | 29.4 | 2.6 | 300 | 520 |
| 12 | 34.0 | 1.8 | 298 | 930 |
| 13 | 35.1 | 1.6 | 298 | 960 |
| 15 | 36.6 | 1.3 | 297 | 860 |
| 16 | 37.0 | 1.2 | 297 | 760 |
| 16:30, step | 36.8 | 1.0 | 246 | 690 |
| 17 | 36.4 | 1.0 | 246 | 620 |
| 18 | 35.2 | 1.4 | 244 | 450 |
| 20 | 31.5 | 2.6 | 236 | 90 |
| 21 | 29.8 | 2.9 | 235 | 0 |
| 23 | 27.0 | 3.0 | 232 | 0 |

The true weather is the scenario's value plus seeded noise: ambient within ±0.2 °C, wind speed within ±0.25 m/s with lulls, direction within ±5°, and irradiance within ±3 %.  The scenario list also offers "Calm heat wave", with wind below 0.5 m/s all afternoon and ambient up to 41 °C, and "Cold front at 20:00", with a step to 24 °C, 6 m/s, and 330° at 20:00.  The weather editor changes the hourly values of the selected station by dragging, and "Reset to example" restores the scenario.

### Conductor temperature

The plant integrates the non-steady heat balance of IEEE 738 for each line, with the constants of `ieee738.py`: diameter 28.14 mm, emissivity and absorptivity 0.8, resistance interpolated through 7.283 × 10⁻⁵ Ω/m at 25 °C and 8.688 × 10⁻⁵ Ω/m at 75 °C, elevation 0 m, and heat capacity 1,310 J/(m·K).  Convection is the largest of the two forced forms and the natural form, with the angle factor K at the true attack angle, and solar heating is absorptivity times diameter times irradiance.  Each line starts at its steady temperature at midnight, and the integration uses forward Euler steps.  These constants satisfy the profile's premises: the table's coefficients are at most the standard's cooling with a margin of 0.98, the resistance stays below the bound, and the heat capacity exceeds the bound of 1,300 J/(m·K).

The default scenario reproduces the experiment of the mockup when the Hollis direction sensor reads 90° off from 16:44:10.  The module then rates 7–8 at about 1,140 A for a cross-wind of at least 54°, and economic dispatch raises Birch to its maximum of 450 MW, which puts about 970 A on 7–8.  The true wind blows within 16° of the axis at 1.0 m/s, at which the steady rating is about 930 A, and the conductor passes 100 °C about 26 minutes after the redispatch.  With 1.2 m/s at 15°, the conductor would level near 96 °C, so the outcome of the experiment depends on the scenario's wind, and the table above sets it to 1.0 m/s.  These figures are estimates made before the module took a direction.  The user chose that a station sensor's fault also shifts that station's forecast, so the fault "Hollis WX direction feed wrong" turns the vane's readings and the forecast's directions together.  At 16:44 the fault changes no rating: from 16:45 to 17:30 the wind bound at Hollis lies between 0.31 and 0.48 m/s, below the 0.5 m/s under which the table gives no angle credit, so the module rates 7–8 as for parallel wind while the direction premise fails from 17:00.  At 19:44, with a wind bound near 2 m/s, the fault raises 7–8's rating at 20:00 from 992 A to 1,325 A, and economic dispatch puts up to 1,086 A on 7–8, above the 1,035 A that the true interval allows in the next hour.  The conductor reaches 68.0 °C, since the true wind, about 2 m/s at about 20° from the axis, cools it more than the parallel-wind entries assume.  The heat balance gives the standard's steady rating of 1,025 A for Drake at 100 °C in 40 °C air with a perpendicular wind of 0.61 m/s, which `ieee738.py example` reproduces and which the console shows as the seasonal static rating.

### Sensors and the words they produce

| Sensor | Reading | Error of the reading | Bound sent |
|---|---|---|---|
| Line monitor, one per line | Conductor temperature | within ±0.5 °C | reading + 0.7 °C, rounded up to cK |
| Thermometer, per station | Ambient temperature | within ±0.2 °C | low: the least of the readings and the forecast, less 0.3 °C and the spread; high: the greatest, plus 0.3 °C and the spread |
| Anemometer, per station | 10-minute minimum of the wind speed | within ±0.1 m/s | the lesser of the minimum and the forecast's least value, less 0.2 m/s and the spread, rounded down to cm/s, at least 0 |
| Vane, per station | 10-minute range of the direction | within ±5° | the union of the range and the forecast's range, widened on each side by 10° and the spread, in tenths of a degree |
| Pyranometer, per station | Irradiance | within ±3 % | the greater of the reading and the forecast's greatest value, increased by 3 % and then by the spread, rounded up |

The forecast for a window is the scenario's values over the window, and the spread is 0.5 °C, 0.2 m/s, 10°, and 5 % of irradiance in normal operation and 0 under the fault "Forecast spread: none".  These margins exceed the sum of the noise and the sensor error in each quantity, so no premise fails without a fault, and without the spread they fall short of it, so that lulls and gusts can break a premise.  Each conversion rounds in the direction that keeps the bound, as `linerating.py` does: temperatures to cK with the low end down and the high end up, wind speed down, irradiance up, and the direction interval outward.  A sensor's fault at a station shifts that station's forecast by the same amount, since the forecast service corrects the scenario's forecast with the station's data, so the fault reaches both terms of each bound.  The words sent are the only input of the module, and the premise monitor compares them with the simulation's true values over the window.

### Ratings, checks, and dispatch

At 5 minutes before each window, the dispatcher calls `assess` for each candidate with each line's words for the window, the snapshot time set to the window's start and the forecast bounds, and the ratings of the first assessment are the provisional ratings.  The dispatcher brings every line's flow under its provisional limit before the window starts.  At the window's start the console calls `assess` with the schedule's box and each line's words with the measured conductor bound and the window's bounds, and the ratings of that assessment are the ones in force until the expiry.  A rating depends on the weather bounds and not on the conductor bound, which decides only acceptance.  The bounds in force combine the readings of the last 10 minutes with the forecast for the window, so they can be lower than the provisional ones: from 11:00 to 19:00 in the default scenario, the ratings in force fall below the provisional ones by up to 0.5 % on 4–5 and 2.3 % on 5–7, the lines that bind at the peak, and by up to 6.9 % on 6–9, which keeps a wide margin.  The dispatcher therefore plans each window with a margin of 2 %: it takes a candidate only when `assess` accepts it and every line's worst-case flow over the box, in the grid table's model, stays within the line's limit from the assessment less 2 %, rounded down.  The margin is an operating policy of the dispatcher and runs in the page, with the reference model's `checkWith`: it can only reject candidates that `assess` accepted, so every applied decision rests on `assess_safe`, and the provenance line says so.  Without the margin, the default scenario and the cold front each have a window without an accepted assessment, and the calm heat wave has a ramp that leaves every accepted box.  If the assessment of the current schedule's box with the ratings in force rejects it at a window's start, the dispatcher redispatches at once to the first economic schedule whose own box passes with those ratings, and the premise monitor records the box premise failing during that ramp of 60 s unless the ramp stays inside the new box.

The check's box has, for each generator, its scheduled output ± 10 MW; for each load, its forecast for the window times 1 ± the load spread of the operator panel, 2 % by default; and for buses 4, 7, and 9, the interval [0, 0].  `assess` converts a line's rating by the module's rule, which gives 179,625 kW for 833 A, and the rule holds each transformer's limit, its MVA rating times 0.95 in kW less 68 kW, since `checkWscc_sound_dc` bounds every branch's flow by its limit plus the margin.  Each transformer is sized at its generator's maximum divided by 0.95, so that T1, T2, and T3 carry 250, 450, and 325 MW: with T1 at 250 MVA, its limit of 237.5 MW left no room above Alder's 200 MW for the box's ±10 MW at two generators, the load spread, and the load's rise within the window, and the check rejected every dispatch from 05:55 in the default scenario.  The assessment rejects a window in which a line has no rating, with the status `rating`, or a rating whose power lies below 68 kW, which under the rule is only a rating of 0 A, with the status `saturated`.  The conversion is valid while each line's current is at most its flow divided by √3 times 138 kV times 0.95 times 0.95, which holds while the voltage-and-power-factor product stays at least 0.9025.  The simulation keeps the product at 0.97 except under the fault "Voltage sag".

Economic dispatch tries Birch from its maximum downward in steps of 10 MW, sets Alder at its minimum of 200 MW, gives Cedar the rest within its limits, and calls `assess` on each candidate's box.  The provisional dispatch for window W+1, made five minutes before W+1 during window W, prefers in that order the first candidate whose box passes both under W's limits in force with W's loads and under W+1's provisional limits with W+1's loads, and ramps to it at once over 60 s.  The ramp then runs between two boxes that `assess` accepted with W's words, the window's box and the candidate's, and `assess_ramp_safe` covers the window: the injections lie in the first box before the ramp, on the ramp during it, and in the second box after it.  The theorem covers one ramp per window, so a second ramp in a window fails the box premise.  When no candidate passes both, the dispatcher takes the first candidate that passes W+1's check and ramps at W+1's start, and that ramp runs between two accepted boxes when the old schedule's box also passes under W+1's limits with W+1's loads; otherwise the premise monitor records the box premise failing for the ramp's 60 s.  When no candidate passes with Alder at its minimum, the dispatcher raises Alder, the most expensive unit, in steps of 10 MW up to 250 MW and repeats the search for Birch at each step.  When still no candidate passes for W+1, it sheds every load in proportion, in steps of 1 % up to 15 %, from W+1's start, and repeats the search at each step; the shed loads enter the check's box for W+1 and the plant from W+1's start, the header and the operator panel show the curtailment, and the event log records each change as an operator action.  When a candidate passes with 1 % less curtailment than in force, the dispatcher restores that 1 % at the next window's start.  Before it defers a redispatch to W+1's start, the dispatcher repeats the search for a candidate that passes both W's check and W+1's with W+1's curtailment raised in steps of 1 % up to 15 %, and defers only when none passes.  W's check of such a candidate uses W's loads less the candidate's curtailment, and a candidate that passes both checks only with more curtailment than in force takes that curtailment at once: the simulation sheds the load linearly over the 60 s of the generators' ramp, together with the generators.  Each load at a time t of the ramp is then μ·ℓ(t) + (1 − μ)·ℓ(t)·(1 − c) for the curtailment c and the ramp's fraction μ, with ℓ(t) in the first box and ℓ(t)·(1 − c) in the second, so every injection lies on `InRamp` of the two boxes with one μ for all buses, which `assess_ramp_safe` covers; a step in the loads during a ramp would leave it.  When no candidate passes with 15 % shed, the console raises an alarm and keeps the last dispatch.  The user chose curtailment because the design's acceptance test asks that no premise fail on any scenario's day without faults, and the calm heat wave needs about 13 % less load at its peak.  Switching to manual dispatch cancels a redispatch that waits for the next window's start, and the curtailment stays where it was while the operator dispatches by hand.  The user rejected a rule that required one box covering both the old and the new outputs: such a box holds corners that the ramp never visits, so the check rejected it at most redispatches that move both generators, and it kept a schedule that the limits in force rejected inside every later box, which froze the dispatch from 09:30 in the default scenario and ran 7–8 past 100 °C at 16:44:50.  Manual dispatch takes the slider values and calls `assess` on their box with the words in force.  A rejected manual dispatch does not take effect unless the fault "Dispatch past the check" is on.

### Premise monitor

For each line and window, the premise monitor records the words sent and the true values from the window's start to the present, and marks each premise as holding or failing since a time.

| Premise | True value compared | Lean premise |
|---|---|---|
| Conductor at the snapshot at most word 2 | Plant temperature at the window's start | `ModelUntil.temp_start` |
| Ambient in the interval | Least and greatest true ambient | `ModelUntil.ambient` |
| Wind speed at least the bound | Least true wind speed | `ModelUntil.wind` |
| Wind direction in the interval | True directions | `ModelUntil.direction` |
| Irradiance at most the bound | Greatest true irradiance | `ModelUntil.irradiance` |
| Cooling at least the table | Plant cooling at `T_max` against the entry used | `ModelUntil.cooling` |
| Current at most the rating | Greatest true current | `Carries` |
| Injections in the window's box | The injections from the window's start against the box of the window's first accepted assessment, or, when the window has one ramp to a second box accepted with the same lines' inputs, against `InRamp` of the two boxes in the form of `inRamp_iff`: for one μ in [0, 1], every bus's injection lies between μ times the first box's ends plus 1 − μ times the second's; a second ramp in the window fails the premise | `hinj` of `assess_safe`, or `hramp` of `assess_ramp_safe` |
| Current at most κ times the flow | Least voltage-and-power-factor product against 0.9025 | `hcur` of `assess_safe` |
| Flows follow the DC model of the reactances | Line outages | The model of `checkWscc_sound_dc` and `assess_safe` |

`assess_limit_premise` proves the premise κ·(limit + margin) ≤ rating from the module's conversion, so the monitor no longer compares it.

When any premise fails, the theorem gives no bound for that line and window, and the console says so in a banner and in the event log.  When a conductor exceeds `T_max`, the console names the failed premises, and when none failed, which the theorems exclude, the console reports an inconsistency in the simulation.  A failed premise need not overheat the conductor: a short lull below the wind bound usually does not, and the console should show such failures without alarm colours on the map.

## Interface

### Layout and visual rules

The page is a single document with a header, a provenance line, an optional alarm banner, and a grid of panels on a light grey ground.  At widths of at least 1,360 px the panels form a wide left column and a narrow right column, and below that they stack.  The style is that of an operator's console: flat white panels with 1 px borders and 8 px radii, no shadows, no gradients, no animation beyond the moving clock and the advancing curves.  Every control is a native `button`, `input`, `select`, or `label`, with an accessible name, and the map and charts are inline SVG with `role="img"` and a text description.

| Token | Value | Use |
|---|---|---|
| Ground | #e9ecf0 | Page background |
| Panel | #ffffff, border #d3d8df | Panels |
| Text | #17202b, muted #556070 and #3d4756 | Text |
| Accent | #1f4f99 | Selected buttons, primary actions, rating curves |
| Line below 80 % | #5b697b | Map lines by current over rating |
| Line 80 % to 95 % | #b86208 | Map lines and current curves |
| Line above 95 %, alarm | #9f1d1d, tint #fbeaea | Map lines, `T_max`, failed premises |
| Secure | #175a31 on #e2f0e6 | Accepted checks |
| Fault | #8a5a00 on #fff3d6 | Active faults |
| Wind | #2c6aa8 | Stations and wind arrows |

The mockup uses Inter for text and IBM Plex Mono for numbers and words, from Google Fonts, with system fonts as the fallback.  Numbers that change, such as currents, ratings, and words, use the monospaced face so that columns stay aligned.  The page uses no framework and no build step: plain ES modules, SVG, and CSS.

### Console view

| Panel | Contents and controls |
|---|---|
| Header | Title and system; step back, pause or play, step forward; speed; date, time, and the current window; the Experiments button with the number of active faults; the network status from the last check; the curtailment in force; an alarm chip when a conductor exceeds `T_max` |
| Provenance line | "Ratings, limits, network checks and short-term durations are return values of the verified WebAssembly module, which decides each window with one call of assess. The grid, weather and sensors are simulated in this page. The dispatcher's 2 % planning margin runs in this page and can only reject candidates that assess accepted.", then the module's name, size, and SHA-256 |
| Network map | The map of [Network](#network) with each line coloured by current over its rating in force, a label of current, rating, and percentage per line, a halo on the selected line, line monitors, stations with wind arrows, generator and load labels, a legend, a scale, and north; toggles for wind, sensors, and static ratings, and a choice of map or one-line diagram |
| Selected line | Name, conductor, length, critical span, and azimuth; the dynamic rating and its expiry, the seasonal static rating of 1,025 A, the current and its share of the rating, and the conductor temperature; a sentence explaining the last change of rating; a chart of the day's ratings, static rating, and current, with the module's ratings as steps per window and a forecast after the present; a chart of the conductor temperature with the line monitor's band and `T_max` |
| Premises sent | The selected line's words in the assessment at the window's start, in physical units with their sources, the line's result with its limit, the theorem, and a link that shows the raw words; a field for a short-term current and an Evaluate button that calls `short` and shows the duration, its end, and the theorem |
| Weather | Station tabs; the scenario list; Reset to example; for the selected station, a draggable hourly curve of each quantity with the present value and its sensor error; the direction row shades the directions within 15° of the selected line's axis |
| Event log | Time, call, inputs, result, and theorem of each module call, operator action, and experiment, newest first, with filters for ratings, assessments, and experiments |

Clicking a line on the map selects it for the selected-line and premises panels.  The current-over-rating colouring uses the rating in force, and the "Static ratings" toggle recolours the map by the seasonal static rating so that the user sees what a static operator would have allowed.  The one-line diagram draws the 9 buses in the standard WSCC arrangement with the same labels, and it can follow the map in a later version.

### Experiments view

The experiments view keeps the header, the provenance line, and the map, and replaces the other panels.

| Panel | Contents and controls |
|---|---|
| Alarm banner | When a conductor exceeds `T_max`, the line, the time it passed 100 °C, the temperature, the failed premises with their sent and true values, the theorem that no longer applies, and Clear all faults |
| Operator | Economic or manual dispatch; sliders for Birch and Cedar; Alder's output as a bar, since it is the slack; a slider for the load level from 90 % to 110 %; the curtailment in force and the next window's; the load spread of the check; a sentence on the dispatch rule |
| Faults | One row per fault, with its setting and the premise and theorem that it breaks, listed in the next table; the active rows tinted; Clear all |
| Call the module directly | A choice of `rate`, `short`, `check`, or `checkWscc`; a table of the input words with their fields, editable values, and their reading in physical units, invalid words outlined; Add word and Remove word; Call; the result words, the status name, and the statement of the matching `_iff` theorem; presets; a button that runs 1,000 random inputs and reports the statuses, traps, and differences from the JavaScript reference model |
| Premise monitor | For the selected line and window, each premise with the word sent, the true value, and whether it holds; a sentence on the consequence; a chart of the conductor temperature with the fault's start, `T_max`, the moment it was passed, and the counterfactual run without faults |
| Event log | As in the console view, with experiments and premise failures; a premise failure names the theorem with "premise failed" |

Calls from "Call the module directly" go to the same module instance and leave the simulation unchanged.  Every word field accepts any decimal from 0 to 2⁶⁴ − 1 and, for `check`, negative injections, which the page converts to their words.  The presets and their results under the module of `fix/linerating-azimuth`, from runs of `linerating.wasm` in Node, are these.

| Preset | Words | Result |
|---|---|---|
| Worked example | `rate` 3, 0, 33315, 30815, 31315, 61, 1000, 0, 3600, 4 | accepted, 778 A, expiry 900 |
| Ambient low above high | `rate` 3, 0, 33315, 31315, 30815, 61, 1000, 0, 3600, 4 | `order` |
| Ambient 35 °C to 55 °C | `rate` 3, 0, 33315, 30815, 32815, 61, 1000, 0, 3600, 4 | `ambient` |
| Conductor at 101 °C | `rate` 3, 0, 37415, 30815, 31315, 61, 1000, 0, 3600, 4 | `hot` |
| Version 2 | `rate` 2, 0, 33315, 30815, 31315, 61, 1000, 0, 3600, 4 | `version` |
| Nine words | `rate` 3, 0, 33315, 30815, 31315, 61, 1000, 0, 3600 | `length` |
| Conductor word 2⁶⁴ − 1 | `rate` 3, 0, 18446744073709551615, 30815, 31315, 61, 1000, 0, 3600, 4 | `range` |
| Time 2⁴⁰ s | `rate` 3, 1099511627776, 33315, 30815, 31315, 61, 1000, 0, 3600, 4 | `range` |
| Direction start 360° | `rate` 3, 0, 33315, 30815, 31315, 61, 1000, 3600, 0, 4 | `range` |
| Direction width 360.1° | `rate` 3, 0, 33315, 30815, 31315, 61, 1000, 0, 3601, 4 | `range` |
| Cross-wind at 16:45 | `rate` 3, 60300, 34315, 30875, 31055, 60, 709, 3110, 500, 4 | accepted, 959 A, expiry 61200 |
| Wind near the axis at 16:45 | `rate` 3, 60300, 34315, 30875, 31055, 60, 709, 2210, 500, 4 | accepted, 843 A, expiry 61200 |
| Short at 16,384 A | `short` with 16384 after the worked example | `range` |
| Short from 100 °C | `short` 3, 0, 37315, 30815, 31315, 61, 1000, 0, 3600, 4, 1300 | accepted, 0 s |
| Line index 6 | `rate` 3, 60300, 34315, 30875, 31055, 60, 709, 3110, 500, 6 | `line` |
| Cross-wind at 16:45 on line 4–6 | `rate` 3, 60300, 34315, 30875, 31055, 60, 709, 3110, 500, 1 | accepted, 975 A, expiry 61200 |

A fuzzing run of 1,000 inputs against the module of `linerating-demo`, with lengths of 0, 1, 6, 7, and 8 words and words drawn from the full range, small values, values near the bounds, and values near 2⁶⁴, returned 506 `length`, 145 `version`, 348 `range`, and 1 `order`, with no trap and no difference from the Python mirror.  For layout version 3 the lengths around 10 and 11 words take that role.  The page's fuzzing button should mix in valid inputs with random perturbations, so that accepted results also occur, and compare each result with the JavaScript reference model.

| Fault | Setting | Premise it breaks | Theorem |
|---|---|---|---|
| Hollis WX direction feed wrong | degrees, added to the vane's readings and the station's forecast | Wind direction in the sent interval | `rate_sound` |
| Hollis WX anemometer bias | m/s | Wind speed at least the bound | `rate_sound` |
| Hollis WX thermometer bias | °C | Ambient in the interval | `rate_sound` |
| Line monitor bias, selected line | °C | Conductor at most the bound at the snapshot | `rate_sound` |
| Forecast spread | normal or none | Weather in the interval for the whole window | `rate_sound` |
| Dispatch past the check | off or on | Current at most the rating | `rate_sound` |
| Voltage sag at Hollis | per unit | Current at most κ times the flow | `assess_safe` |
| Line at 2,000 m elevation | off or on | Cooling at least the table | `rate_sound` |
| Open a line | none or a line | Flows follow the DC model of the reactances | `assess_safe` |

Sensor faults change the readings that the sensors produce and the forecast of their station, so the words keep their usual form and the module cannot detect the fault.  "Dispatch past the check" lets manual dispatch take effect when the check rejects it.  "Voltage sag" lowers the plant's voltage at Hollis so that the same flow carries more current than the conversion assumes.  "Line at 2,000 m elevation" runs the plant's heat balance at a lower air density than the sea-level table assumes.  "Open a line" removes a branch from the plant's network, so the plant's flows no longer follow the intact network's DC model, which the module's table approximates.

## Experiments and expected outcomes

| Experiment | Module | Premise monitor | Plant |
|---|---|---|---|
| Hollis WX direction feed wrong, +90° at 16:44 in the default scenario | Ratings unchanged, since the wind bound stays below 0.5 m/s, where the table gives no angle credit | Direction fails from 17:00 | No change |
| The same fault at 19:44 | 7–8 rises from 992 A to 1,325 A at 20:00 | Direction fails from 20:00 | Economic dispatch puts up to 1,086 A on 7–8, above the 1,035 A of the true interval, and the conductor reaches 68.0 °C |
| Anemometer bias +1.0 m/s at 16:00 | Accepts higher ratings on Hollis lines | Wind speed fails | 7–8 heats toward or past 100 °C, depending on the dispatch |
| Thermometer bias −5 °C at 15:00 | Accepts higher ratings | Ambient fails | Small heating beyond the rating's assumption |
| Monitor bias −10 °C on 7–8 while it runs near 95 °C | Computes `short` durations from a temperature 10 °C too low, and accepts `rate` calls when the true temperature exceeds `T_max` | Conductor at the snapshot fails | A short-term current accepted for its full duration runs the conductor past 100 °C |
| Forecast spread none, default scenario | Accepts slightly higher ratings | Wind speed fails during lulls | Usually no overheating, which shows that a failed premise is not an overload |
| Dispatch past the check, Birch 450 MW at 16:45 | `assess` reports the check's `overload` on 5–7, the least overloaded line, and 7–8's worst case also exceeds its limit | Current at most the rating fails | 7–8 passes 100 °C |
| Voltage sag 0.90 per unit at Hollis | `assess` accepts as before | κ premise fails | Currents on Hollis lines rise about 10 % for the same flows |
| Elevation 2,000 m | Ratings unchanged | Cooling fails | Conductors run hotter than the ratings assume |
| Open 5–7 at 16:00 | `assess` accepts, since it uses the intact network's PTDFs | PTDF premise fails, then current at most the rating | Birch's whole output flows on 7–8, which carries about 1,850 A, and 6–9 and 4–5 also exceed their ratings |
| Any malformed words | Rejects with the status of the first failing condition | No change | No change |

These outcomes are the console's acceptance tests: each experiment should produce the listed module result and premise failure, and the plant outcome should follow from the simulation's models within the stated tolerances.  Without faults, no premise should fail and no conductor should exceed `T_max` in any scenario, which a test should run for each scenario over a whole day.  With the module of `fix/linerating-assess` at `b170b1c91`, SHA-256 3f529644…b82a, which decides each window in one call of `assess`, the dispatcher's steps of Alder, curtailment that starts with the generators' ramp when the next window needs it, and the planning margin of 2 %, no premise fails and no conductor exceeds `T_max` on any scenario's day without faults.  The results equal those of the separate calls of `rate` and `checkWscc` with the page's conversion, and the reference model gives the same.  The default scenario sheds up to 8 % of the load from 12:40, starting the curtailment with a ramp six times, has 37 windows that rest on `assess_ramp_safe`, and its hottest conductor, 4–5, reaches 73.1 °C.  The calm heat wave sheds up to 13 % from 10:55, starting it with a ramp ten times, has 37 such windows, and reaches 78.3 °C on 6–9, and the cold front matches the default scenario with 35 such windows.

## Testing

The implementation needs a JavaScript reference model of the programs: `rateWith`, `shortWith`, `checkWith`, and `assessWith` with `BigInt` arithmetic, ported from `ieee738.py`'s `rate_words`, `short_words`, `check_words`, `assess_words`, and `attack`, with a copy of the module's rule, whose transformer limits a test compares with the module's at each limit.  A Node test, with no dependencies, compares the module with the reference model on the edge cases and random inputs of `linerating.py cases`, and a second test compares the reference model with the Python mirror on the same inputs.  Unit tests check the DC flows of [Network](#network), the PTDFs of the grid table, the conversion of readings to words with its rounding directions, the steady rating of 1,025 A of the standard's example, and the premise monitor on constructed trajectories.  A browser test can load the page in Playwright, which this environment provides but the repository does not list as a dependency, run the default scenario to 17:10 with the direction fault, and compare the event log with the expected outcomes.

The module must be built, never committed: `build/` is ignored, and the page loads the module from a URL that a query parameter can set.  During development, a static server at the repository's root serves the page and `build/verified/linerating.wasm` together.  Screenshots, test outputs, generated tables, and packaged sites stay out of the repository, and the `.gitignore` must cover any new output directory before the first build that writes to it.

## Files and hosting

The page's code could live in `Demos/LineRating/console/`, with `index.html`, a module host, the reference model, the simulation, and the interface as separate ES modules, and its tests in `tests/linerating/console/`.  The location is an open decision.  GitHub Pages can serve the page, the scripts, and the module as static files.  Since the module must not enter the repository, either a GitHub Actions workflow builds the verified compiler, the compilation, and the module and deploys the site, or a separate repository receives the built module.  The workflow builds the closure of Mathlib that the programs need, which took about 50 minutes from source in this environment, where the proxy blocked Mathlib's cache, and the verified compiler, which took about 70 more.  A GitHub runner should be able to use the cache.

## Open decisions

| Decision | Options | Recommendation |
|---|---|---|
| Voltage and loads | 138 kV with loads near 330, 240, and 275 MW; the published 230 kV and loads with a smaller conductor | 138 kV, so that Drake ratings bind |
| Grid table | A second table and export for the WSCC grid; replacing the test grid | Decided: a second table and the export `checkWscc` |
| Direction words | Tenths of a degree with start and width; whole degrees | Decided: tenths of a degree |
| Angle credit at low wind | Credit at every speed; no credit below a speed such as 0.5 m/s | Decided: no credit below 0.5 m/s |
| Rating lead time | Provisional ratings 5 minutes ahead; ratings only at the window's start | 5 minutes ahead |
| `assess` export | One call per window with the conversion proved; separate calls with the conversion in JavaScript | Decided: one call of `assess` per decision, from `fix/linerating-assess` |
| PTDF proof | A kernel-checked identity; the table as a premise | Decided: proved for the WSCC table in `NetworkWscc.lean`, with the rounding in the theorems |
| Direction experiment | Change the vane rule under the fault, for example to drop the forecast's range; change the scenario's wind; keep the rules, under which the fault gives no cross-wind credit | The user's choice |
| Azimuths of the console's lines | A profile table and an export per line; the azimuth as an input word; one profile per line selected by a line index | Decided: one profile per line selected by a line index, layout version 3 |
| Fonts | Google Fonts; system fonts | The user's choice, since Google Fonts is a third-party resource |
| Code location and hosting | `Demos/LineRating/console/` with a Pages workflow; a separate repository | The user's choice |

## Corrections to the mockup

The mockup's console board shows 7–8 above its new rating for a minute after 16:30, because it rates at the window's start and redispatches afterward.  Under the rule of provisional ratings, the dispatcher acts at 16:25 and the current stays below 833 A at 16:30.  The board shows a seasonal static rating of 1,012 A, where the standard's example gives 1,025 A.  The experiments board's dispatch, Birch 440 MW, Cedar 175 MW, and Alder 248 MW, does not follow the economic dispatch rule, which gives Birch 450 MW, Cedar 195 MW, and Alder 200 MW and puts about 970 A on 7–8, so the conductor passes 100 °C near 17:12 rather than at 17:07:29.  The board's ratings of 1,138 A and 821 A are estimates made before the direction extension, whose module gives 959 A and 843 A for the two intervals at 16:45.  The irradiance and ambient values that the mockup shows at Hollis at 16:45 differ from the scenario table by small amounts, and the implementation uses the table.

## Repository rules

The repository's `CLAUDE.md` governs prose, code, and commits, and `AGENTS.md` governs Lean builds and checks.  Every Lean command runs through `tools/leanrun`, and the user authorized `LEANRUN_LOCAL=1` in the cloud environment of this work, which has no systemd user bus, and a new environment needs the user's authorization again.  Python runs with `uv run` and a PEP 723 block, the user approves any new dependency, and critical design decisions, including those of [Open decisions](#open-decisions), go to the user before the work that depends on them.  The user asked for frequent commits and pushes to the branch `linerating-demo` and for no build artifacts of any kind in the repository.
