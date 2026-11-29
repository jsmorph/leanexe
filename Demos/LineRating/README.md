# Line rating: dynamic ratings of overhead conductors and a network flow check

Grid operators raise the capacity of installed transmission lines by rating each conductor from measured weather instead of fixed seasonal assumptions, a practice called dynamic line rating.  The rating is the largest current at which the conductor stays at or below its maximum temperature, which the line's clearances to the ground and its annealing set.  A rating that overstates the cooling lets the conductor sag below its clearance, so the gain in capacity rests on the correctness of the computation and on the bounds that the sensors supply.  This demo contains three programs in the verified compiler's dialect and the theorems that connect each to a physical model.  [The rating program](Program.lean) computes a steady-state rating and a short-term duration for one conductor from sensor intervals, and [the network program](NetworkProgram.lean) checks that every injection in a box keeps every line's DC power flow within its limit, which can be a dynamic rating.

## The thermal model

[The specification](Spec.lean) states the transient heat balance of IEEE Std 738-2012 per unit length of conductor, `C · dT/dt = I² R(T) + q_s − q_cool(T)`, in the program's units: temperatures in centikelvin (cK), resistance in nΩ/m, heat in nW/m, heat capacity in nJ/(m·cK), wind speed in cm/s, irradiance in W/m², and currents in A.  A trajectory gives the conductor temperature and its right derivative, the current, the ambient temperature, the wind speed, the irradiance, the solar heating, the resistance as a function of conductor temperature, the cooling as a function of time and conductor temperature, and the heat capacity.  The cooling is a function of conductor temperature so that a premise can state what the cooling would be at `T_max` at a time when the conductor is cooler.  The model takes no position on the form of the convective and radiative terms: the premises bound them, and the standard's formulas enter only through the profile's cooling table.

`ModelUntil` states the premises from the snapshot's time `t_m` to a time `t`.  The snapshot holds an upper bound of the conductor temperature at `t_m`, an ambient interval, a lower bound of the wind speed, and an upper bound of the irradiance, and the premises state that the trajectory stays within them.  The profile holds `T_max`, a bound `R_max` of the resistance from the cooling table's least ambient temperature to `T_max`, the product `αD` of absorptivity and diameter, the ambient range of the cooling table, the window, a heat capacity bound `C_min`, and up to eight entries of the cooling table.

| Premise | Statement |
|---|---|
| Start | The conductor temperature at `t_m` is at most the snapshot's bound. |
| Heat balance | The temperature is continuous, `rate` is its right derivative, and `C · rate = I² R(T) + q_s − q_cool(t, T)`, with `C > 0`. |
| Resistance | `0 ≤ R(T) ≤ R_max` for `T` from the table's least ambient temperature to `T_max`. |
| Weather | Ambient temperature lies in the snapshot's interval, wind speed is at least its bound, and irradiance is at most its bound. |
| Solar heating | `q_s ≤ 1000 · αD · irradiance`, which converts μm times W/m² to nW/m. |
| Cooling table | For each entry `(v_j, h_j)`, at a wind speed of at least `v_j` and an ambient temperature in the table's range, `q_cool(t, T_max) ≥ h_j · (T_max − T_a)`. |
| Short-term rule only | `q_cool(t, T) ≥ 0` at every `T` at or above ambient, and `C ≥ C_min`. |

The cooling table is the premise that carries the standard's physics.  [The table script](../../tests/linerating/ieee738.py) computes each entry from the convective and radiative terms of IEEE 738-2012 at a conductor temperature of `T_max`, for wind parallel to the conductor, whose angle factor 0.388 is the standard's least, as the least ratio of cooling to temperature difference over the ambient range in steps of 0.01 K, scaled by 0.98 and rounded down.  The forced-convection terms increase with wind speed, so an entry bounds the cooling at every speed at least its own.  No theorem states that the table bounds the standard's cooling, because the grid over ambient temperatures and the margin make the minimum a computed one.  The script reproduces the rating of 1,025 A of the standard's worked example for a Drake conductor at 100 °C in 40 °C air with a perpendicular wind of 0.61 m/s.

## The steady-state rating

`rateWith line xs` reads seven input words: the layout version, `t_m`, the conductor bound, the ambient interval, the wind bound, and the irradiance bound.  It rejects an input of another length or version, a word out of range, an unordered ambient interval, an ambient interval outside the table's range, and a conductor bound above `T_max`.  The cooling coefficient `h` is the largest coefficient of the entries whose speed is at most the wind bound.  A current `I` passes the steady-state test when `I² R_max + 1000 αD G⁺ < h (T_max − T_a⁺)`, and the program returns the largest current below `2^14` A that passes, by a bisection of 14 steps, or the status `noRating` when 0 A fails.  The rating expires at `t_m + W`.

At a time when the conductor is at `T_max`, the heat balance and the premises bound the heating of a current at most the rating below the cooling, so the temperature's right derivative is negative there.  `steady_safe` concludes with Mathlib's `image_le_of_deriv_right_lt_deriv_boundary` that the temperature never exceeds `T_max` on `[t_m, t]`.  The strict inequality of the test makes the derivative strictly negative at the boundary, which the barrier theorem requires.

## The short-term duration

`shortWith line xs` reads an eighth word, a proposed current `I_e` below `2^14` A, typically above the steady-state rating, and returns the time for which the conductor stays at or below `T_max` with that current.  The rule starts a ramp at `T₀`, the larger of the conductor bound and the ambient bound, and allows the largest duration `d` up to the window with `(I_e² R_max + 1000 αD G⁺) d < C_min (T_max − T₀)`, the whole window when the heating is 0, and 0 when `T₀ = T_max`.  The rule gives no credit for cooling, so it is the adiabatic bound of the standard's transient calculation, made conservative by the larger start and the least heat capacity.

`short_safe` applies the same barrier theorem to the ramp from `T₀` at `t_m` to `T_max` at `t_m + d`.  On the ramp the conductor is at or above ambient, so its cooling is at least 0, and its resistance is at most `R_max`, so the heating raises the temperature more slowly than the ramp rises.  The temperature therefore stays at or below the ramp, and the ramp ends at `T_max`.

## The network flow check

`checkWith grid xs` reads a grid table of power transfer distribution factors (PTDFs) in ppm for up to 16 lines and 16 buses besides the slack bus, and an input of injection intervals in kW for the buses and limits in kW for the lines, with signed values as `Int64` words.  Under the DC power flow model, the flow of line `l` is `Σ_k PTDF[l][k] p_k / 10⁶` kW.  Over a box of injections, the flow of a line is largest when each term takes the larger of its values at the ends of its bus's interval, and least when each takes the smaller, so the sums of these values are the exact extremes over the box.  The check accepts when both extremes of every line lie within its limit, and otherwise names the least line that fails.

[The network specification](NetworkSpec.lean) states the DC flow over the reals.  `flow_within` proves that a secure line carries at most its limit for every injection in the box, and `secure_lines_safe` joins the check with the steady-state rule: when each line's limit, times a factor `κ` that bounds the line's current by its flow, is at most a rating that passes that line's test, every conductor stays at or below its `T_max` for every injection in the box.  The factor is a premise because the DC model has no currents: for a three-phase line at a voltage of at least `V` volts and a power factor of at least `pf`, `κ = 1000 / (√3 V pf)` A/kW bounds the current of a flow in kW, and the DC model's error in the flow enters the same premise.

## Theorems

`tests/linerating/Axioms.lean` prints the axioms of every theorem below and of every example, and each names only `propext`, `Classical.choice`, and `Quot.sound`, or `propext` alone for `line_valid` and `grid_valid`.

| Theorem | File | Hypotheses | Conclusion |
|---|---|---|---|
| `steady_safe` | [`Window.lean`](Window.lean) | A current `i` that passes the steady-state test, a conductor bound at most `T_max`, an ambient interval in the table's range, `ModelUntil` until `t`, and current at most `i` | The conductor temperature is at most `T_max` on `[t_m, t]`. |
| `short_safe` | [`Window.lean`](Window.lean) | A current and duration `d` that pass the short-term test, the same bounds, `t ≤ t_m + d`, the short-term premises until `t`, and current at most `i` | The conductor temperature is at most `T_max` on `[t_m, t]`. |
| `admitted_exists` | [`Window.lean`](Window.lean) | An ordered ambient interval below `T_max` and coefficients at most `2^30` | Some trajectory meets both rules' premises until every `t` and carries no current, so the safety theorems are not vacuous. |
| `rateWith_iff`, `shortWith_iff` | [`Rate.lean`](Rate.lean) | A valid profile table | Each program accepts exactly when the input is valid, the conductor bound is at most `T_max`, and, for the rating, 0 A passes. |
| `rateWith_rating` | [`Rate.lean`](Rate.lean) | A valid table and an accepted rating | The rating passes the steady-state test, lies below `2^14` A, is at least every current below `2^14` A that passes, and expires at `t_m + W`. |
| `shortWith_duration` | [`Rate.lean`](Rate.lean) | A valid table and an accepted duration | The duration passes the short-term test, lies within the window, and is at least every duration within the window that passes. |
| `rate_sound`, `short_sound` | [`Theorems.lean`](Theorems.lean) | The test line, an accepted result, and the premises | The conductor temperature is at most `T_max` on `[t_m, t]`. |
| `rate_admits`, `short_admits` | [`Theorems.lean`](Theorems.lean) | The test line and an accepted result | Some trajectory meets the premises. |
| `flow_within`, `secure_flows` | [`NetworkSpec.lean`](NetworkSpec.lean) | A secure line or grid and injections in the box | Each line's DC flow is at most its limit in magnitude. |
| `secure_lines_safe` | [`NetworkSpec.lean`](NetworkSpec.lean) | A secure grid, ratings that pass each line's test, `κ` times each limit at most the rating, current at most `κ` times the flow, injections in the box, and `ModelUntil` for each line | Every line's conductor temperature is at most its `T_max`. |
| `checkWith_iff`, `checkWith_overload`, `checkWith_sound` | [`NetworkCheck.lean`](NetworkCheck.lean) | A valid grid table | The check accepts exactly when the input is valid and every line is secure, an overload names the least insecure line, and an accepted box bounds every flow. |
| `network_safe` | [`NetworkTheorems.lean`](NetworkTheorems.lean) | The test grid, an accepted box, ratings that `rate` accepted for each line, and the premises of `secure_lines_safe` | Every line of the test grid stays at or below the test line's `T_max`. |
| `linerating_rate`, `linerating_short`, `linerating_check` | [`Module.lean`](Module.lean) | None | The module's bytes decode to the module, whose exports `rate`, `short`, and `check` are functions 21, 22, and 23, whose start store is ready, and whose functions return, without a trap and from every ready store, the programs' results, whose accepted results satisfy `rate_sound`, `short_sound`, and `check_sound`. |
| `linerating_file`, `linerating_file_decode` | [`File.lean`](File.lean) | The file `build/verified/linerating.wasm` as written | The file holds `encode compiled.module` and decodes to `compiled.module`. |
| `example_*` | [`Examples.lean`](Examples.lean), [`NetworkExamples.lean`](NetworkExamples.lean) | None | The decisions of the worked examples, by kernel evaluation. |

`steady_safe` would hold of a program that returned 0 A for every input, and `rateWith_rating` excludes that program by stating that the rating is the largest current that passes.  `shortWith_duration` does the same for the duration, and `checkWith_iff` states the network check's acceptance condition exactly.

## Worked examples

The test line, in [the line module](Line.lean), is a Drake 795 kcmil 26/7 ACSR conductor at sea level with `T_max` of 100 °C, `R_max` of 93,905 nΩ/m, `αD` of 22,512 μm, an ambient range from −40 °C to 50 °C, a window of 900 s, a heat capacity bound of 1,300 J/(m·K), and eight cooling entries from 0 to 5 m/s.  At low wind speeds parallel to the conductor, natural convection dominates the standard's convective terms, so the first three entries share the coefficient 1.3226 W/(m·K).  [The examples](Examples.lean) state each decision of the table below, and `tests/linerating/ieee738.py rate` and `short` compute the same values with exact integers.

| Conditions | Conductor bound | Result |
|---|---|---|
| Ambient 35 to 40 °C, wind ≥ 0.61 m/s, irradiance ≤ 1,000 W/m² | 60 °C | Rating 778 A |
| Ambient 0 to 5 °C, wind ≥ 3 m/s, irradiance ≤ 300 W/m² | 20 °C | Rating 1,307 A |
| Ambient 0 to 5 °C, no wind credit, no sun | 20 °C | Rating 1,156 A |
| Ambient 35 to 40 °C, wind ≥ 0.61 m/s | 101 °C | `hot` |
| Ambient 35 to 55 °C | 60 °C | `ambient` |
| First row, proposed 1,300 A | 60 °C | 286 s |
| First row, proposed 1,300 A | 90 °C | 71 s |
| First row, proposed 1,300 A | 100 °C | 0 s |
| Second row, no current, no sun | 20 °C | 900 s |

The first row's rating is below the standard example's 1,025 A because the table assumes parallel wind and the least cooling over its ambient range, while the example assumes perpendicular wind at exactly 40 °C.  The second row shows the gain that dynamic rating targets: the same conductor carries 68 % more current on a cold, windy day.

The test grid, in [the grid module](NetworkGrid.lean), has four buses, the slack bus 0, and five lines of equal reactance, 0–1, 1–2, 2–3, 3–0, and 0–2, whose PTDFs the script computes exactly.  The box injects 300 to 600 MW at bus 1 and withdraws 200 to 500 MW at bus 2 and up to 300 MW at bus 3, which gives worst flows of 325 MW on line 0–1, 387.5 MW on line 1–2, 137.5 MW on line 2–3, 275 MW on line 3–0, and 250 MW on line 0–2.  The limits 279,714 kW and 469,906 kW are the ratings 778 A and 1,307 A at 230 kV, converted at 0.95 per unit voltage and a power factor of 0.95 by `ieee738.py limit`.

| Limits | Result |
|---|---|
| Every line at 279,714 kW | `overload`, line 0–1 |
| Every line at 469,906 kW | Accepted |
| Lines 0–1 and 1–2 at 469,906 kW, the rest at 279,714 kW | Accepted |
| Line 0–1 at 469,906 kW, the rest at 279,714 kW | `overload`, line 1–2 |

## Limits of the theorems

The theorems concern the model.  The cooling table, the resistance bound, the solar heating bound, and the heat capacity bound are premises about the conductor and the standard's physics, and the sensors' intervals are premises about the weather over the window.  A wind sensor at one point of a span measures local wind, and the premise requires the bound to hold along the span that the rating covers.  The short-term rule gives no credit for cooling, and the steady-state rule credits only the table's cooling at `T_max`, so both understate what the standard's formulas allow.  The network check takes the PTDF table as the model of the network and the factor `κ` as the bound of a line's current by its DC flow, and states nothing about contingencies.

The module statements describe execution in Talos's semantics, and the agreement of Wasmtime with Talos, the decoder's reading of the bytes, Wasmtime's instantiation, and the host's placement of the input are assumptions of [the trusted base](../../docs/trusted-base.md).  The driver's comparison of the module with the Python mirror on every case is evidence for these assumptions without proving them.  The driver's conversion of sensor readings in degrees Celsius, m/s, and W/m² to words, and `limit_kw`'s conversion of ratings in amperes to limits in kW, lie outside the theorems.

## The module

[The compilation](Verified.lean) passes the programs and their callees to `verified_compile` with [the representations](Flat.lean), which represent a status by the index of its constructor and a result by the tuple of its fields.  The module holds the test line's table at address 4,096 and the test grid's table at 4,304, and the wrappers `rate`, `short`, and `check` pass them to `rateWith`, `shortWith`, and `checkWith`.  Each export returns a tuple of words and allocates nothing, so its call theorem has no premise on free memory.  [The module theorems](Module.lean) join the call theorems that `verified_compile` generates with the soundness theorems of the programs, and [the file theorems](File.lean) state that the file that `tools/Emit.lean` writes holds the module's encoding.

[The driver](../../tests/linerating/linerating.py) runs the exports in the Wasmtime host.  Its commands `rate` and `short` take sensor bounds in degrees Celsius, m/s, and W/m² and round each in the direction that keeps the bound, and `check` takes injection intervals in MW and either limits in MW or ratings in amperes with a voltage.  Its command `cases` runs the worked examples, inputs at each edge of each test, and random inputs through the module and compares every result with [the Python mirror](../../tests/linerating/ieee738.py) of the programs.

[The design of the line rating console](console.md) specifies a browser page that runs this module in a simulated WSCC 9-bus grid.  It describes the changes to the programs that the page needs, among them wind direction intervals and the 9-bus grid table, and the page's simulation, interface, and experiments, which break the theorems' premises one at a time.  The page has not been built.

## Building and testing

```sh
tools/leanrun --timeout 3h --threads 2 lake build Demos.LineRating.Theorems \
  Demos.LineRating.Examples Demos.LineRating.NetworkTheorems Demos.LineRating.NetworkExamples \
  Demos.LineRating.Module
tools/download-wasmtime.sh && tools/build-wasmtime-host.sh
tests/verified/run.sh --cases linerating
uv run tests/linerating/linerating.py rate --conductor 60 --ambient 35 40 --wind 0.61 \
  --irradiance 1000
uv run tests/linerating/linerating.py short --conductor 60 --ambient 35 40 --wind 0.61 \
  --irradiance 1000 --current 1300
uv run tests/linerating/linerating.py check --bus 300 600 --bus -500 -200 --bus -300 0 \
  --rating 1307 --rating 1307 --rating 778 --rating 778 --rating 778 --kv 230
uv run tests/linerating/linerating.py cases --random 500
uv run tests/linerating/ieee738.py example
uv run tests/linerating/ieee738.py table
uv run tests/linerating/ieee738.py network
uv run tests/linerating/ieee738.py rate 1 0 33315 30815 31315 61 1000
uv run tests/linerating/ieee738.py short 1 0 33315 30815 31315 61 1000 1300
uv run tests/linerating/ieee738.py check 1 300000 600000 -500000 -200000 -300000 0 \
  279714 279714 279714 279714 279714
uv run tests/linerating/figure.py Demos/LineRating/rating.svg
```

The build checks every theorem and example with the kernel and builds the verified compiler and the compilation.  `tests/verified/run.sh --cases linerating` writes `build/verified/linerating.wasm`, validates it with `wasm-tools`, runs the axiom audit of `tests/linerating/Axioms.lean`, and checks the file theorems, and the full `tests/verified/run.sh` runs the audit and the file check with those of the other modules.  The driver's `rate` prints the rating 778 A until t = 900 s, `short` allows 1,300 A for 286 s, and `check` accepts the third row of the network table.  `cases` compared 1,565 cases with the mirror, 546 for `rate`, 508 for `short`, and 511 for `check`, with no difference.  The mirror's `example` prints the standard's rating of 1,025 A, `table` and `network` print the tables of the line and grid modules, and `rate`, `short`, and `check` print the result words of the worked example's first row, its short-term row at 60 °C, and the network table's first row.  `figure.py` draws [the figure](#for-the-website) from the module's results.  The example modules import the body of `Nat.fold`, through which `LeanExe.loop` runs, with `import all Init.Data.Nat.Fold`, because core does not expose it to other modules and the kernel cannot otherwise evaluate a loop.  [The journal](journal.md) records the decisions and failures of the runs.

## For the website

![Left: the steady-state rating of a Drake conductor against the lower bound of the wind speed for a summer afternoon, a winter day, and a winter night, with the worked examples' ratings marked; right: the range of each line's DC flow over the test grid's box of injections against the limits of two ratings](rating.svg)

Grid operators can raise the capacity of a transmission line by rating it from measured weather, since wind and cold air cool the conductor.  This program rates one overhead conductor from bounds on its temperature, the air temperature, the wind speed, and the sunlight.  It returns the largest current at which the conductor stays at or below its maximum temperature and the time for which a larger current keeps it there, and it checks that every power injection in a range keeps each line of a network within its limit.  Proofs checked by the Lean proof assistant show that at the rating the conductor stays at or below its maximum temperature under the heat balance of IEEE Std 738, for all weather within the bounds, and that the rating is the largest current that the program's test admits.  The standard's formulas for the cooling enter the proofs as a premise.  The proofs cover the WebAssembly code that leanexe's verified compiler produces.

Caption: Left, the module's steady-state rating of a Drake conductor against the lower bound of the wind speed for three snapshots, with the worked examples' ratings marked; right, the range of each line's DC flow over the test grid's box of injections, colored by the limit that the accepted check assigns it, against the limits of the ratings 778 A and 1,307 A at 230 kV.

`uv run tests/linerating/figure.py Demos/LineRating/rating.svg`, after `tests/verified/run.sh --cases linerating`, draws the figure.  The left panel's ratings are the results of the module's `rate` at every 1 cm/s of the wind bound, each equal to the mirror's, and the right panel's flows come from the mirror's PTDFs, with the module's acceptance of the assignment drawn and its rejection, for line 0–1, of the summer limit on every line.  The script uses the colors, fonts, and light and dark styles of the site's figures, and the full check's item `linerating/figure` draws the figure again and requires it to equal this file.

## References

- IEEE Std 738-2012, IEEE Standard for Calculating the Current-Temperature Relationship of Bare Overhead Conductors
- [Mathlib: Mathlib.Analysis.Calculus.MeanValue](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Calculus/MeanValue.html)
- [Energy: authorization of battery power limits](../Energy/README.md)
- [Verified Compiler Manual](../../docs/verified-manual.md)
