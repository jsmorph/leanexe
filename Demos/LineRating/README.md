# Line rating: dynamic ratings of overhead conductors and a network flow check

Grid operators raise the capacity of installed transmission lines by rating each conductor from measured weather instead of fixed seasonal assumptions, a practice called dynamic line rating.  The rating is the largest current at which the conductor stays at or below its maximum temperature, which the line's clearances to the ground and its annealing set.  A rating that overstates the cooling lets the conductor sag below its clearance, so the gain in capacity rests on the correctness of the computation and on the bounds that the sensors supply.  This demo contains three programs in the verified compiler's dialect and the theorems that connect each to a physical model.  [The rating program](Program.lean) computes a steady-state rating and a short-term duration for one conductor from sensor intervals, and [the network program](NetworkProgram.lean) checks that every injection in a box keeps every line's DC power flow within its limit, which can be a dynamic rating.

## The thermal model

[The specification](Spec.lean) states the transient heat balance of IEEE Std 738-2012 per unit length of conductor, `C · dT/dt = I² R(T) + q_s − q_cool(T)`, in the program's units: temperatures in centikelvin (cK), resistance in nΩ/m, heat in nW/m, heat capacity in nJ/(m·cK), wind speed in cm/s, irradiance in W/m², wind directions, azimuths, and attack angles in tenths of a degree, and currents in A.  A trajectory gives the conductor temperature and its right derivative, the current, the ambient temperature, the wind speed, the wind direction, the bearing from which the wind blows, the irradiance, the solar heating, the resistance as a function of conductor temperature, the cooling as a function of time and conductor temperature, and the heat capacity.  The cooling is a function of conductor temperature so that a premise can state what the cooling would be at `T_max` at a time when the conductor is cooler.  The model takes no position on the form of the convective and radiative terms: the premises bound them, and the standard's formulas enter only through the profile's cooling table.

`ModelUntil` states the premises from the snapshot's time `t_m` to a time `t`.  The snapshot holds an upper bound of the conductor temperature at `t_m`, an ambient interval, a lower bound of the wind speed, an upper bound of the irradiance, and a wind direction interval, and the premises state that the trajectory stays within them.  The profile holds `T_max`, a bound `R_max` of the resistance from the cooling table's least ambient temperature to `T_max`, the product `αD` of absorptivity and diameter, the ambient range of the cooling table, the window, a heat capacity bound `C_min`, the azimuth of the line's critical span, and up to 256 entries of the cooling table, each a wind speed, a least attack angle, and a coefficient.  A profile table describes up to 16 lines that share the conductor and the cooling table and differ in the azimuths of their critical spans, and `profileOf tab k` is the profile of line `k`.

| Premise | Statement |
|---|---|
| Start | The conductor temperature at `t_m` is at most the snapshot's bound. |
| Heat balance | The temperature is continuous, `rate` is its right derivative, and `C · rate = I² R(T) + q_s − q_cool(t, T)`, with `C > 0`. |
| Resistance | `0 ≤ R(T) ≤ R_max` for `T` from the table's least ambient temperature to `T_max`. |
| Weather | Ambient temperature lies in the snapshot's interval, wind speed is at least its bound, wind direction lies in its direction interval, and irradiance is at most its bound. |
| Solar heating | `q_s ≤ 1000 · αD · irradiance`, which converts μm times W/m² to nW/m. |
| Cooling table | For each entry `(v_j, φ_j, h_j)`, at a wind speed of at least `v_j`, an attack angle of at least `φ_j`, and an ambient temperature in the table's range, `q_cool(t, T_max) ≥ h_j · (T_max − T_a)`. |
| Short-term rule only | `q_cool(t, T) ≥ 0` at every `T` at or above ambient, and `C ≥ C_min`. |

The cooling table is the premise that carries the standard's physics.  [The table script](../../tests/linerating/ieee738.py) computes each entry from the convective and radiative terms of IEEE 738-2012 at a conductor temperature of `T_max`, at the entry's wind speed and with the standard's angle factor `K = 1.194 − cos φ + 0.194 cos 2φ + 0.368 sin 2φ` at the entry's attack angle, as the least ratio of cooling to temperature difference over the ambient range in steps of 0.01 K, scaled by 0.98 and rounded down.  The forced-convection terms increase with wind speed, and `K` increases from 0.388 at 0° to 1 at 90°, so an entry bounds the cooling at every speed and every attack angle at least its own.  At low wind speeds a measured direction says little, and the table gives no credit for the attack angle below 0.5 m/s: its entries at lower speeds have the angle 0 alone.  No theorem states that the table bounds the standard's cooling, because the grid over ambient temperatures and the margin make the minimum a computed one.  The script reproduces the rating of 1,025 A of the standard's worked example for a Drake conductor at 100 °C in 40 °C air with a perpendicular wind of 0.61 m/s.

## Wind directions and the attack angle

The attack angle of a wind direction is its angle to the conductor's axis, folded into 0° to 90°, and the axis has the two directions `a` and `a + 180°` for the azimuth `a` of the critical span.  `AttackAtLeast a φ θ` states that the direction `θ` lies at least `φ` from every direction `a + 180° k` with `k` an integer, so the least such distance is the attack angle.  A direction interval runs clockwise from its start `s` over its width `w`, and `InArc s w θ` states that `θ + 360° k` lies in `[s, s + w]` for some integer `k`, so that an interval from 350° of width 40° holds the directions from 350° to 30° without a special case.

`leastAttack a s w` computes the least attack angle over the interval.  With `d` the clockwise offset, modulo 180°, from `s` to the next direction of the axis, the interval contains a direction of the axis when `d ≤ w`, which every interval of width at least 180° does, and the least angle is then 0.  Otherwise the interval lies between two consecutive directions of the axis, and the least angle is the smaller of the distance `180° − d` from its start back to the previous one and the distance `d − w` from its end to the next.  `leastAttack_le` states that every direction of the interval has an attack angle at least `leastAttack a s w`, and `leastAttack_attained` that some direction of the interval has that attack angle exactly, so the value is the least attack angle over the interval.

## The steady-state rating

`rateWith line xs` reads ten input words: the layout version, 3, `t_m`, the conductor bound, the ambient interval, the wind bound, the irradiance bound, the start and width of the wind direction interval, in tenths of a degree, the start below 3,600 and the width at most 3,600, and the index of the line.  It rejects, in this order, an input of another length or version, a word out of range, a line index at or above the table's number of lines, with the status `line`, an unordered ambient interval, an ambient interval outside the table's range, and a conductor bound above `T_max`.  `line` is the last status, 8, so that the others keep the indices of layout version 2.  The program's `attack` computes `leastAttack` against the azimuth of the named line, and the cooling coefficient `h` is the largest coefficient of the entries whose speed is at most the wind bound and whose angle is at most that attack angle, or 0 when none qualifies.  `coolCoeff_mono` states that the coefficient does not decrease when either bound increases.  A current `I` passes the steady-state test when `I² R_max + 1000 αD G⁺ < h (T_max − T_a⁺)`, and the program returns the largest current below `2^14` A that passes, by a bisection of 14 steps, or the status `noRating` when 0 A fails.  The rating expires at `t_m + W`.

At a time when the conductor is at `T_max`, the heat balance and the premises bound the heating of a current at most the rating below the cooling, so the temperature's right derivative is negative there.  `steady_safe` concludes with Mathlib's `image_le_of_deriv_right_lt_deriv_boundary` that the temperature never exceeds `T_max` on `[t_m, t]`.  The strict inequality of the test makes the derivative strictly negative at the boundary, which the barrier theorem requires.

## The short-term duration

`shortWith line xs` reads an eleventh word, word 10, a proposed current `I_e` below `2^14` A, typically above the steady-state rating, and returns the time for which the conductor stays at or below `T_max` with that current.  The rule starts a ramp at `T₀`, the larger of the conductor bound and the ambient bound, and allows the largest duration `d` up to the window with `(I_e² R_max + 1000 αD G⁺) d < C_min (T_max − T₀)`, the whole window when the heating is 0, and 0 when `T₀ = T_max`.  The rule gives no credit for cooling, so it is the adiabatic bound of the standard's transient calculation, made conservative by the larger start and the least heat capacity.  It reads the direction interval only in its range check and the line index only in its check of the index, and its premises include the direction and cooling premises of `ModelUntil` under the named line's profile, which it does not use.

`short_safe` applies the same barrier theorem to the ramp from `T₀` at `t_m` to `T_max` at `t_m + d`.  On the ramp the conductor is at or above ambient, so its cooling is at least 0, and its resistance is at most `R_max`, so the heating raises the temperature more slowly than the ramp rises.  The temperature therefore stays at or below the ramp, and the ramp ends at `T_max`.

## The network flow check

`checkWith grid xs` reads a grid table of power transfer distribution factors (PTDFs) in ppm for up to 16 lines and 16 buses besides the slack bus, and an input of injection intervals in kW for the buses and limits in kW for the lines, with signed values as `Int64` words.  Under the DC power flow model, the flow of line `l` is `Σ_k PTDF[l][k] p_k / 10⁶` kW.  Over a box of injections, the flow of a line is largest when each term takes the larger of its values at the ends of its bus's interval, and least when each takes the smaller, so the sums of these values are the exact extremes over the box.  The check accepts when both extremes of every line lie within its limit, and otherwise names the least line that fails.

[The network specification](NetworkSpec.lean) states the DC flow over the reals.  `flow_within` proves that a secure line carries at most its limit for every injection in the box, and `secure_lines_safe` joins the check with the steady-state rule: when each line's limit, times a factor `κ` that bounds the line's current by its flow, is at most a rating that passes that line's test, every conductor stays at or below its `T_max` for every injection in the box.  The factor is a premise because the DC model has no currents: for a three-phase line at a voltage of at least `V` volts and a power factor of at least `pf`, `κ = 1000 / (√3 V pf)` A/kW bounds the current of a flow in kW, and the DC model's error in the flow enters the same premise.

The table's PTDFs are a premise of these theorems.  [The DC model](NetworkDC.lean) states the network's equations from its branches: a model has a slack bus, other buses, and branches with rational reactances, and angles `θ` solve it for injections `p` when the slack bus's angle is 0 and the net flow out of each other bus is its injection, a branch's flow being its angle difference over its reactance.  `Approximates m g` states that the table `g` gives each line's flow in the model `m` within half a ppm of the sum of the injections' magnitudes, and over a box this error is at most `margin g b`, the sum over the buses of the larger magnitude of each interval's ends divided by `2 · 10⁶`.  `flow_within_dc` and `secure_lines_safe_dc` restate `flow_within` and `secure_lines_safe` with flows in the model and the limit increased by the margin.  [The WSCC module](NetworkWscc.lean) proves `Approximates` for the WSCC grid's reactances and table: a rational matrix, which `ieee738.py network` computes, is the inverse of the reduced susceptance matrix, which the kernel checks by multiplying the two in both orders, and every table entry is the PTDF that this inverse gives rounded to the nearest ppm, which the kernel checks for each entry.  `angles_eq` and `flow_eq` derive from the inverse that every solution's angles and flows are those of the PTDFs, so `wscc_ptdf` states each entry's origin without the inverse, and `wscc_solvable` and `wscc_flow_unique` state that every injection vector has a solution and that all its solutions give the same flows.

## Theorems

`tests/linerating/Axioms.lean` prints the axioms of every theorem below and of every example, and each names only `propext`, `Classical.choice`, and `Quot.sound`, or `propext` alone for `line_valid`, `grid_valid`, and `wscc_valid`.

| Theorem | File | Hypotheses | Conclusion |
|---|---|---|---|
| `steady_safe` | [`Window.lean`](Window.lean) | A current `i` that passes the steady-state test, a conductor bound at most `T_max`, an ambient interval in the table's range, `ModelUntil` until `t`, and current at most `i` | The conductor temperature is at most `T_max` on `[t_m, t]`. |
| `short_safe` | [`Window.lean`](Window.lean) | A current and duration `d` that pass the short-term test, the same bounds, `t ≤ t_m + d`, the short-term premises until `t`, and current at most `i` | The conductor temperature is at most `T_max` on `[t_m, t]`. |
| `leastAttack_le`, `leastAttack_attained` | [`Window.lean`](Window.lean) | A direction in the interval; for the second, a start at most the azimuth plus 3,600 | Every direction of the interval has an attack angle at least `leastAttack`, and some direction has that angle. |
| `coolCoeff_mono` | [`Window.lean`](Window.lean) | Larger or equal wind speed and attack angle bounds | The cooling coefficient is at least as large. |
| `admitted_exists` | [`Window.lean`](Window.lean) | An ordered ambient interval below `T_max` and coefficients at most `2^30` | Some trajectory meets both rules' premises until every `t` and carries no current, so the safety theorems are not vacuous. |
| `rateWith_iff`, `shortWith_iff` | [`Rate.lean`](Rate.lean) | A valid profile table | Each program accepts exactly when the input is valid, the conductor bound is at most `T_max`, and, for the rating, 0 A passes. |
| `rateWith_rating` | [`Rate.lean`](Rate.lean) | A valid table and an accepted rating | The rating passes the steady-state test, lies below `2^14` A, is at least every current below `2^14` A that passes, and expires at `t_m + W`. |
| `shortWith_duration` | [`Rate.lean`](Rate.lean) | A valid table and an accepted duration | The duration passes the short-term test, lies within the window, and is at least every duration within the window that passes. |
| `line_count`, `line_azimuths`, `lineProfile_eq` | [`Theorems.lean`](Theorems.lean) | The test lines' table | The table holds six lines, whose critical spans lie at 117°, 67°, 164°, 13°, 77°, and 105°, and whose profiles differ in the azimuth alone. |
| `line_low_wind` | [`Theorems.lean`](Theorems.lean) | A test line and a wind bound below 0.5 m/s | The cooling coefficient at every attack angle bound is the coefficient at 0°. |
| `rate_sound`, `short_sound` | [`Theorems.lean`](Theorems.lean) | The test lines, an accepted result, and the premises under the profile `lineProfile k` of the line `k` that the input names | The conductor temperature is at most `T_max` on `[t_m, t]`. |
| `rate_admits`, `short_admits` | [`Theorems.lean`](Theorems.lean) | The test lines and an accepted result | Some trajectory meets the premises. |
| `flow_within`, `secure_flows` | [`NetworkSpec.lean`](NetworkSpec.lean) | A secure line or grid and injections in the box | Each line's DC flow is at most its limit in magnitude. |
| `secure_lines_safe` | [`NetworkSpec.lean`](NetworkSpec.lean) | A secure grid, ratings that pass each line's test, `κ` times each limit at most the rating, current at most `κ` times the flow, injections in the box, and `ModelUntil` for each line | Every line's conductor temperature is at most its `T_max`. |
| `checkWith_iff`, `checkWith_overload`, `checkWith_sound` | [`NetworkCheck.lean`](NetworkCheck.lean) | A valid grid table | The check accepts exactly when the input is valid and every line is secure, an overload names the least insecure line, and an accepted box bounds every flow. |
| `checkWscc_iff`, `checkWscc_overload`, `checkWscc_sound` | [`NetworkWscc.lean`](NetworkWscc.lean) | The WSCC grid | The theorems of `checkWith` for the WSCC grid's table, whose input has 26 words. |
| `approx_within`, `flow_within_dc` | [`NetworkDC.lean`](NetworkDC.lean) | A table that approximates a DC model, a line, injections in a box, and angles that solve the model | The line's flow in the model differs from its flow in the table's model by at most the margin, and a secure line carries in the model at most its limit plus the margin. |
| `secure_lines_safe_dc` | [`NetworkDC.lean`](NetworkDC.lean) | The premises of `secure_lines_safe` for the first `n` lines, with the limit plus the margin, times `κ`, at most the rating, and the current at most `κ` times the flow in the DC model | Each of the first `n` lines stays at or below its `T_max`. |
| `wscc_ptdf` | [`NetworkWscc.lean`](NetworkWscc.lean) | Angles that solve the WSCC grid's DC model for a unit injection at a bus | The flow of each line, in ppm and rounded to the nearest integer, is the table's PTDF. |
| `wscc_solvable`, `wscc_flow_unique`, `wscc_approximates` | [`NetworkWscc.lean`](NetworkWscc.lean) | None | Every injection vector has angles that solve the model, all of them give the same flows, and the table approximates the model. |
| `wscc_margin_le` | [`NetworkWscc.lean`](NetworkWscc.lean) | A box that the check's tests before the flows accept | The margin is at most `8 · 2^24 / (2 · 10⁶)` kW, about 67.11 kW. |
| `checkWscc_sound_dc` | [`NetworkWscc.lean`](NetworkWscc.lean) | An accepted box, injections in it, and angles that solve the model | Every line's flow in the model is at most its limit plus the margin. |
| `network_wscc_safe` | [`NetworkWscc.lean`](NetworkWscc.lean) | An accepted box, ratings that `rate` accepted for lines 0 to 5, each from a snapshot that names its line, the limit plus the margin, times `κ`, at most each rating, at each time injections in the box with angles that solve the model under which each line's current is at most `κ` times its flow, and each line's premises under its own profile `lineProfile l` | Lines 4–5, 4–6, 5–7, 6–9, 7–8, and 8–9 stay at or below `T_max`. |
| `network_safe` | [`NetworkTheorems.lean`](NetworkTheorems.lean) | The test grid, an accepted box, ratings that `rate` accepted for each line, and the premises of `secure_lines_safe` under the profile that each line's snapshot names | Every line of the test grid stays at or below `T_max`. |
| `linerating_rate`, `linerating_short`, `linerating_check`, `linerating_checkWscc` | [`Module.lean`](Module.lean) | None | The module's bytes decode to the module, whose exports `rate`, `short`, `check`, and `checkWscc` are functions 22, 23, 24, and 25, whose start store is ready, and whose functions return, without a trap and from every ready store, the programs' results, whose accepted results satisfy `rate_sound`, `short_sound`, `check_sound`, and `checkWscc_sound_dc`. |
| `linerating_file`, `linerating_file_decode` | [`File.lean`](File.lean) | The file `build/verified/linerating.wasm` as written | The file holds `encode compiled.module` and decodes to `compiled.module`. |
| `example_*` | [`Examples.lean`](Examples.lean), [`NetworkExamples.lean`](NetworkExamples.lean) | None | The decisions of the worked examples, by kernel evaluation. |

`steady_safe` would hold of a program that returned 0 A for every input, and `rateWith_rating` excludes that program by stating that the rating is the largest current that passes.  `shortWith_duration` does the same for the duration, and `checkWith_iff` states the network check's acceptance condition exactly.

## Worked examples

The test lines, in [the line module](Line.lean), share a Drake 795 kcmil 26/7 ACSR conductor at sea level with `T_max` of 100 °C, `R_max` of 93,905 nΩ/m, `αD` of 22,512 μm, an ambient range from −40 °C to 50 °C, a window of 900 s, a heat capacity bound of 1,300 J/(m·K), and 182 cooling entries.  They are the six lines of [the console's](console.md) WSCC grid that the console rates, lines 0 to 5 of the grid table, 4–5, 4–6, 5–7, 6–9, 7–8, and 8–9, whose critical spans lie at 117°, 67°, 164°, 13°, 77°, and 105°, the bearings of their chords on the console's map.  Line 4, 7–8, is the test line of layout version 2, and the examples name it unless they state another.  The entries hold attack angles from 0° to 90° in steps of 10° at each wind speed from 0.5 to 2 m/s in steps of 0.1 m/s and at 3 and 5 m/s, and the angle 0° alone at 0 and 0.3 m/s.  At low wind speeds parallel to the conductor, natural convection dominates the standard's convective terms, so the entries at 0° up to 0.9 m/s share the coefficient 1.3226 W/(m·K).  [The examples](Examples.lean) state each decision of the table below, and `tests/linerating/ieee738.py rate` and `short` compute the same values with exact integers.  The rows before the console scenario give the interval of every direction, from 0° over 360°, so that the attack angle is 0 on every line.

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
| Console scenario at 16:45: ambient 35.6 to 37.4 °C, wind ≥ 0.6 m/s, irradiance ≤ 709 W/m², directions 311° to 1°, at least 54° from the axis | 70 °C | Rating 959 A |
| The same with directions 221° to 271°, which contain 257°, the reverse of the azimuth | 70 °C | Rating 843 A |
| The first of the two at a wind bound of 0.49 m/s | 70 °C | Rating 843 A |
| The scenario's interval from 311° to 1° on line 4–6, at 67°, at least 64° from its axis | 70 °C | Rating 975 A |
| The same on line 5–7, at 164°, whose reverse, 344°, the interval contains | 70 °C | Rating 843 A |
| Directions 221° to 271° on line 5–7, at least 57° from its axis | 70 °C | Rating 959 A |
| The same on lines 4–5, 6–9, and 8–9, at least 14°, 12°, and 26° from their axes | 70 °C | Ratings 846 A, 846 A, and 858 A |
| A line index of 6, also with an ambient bound of 55 °C | 70 °C | `line` |

The first row's rating is below the standard example's 1,025 A because the row admits every direction, so the table credits parallel wind, and the table takes the least cooling over its ambient range, while the example assumes perpendicular wind at exactly 40 °C.  The scenario rows take the weather of the console's default scenario from 16:45 to 17:00 with its sensor margins and no noise, and the first takes the direction interval of the faulty vane reading of 336° widened by 25° on each side, without the forecast's range that the console's rule adds.  The standard's formulas with the true weather at 16:45, 36.6 °C, 1.0 m/s from 246°, 11° from the axis, and 655 W/m², give a steady rating of 952 A, so the table's 959 A for the faulty interval exceeds it.  The second row shows the gain that dynamic rating targets: the same conductor carries 68 % more current on a cold, windy day.

The test grid, in [the grid module](NetworkGrid.lean), has four buses, the slack bus 0, and five lines of equal reactance, 0–1, 1–2, 2–3, 3–0, and 0–2, whose PTDFs the script computes exactly.  The box injects 300 to 600 MW at bus 1 and withdraws 200 to 500 MW at bus 2 and up to 300 MW at bus 3, which gives worst flows of 325 MW on line 0–1, 387.5 MW on line 1–2, 137.5 MW on line 2–3, 275 MW on line 3–0, and 250 MW on line 0–2.  The limits 279,714 kW and 469,906 kW are the ratings 778 A and 1,307 A at 230 kV, converted at 0.95 per unit voltage and a power factor of 0.95 by `ieee738.py limit`.

| Limits | Result |
|---|---|
| Every line at 279,714 kW | `overload`, line 0–1 |
| Every line at 469,906 kW | Accepted |
| Lines 0–1 and 1–2 at 469,906 kW, the rest at 279,714 kW | Accepted |
| Line 0–1 at 469,906 kW, the rest at 279,714 kW | `overload`, line 1–2 |

The WSCC 9-bus grid, in the same module, is the network of Anderson and Fouad with their bus numbers, which MATPOWER's `case9` holds with buses 5 to 9 numbered 9, 5, 8, 7, and 6.  Its table takes bus 1 as the slack and lists the lines 4–5, 4–6, 5–7, 6–9, 7–8, and 8–9 as lines 0 to 5 and the transformers 1–4, 2–7, and 3–9 as lines 6 to 8, with PTDFs that `ieee738.py network` computes from the branch reactances in exact rationals and rounds to the nearest ppm.  The examples take the box of the console's dispatch: Birch at bus 2 injects 360 to 380 MW and Cedar at bus 3 265 to 285 MW, and the loads at buses 5, 6, and 8 withdraw 330 MW, 240 MW, and 275 MW within 2 %.  The worst flows over the box are 145.2 MW on 4–5, 91.7 MW on 4–6, 219.0 MW on 5–7, 179.5 MW on 6–9, 177.5 MW on 7–8, 120.9 MW on 8–9, and 236.9 MW, 380 MW, and 285 MW on the transformers.  The line limits are ratings at 138 kV converted by `ieee738.py limit` and reduced by 68 kW, and the transformer limits are 237,500 kW, 427,500 kW, and 308,750 kW, their ratings in MVA times 0.95.

| Line limits | Result |
|---|---|
| Every line at 281,875 kW, from 1,307 A | Accepted |
| Every line at 179,625 kW, from 833 A | `overload`, line 5–7 |
| Line 5–7 at 281,875 kW, the rest at 179,625 kW | Accepted |
| Line 5–7 at 281,875 kW, the rest at 167,760 kW, from 778 A | `overload`, line 6–9 |
| Every line at 281,875 kW, transformer 1–4 at 236,899 kW | `overload`, transformer 1–4 |

At the console's point dispatch, Birch 370 MW, Cedar 275 MW, and the peak loads, the flows are 125.6 MW on 4–5, 74.4 MW on 4–6, −204.4 MW on 5–7, −165.6 MW on 6–9, 165.6 MW on 7–8, and −109.4 MW on 8–9, with 200 MW from the slack bus, and `ieee738.py test` checks these flows and the table against [the console's design](console.md).

## Limits of the theorems

The theorems concern the model.  The cooling table, the resistance bound, the solar heating bound, and the heat capacity bound are premises about the conductor and the standard's physics, and the sensors' intervals are premises about the weather over the window.  A wind sensor at one point of a span measures local wind, and the premise requires the bound to hold along the span that the rating covers.  The direction premise holds at every time of the window, including calms, in which a vane's direction means little, and a caller that has no direction to rely on sends the interval of every direction, which costs no rating below 0.5 m/s.  The azimuth of each line is that of its critical span, the bearing of the line's chord on the console's map, and the premises require the cooling bound along that span.  `network_wscc_safe` ties the snapshot of each WSCC line to its own profile by the premise that the snapshot names the line, and the console must send each line's index with its words.  The rule of no angle credit below 0.5 m/s is a property of the test lines' table, which `line_low_wind` states, and the program gives the credit that any other valid table holds.  The short-term rule gives no credit for cooling, and the steady-state rule credits only the table's cooling at `T_max`, so both understate what the standard's formulas allow.  The network check takes the PTDF table as the model of the test grid and the DC model of the reactances as the model of the WSCC grid, and the factor `κ` as the bound of a line's current by its DC flow, which must also absorb the DC model's error against the network's AC flows.  It states nothing about contingencies: the WSCC grid's theorems cover the intact network, and an outage changes the model.

The module statements describe execution in Talos's semantics, and the agreement of Wasmtime with Talos, the decoder's reading of the bytes, Wasmtime's instantiation, and the host's placement of the input are assumptions of [the trusted base](../../docs/trusted-base.md).  The driver's comparison of the module with the Python mirror on every case is evidence for these assumptions without proving them.  The driver's conversion of sensor readings in degrees Celsius, m/s, and W/m² to words, and `limit_kw`'s conversion of ratings in amperes to limits in kW, lie outside the theorems.

## The module

[The compilation](Verified.lean) passes the programs and their callees to `verified_compile` with [the representations](Flat.lean), which represent a status by the index of its constructor and a result by the tuple of its fields.  The module holds the test lines' table at address 4,096, the test grid's table at 8,600, and the WSCC grid's table at 8,752, and the wrappers `rate`, `short`, `check`, and `checkWscc` pass them to `rateWith`, `shortWith`, and `checkWith`.  Each export returns a tuple of words and allocates nothing, so its call theorem has no premise on free memory.  The compilation, `check_call`, and `checkWscc_call` raise `maxRecDepth` to 100,000: at the default limit each stopped with "maximum recursion depth has been reached" once the test lines' table grew to hundreds of words, as [the VKB entry on explicit arguments before dependent proofs](../../VKB/entries/explicit-before-dependent-proof/README.md) describes for the proof that a later table lies at its address.  [The module theorems](Module.lean) join the call theorems that `verified_compile` generates with the soundness theorems of the programs, and [the file theorems](File.lean) state that the file that `tools/Emit.lean` writes holds the module's encoding.

[The driver](../../tests/linerating/linerating.py) runs the exports in the Wasmtime host.  Its commands `rate` and `short` take sensor bounds in degrees Celsius, m/s, W/m², and degrees and round each in the direction that keeps the bound, the direction interval outward, with `--line` for the line index, 4 unless given, and `check` takes injection intervals in MW and either limits in MW or ratings in amperes with a voltage.  Its command `cases` runs the worked examples, inputs at each edge of each test, and random inputs through the module and compares every result with [the Python mirror](../../tests/linerating/ieee738.py) of the programs.  The edges include each of the six lines, line indices from 6 to `2^64 − 1`, and, for each line, direction intervals that wrap through 0°, of widths 0, near 180°, and 360°, and with ends on its axis or 0.1° from it.  Since the module holds six azimuths, `cases` also compares the mirror's least attack angle with the least attack angle over every tenth of a degree of the interval, for azimuths at 0°, 0.1°, 77°, 89.9°, 90°, 179.8°, and 179.9° and for random ones.  For the WSCC grid, `check --grid wscc` reduces each limit that it converts from a rating by 68 kW, which exceeds the margin of every valid box by `wscc_margin_le`, so that the premise of `network_wscc_safe` on the limits follows from `limit_kw`'s conversion.  The reduction leaves a limit of 0 for a rating whose limit is below 68 kW, which at 138 kV is only a rating of 0 A, and for such a line the premise fails and the theorem gives no bound.

[The design of the line rating console](console.md) specifies a browser page that runs this module in a simulated WSCC 9-bus grid.  It describes the changes to the programs that the page needs, among them the wind direction intervals and the 9-bus grid table of this version, which `rate` and `checkWscc` now hold, and the page's simulation, interface, and experiments, which break the theorems' premises one at a time.  The page is in `console/`, with plain ES modules and no build step: `uv run Demos/LineRating/console/serve.py` serves the repository's root on port 8999, and the page at `/Demos/LineRating/console/` loads `build/verified/linerating.wasm`, or the module that its query parameter `module` names.  `node --test 'tests/linerating/console/*.test.mjs'` compares the page's JavaScript reference model with the Python mirror and with the module, and tests the simulation.

## Building and testing

```sh
tools/leanrun --timeout 3h --threads 2 lake build Demos.LineRating.Theorems \
  Demos.LineRating.Examples Demos.LineRating.NetworkTheorems Demos.LineRating.NetworkExamples \
  Demos.LineRating.NetworkWscc Demos.LineRating.Module
tools/download-wasmtime.sh && tools/build-wasmtime-host.sh
tests/verified/run.sh --cases linerating
uv run tests/linerating/linerating.py rate --conductor 60 --ambient 35 40 --wind 0.61 \
  --irradiance 1000
uv run tests/linerating/linerating.py short --conductor 60 --ambient 35 40 --wind 0.61 \
  --irradiance 1000 --current 1300
uv run tests/linerating/linerating.py check --bus 300 600 --bus -500 -200 --bus -300 0 \
  --rating 1307 --rating 1307 --rating 778 --rating 778 --rating 778 --kv 230
uv run tests/linerating/linerating.py check --grid wscc --bus 360 380 --bus 265 285 --bus 0 0 \
  --bus -336.6 -323.4 --bus -244.8 -235.2 --bus 0 0 --bus -280.5 -269.5 --bus 0 0 \
  --rating 833 --rating 833 --rating 833 --rating 833 --rating 833 --rating 833 --kv 138 \
  --limit 237.5 --limit 427.5 --limit 308.75
uv run tests/linerating/linerating.py cases --random 500
uv run tests/linerating/ieee738.py example
uv run tests/linerating/ieee738.py table
uv run tests/linerating/ieee738.py network
uv run tests/linerating/linerating.py rate --conductor 70 --ambient 35.6 37.4 --wind 0.6 \
  --irradiance 709 --direction 311 50 --time 60300
uv run tests/linerating/linerating.py rate --conductor 70 --ambient 35.6 37.4 --wind 0.6 \
  --irradiance 709 --direction 311 50 --line 1 --time 60300
uv run tests/linerating/ieee738.py test
uv run tests/linerating/ieee738.py rate 3 0 33315 30815 31315 61 1000 0 3600 4
uv run tests/linerating/ieee738.py short 3 0 33315 30815 31315 61 1000 0 3600 4 1300
uv run tests/linerating/ieee738.py check 1 300000 600000 -500000 -200000 -300000 0 \
  279714 279714 279714 279714 279714
uv run tests/linerating/figure.py Demos/LineRating/rating.svg
```

The build checks every theorem and example with the kernel and builds the verified compiler and the compilation.  `tests/verified/run.sh --cases linerating` writes `build/verified/linerating.wasm`, validates it with `wasm-tools`, runs the axiom audit of `tests/linerating/Axioms.lean`, and checks the file theorems, and the full `tests/verified/run.sh` runs the audit and the file check with those of the other modules.  The driver's `rate` prints the rating 778 A until t = 900 s, `short` allows 1,300 A for 286 s, `check` accepts the third row of the network table, `check --grid wscc` reports the overload of line 5–7 of the second row of the WSCC table, the second `rate` prints the console scenario's 959 A until t = 61,200 s on line 7–8, and the third 975 A on line 4–6.  `cases` compared 2,936 cases with the mirror, 1,392 for `rate`, 521 for `short`, 511 for `check`, and 512 for `checkWscc`, and 1,039 least attack angles with the scan, with no difference.  The mirror's `example` prints the standard's rating of 1,025 A, `table` and `network` print the tables of the line and grid modules, `test` compares the WSCC table and the flows of the console's dispatch with the console's design, and `rate`, `short`, and `check` print the result words of the worked example's first row, its short-term row at 60 °C, and the network table's first row.  `figure.py` draws [the figure](#for-the-website) from the module's results.  The example modules import the body of `Nat.fold`, through which `LeanExe.loop` runs, with `import all Init.Data.Nat.Fold`, because core does not expose it to other modules and the kernel cannot otherwise evaluate a loop.  [The journal](journal.md) records the decisions and failures of the runs.

## For the website

![Left: the steady-state rating of a Drake conductor against the lower bound of the wind speed for a summer afternoon, a winter day, and a winter night, with the worked examples' ratings marked; right: the range of each line's DC flow over the test grid's box of injections against the limits of two ratings](rating.svg)

Grid operators can raise the capacity of a transmission line by rating it from measured weather, since wind and cold air cool the conductor.  This program rates each of six overhead lines, which share a conductor and differ in the bearing of their spans, from bounds on the conductor's temperature, the air temperature, the wind speed and direction, and the sunlight, and it credits the cooling of a wind across the line's span.  It returns the largest current at which the conductor stays at or below its maximum temperature and the time for which a larger current keeps it there, and it checks that every power injection in a range keeps each line of a network within its limit.  Proofs checked by the Lean proof assistant show that at the rating the conductor stays at or below its maximum temperature under the heat balance of IEEE Std 738, for all weather within the bounds, and that the rating is the largest current that the program's test admits.  The standard's formulas for the cooling enter the proofs as a premise.  The proofs cover the WebAssembly code that leanexe's verified compiler produces.

Caption: Left, the module's steady-state rating of a Drake conductor against the lower bound of the wind speed for three snapshots, with the worked examples' ratings marked; right, the range of each line's DC flow over the test grid's box of injections, colored by the limit that the accepted check assigns it, against the limits of the ratings 778 A and 1,307 A at 230 kV.

`uv run tests/linerating/figure.py Demos/LineRating/rating.svg`, after `tests/verified/run.sh --cases linerating`, draws the figure.  The left panel's ratings are the results of the module's `rate` at every 1 cm/s of the wind bound, each equal to the mirror's, and the right panel's flows come from the mirror's PTDFs, with the module's acceptance of the assignment drawn and its rejection, for line 0–1, of the summer limit on every line.  The script uses the colors, fonts, and light and dark styles of the site's figures, and the full check's item `linerating/figure` draws the figure again and requires it to equal this file.

## References

- IEEE Std 738-2012, IEEE Standard for Calculating the Current-Temperature Relationship of Bare Overhead Conductors
- [Mathlib: Mathlib.Analysis.Calculus.MeanValue](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Calculus/MeanValue.html)
- [Energy: authorization of battery power limits](../Energy/README.md)
- [Verified Compiler Manual](../../docs/verified-manual.md)
