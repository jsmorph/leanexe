# Interval arithmetic

[The native operations](Program.lean) compute with closed intervals whose endpoints are binary64
values.  An `Interval` holds a status word and the endpoints `lo` and `hi`, with status zero for
an accepted interval and status one for rejection.  Every operation rejects when an operand is
rejected or when one of its [checked outward-rounded operations](../Bounds/README.md) rejects, so
a chain of operations needs one test of the final status.

| Operation | Result | Rejects |
|---|---|---|
| `make lo hi` | `[lo, hi]` | A nonfinite endpoint, or `lo > hi` |
| `point x` | `[x, x]` | A nonfinite `x` |
| `add`, `sub`, `mul` | Sum, difference, and product, each endpoint rounded outward | An endpoint that overflows |
| `neg` | `[-hi, -lo]`, exact | Nothing beyond a rejected operand |
| `div a b` | Quotient by an interval with `0 < b.lo` or `b.hi < 0` | A divisor that holds zero, or an endpoint that overflows |
| `sqrt` | Square roots of the endpoints, rounded outward | A lower endpoint below zero, the encoding of `-0` excepted |
| `abs` | Absolute values of the interval's points, exact | Nothing beyond a rejected operand |
| `clamp a lo hi` | The part of `a` between finite `lo` and `hi` | A nonfinite bound |
| `increasing a flo fhi` | Image of `a` under an increasing function, from its computed values at the two ends | A step past the finite range |
| `decreasing a flo fhi` | Image of `a` under a decreasing function | A step past the finite range |

`mul` and `div` take the smallest of the four corner results rounded down and the largest of the
four rounded up, eight checked operations for each call.  `increasing` and `decreasing` take the
floats that the calling program computed with a library function, such as
`increasing a (exp a.lo) (exp a.hi)`, and move each two steps outward with `outward2`.  The
library functions take their tables as parameters, so the call stays in the program that owns the
tables.

## Theorems

[The soundness proofs](Proof.lean) state each result with `Contains i x`: the interval `i` has
status zero, its endpoints are finite, and the real `x` lies between their values.  Each theorem
takes an accepted result and gives the acceptance of the operands and the inclusion of the real
result for every real point of the operands.  `make` and `clamp` accept records that no operation
produces, such as an accepted status with `lo > hi`, and such a record contains no real number, so
the theorems hold for it without content.

| Theorem | Conclusion for an accepted result |
|---|---|
| `make_sound` | The endpoints are finite and ordered, and `make lo hi` contains every real between their values. |
| `point_sound` | `point x` contains the value of `x`. |
| `add_sound`, `sub_sound`, `mul_sound` | The result contains `x + y`, `x - y`, or `x * y` for `x` in `a` and `y` in `b`. |
| `neg_sound`, `abs_sound` | The result contains `-x` or the absolute value of `x` for `x` in `a`. |
| `div_sound` | For `x` in `a` and `y` in `b`, `y` is not zero and the result contains `x / y`. |
| `sqrt_sound` | For `x` in `a`, `x` is not negative and the result contains its square root. |
| `clamp_sound` | The result contains every `x` in `a` between the values of the bounds. |
| `increasing_sound`, `decreasing_sound` | For a real function monotone on `[a.lo, a.hi]` and floats within one step of the nearest-even rounding of its values at the two ends, the result contains `f x` for `x` in `a`. |

[The step lemmas](Steps.lean) supply the bound that `increasing_sound` and `decreasing_sound`
use.  `F64SignedRounding.WithinSteps 1 y w` places the word `w` within one position of the
nearest-even reference of `y` on the ordered line of doubles.  `upper_of_position` and
`lower_of_position` state that a finite word above the reference's position has a value of at
least `y` and that one below it has a value of at most `y`, and `position_nextUp` and
`position_nextDown` state that the adjacent words of a finite word lie one position away.
`two_up` and `two_down` combine them for two steps.  The accuracy theorems of the library's `sin`,
`cos`, `asin`, `acos`, `atan`, `erf`, and `erfc` have this form, and
`F64SignedRounding.within_of_nonneg` derives it from the theorem of `exp`.

[The compiled module](Compiled.lean) supplies execution proofs for every operation, with
[a flat encoding](Encoding.lean) of the status and the endpoints as `UInt64 × Float × Float`, and
[the file theorems](File.lean) identify `build/verified/libinterval.wasm`.

## Further operations

[The further operations](Functions.lean) serve programs that evaluate a formula on intervals, and [their proofs](FunctionsProof.lean) state each result with `Encloses i x`: the interval `i` contains `x` when it is accepted.  A theorem `encloses_f` derives the relation for a result from the relation for the operands, so a proof about a chain of operations applies one theorem for each operation and needs no case analysis on acceptance.  [The arithmetic enclosures](ArithEncloses.lean), the module `Library.Numerics.Interval.ArithEncloses`, declare `Encloses` with its theorems for `add`, `sub`, `mul`, `div`, `neg`, `abs`, and `sqrt`, the values of the literals 0 and 1, and the sign lemmas of the last paragraph.  That module imports the soundness proofs and no trigonometric module, so a proof that states only arithmetic enclosures does not depend on the trigonometric proofs or on the compilation of the trigonometric library, which the proofs of `sinI` and `cosI` import.

| Operation | Result | Rejects |
|---|---|---|
| `ofInt n`, `ratio n d` | The integer `n`, exact for `\|n\| ≤ 2^53`, and an interval that contains `n / d` | A zero `d` |
| `piI` | The doubles on each side of `π` | Nothing |
| `sq a`, `imax a b` | Squares and maxima of the points | Nothing beyond a rejected operand |
| `ifPos c p q` | `p` when `c` lies above zero, `q` when it lies at or below zero | A `c` with points on both sides |
| `sinI a`, `cosI a` | Sines and cosines of the points: the library's value at the midpoint, two steps outward, widened by the distance to the endpoints | A step past the finite range |
| `logI tab tab2 a` | Logarithms of the points of an interval above zero: `Log.logWith` at the endpoints, two steps outward | An interval that does not lie above zero, or a step past the finite range |
| `twoThirds a` | `x^(2/3)` for an interval above zero: `pow` at the endpoints, four steps outward, accepted when the cubes bracket the squares of the endpoints | An interval that reaches zero, or a failed test of the cubes |
| `threeHalves a`, `sevenHalves a` | `x^(3/2)` and `x^(7/2)` as products with the square root | A lower endpoint below zero |

`encloses_ifLt` states the selection on `x < y`, computed from the sign of the difference.  `encloses_twoThirds` holds for any tables of `pow`, since the test of the cubes decides acceptance, and `encloses_sinI` and `encloses_cosI` hold for the tables `Trig.invPi` and `Trig.halfPi`, whose accuracy theorems they use.  `encloses_logI` holds for the tables `Log.logTable` and `Log.logTable2` of the logarithm, whose accuracy theorem `Log.LogTheorem.log_within_one` it uses.  `Contains.pos_of_lo` and its siblings turn a comparison of an endpoint with zero into the sign of every point.

## One source for a real function and its interval program

[The command `enclosure_def`](Enclose.lean) reads a chain of `let` bindings over real expressions and declares the real function `f`, the interval function `fI` in the verified compiler's dialect, and the theorem `f.encloses`: the result of `fI` encloses the result of `f` when each interval argument encloses the real argument.  The interval function replaces each real operation with the interval operation of the tables above, a literal with `ofInt` or `ratio`, and a call of another such function `g` with `gI`.  A body may end in a tuple and may bind the components of a tuple.

```lean
enclosure_def mean (xke no ecco tempa tempe templ mm0) :=
  let am := (xke / no) ^ (2 / 3 : ℝ) * tempa * tempa
  let em0 := ecco - tempe
  (am, xke / am ^ (3 / 2 : ℝ), em0, max em0 1.0e-6, mm0 + no * templ)
```

The tactic `enclose` proves the theorem.  It walks the two chains of bindings together, proves for each pair of bound values that the interval value encloses the real value, by the theorems with the label `enclose`, and continues with the two bound variables and that fact.  [The SGP4 demo](../../../Demos/Sgp4/README.md) states its model this way.

## Elementary functions and set operations

[The elementary functions](Elementary/Program.lean) add interval versions of `exp`, `expm1`, `exp2`, `exp10`, `log1p`, `log2`, `log10`, `atan`, `atan2`, `tan`, `asin`, `acos`, `sinh`, `cosh`, `tanh`, `erf`, `erfc`, `hypot`, the integer power, and the real power, and the set operations hull and intersection.  Their results are enclosures, the kind of result that the user chose for results that feed verdicts, authorizations, and safety checks: an accepted result contains the function's value at every point of its operands, and a rejected result claims nothing.  [The request](Elementary/request.txt) states the task, and [the statement review](Elementary/review.md) compares the theorems with it.  The demos keep their local versions, `asinI`, `acosI`, `arctanI`, `axisI`, `expI`, `erfI`, `erfcI`, `hullOf`, and `meet`, which the functions below generalize; a later change moves the demos onto the library.

| Operation | Value at the points `x` (and `y`) | Method | Rejects |
|---|---|---|---|
| `hull a b` | The smallest interval that holds both operands | `make` of `fmin` of the lower ends and `fmax` of the upper ends; the empty set is the identity | A rejected operand, a nonfinite end |
| `intersection a b` | The common part, or the empty set | `fmax` of the lower ends and `fmin` of the upper ends; status 2 when they are out of order or an operand is empty | A rejected operand |
| `meet a b` | The intersection of two enclosures of one quantity | `intersection`, or the other operand when one is rejected | Two rejected operands |
| `expI`, `expm1I`, `exp2I`, `exp10I` | `Real.exp x`, `Real.exp x - 1`, `2 ^ x`, `10 ^ x` | `increasing` | A step past the finite range |
| `log1pI` | `Real.log (1 + x)` | `increasing` | An operand not above -1, or a step past the range |
| `log2I`, `log10I` | `Real.logb 2 x`, `Real.logb 10 x` | `increasing` | An operand not above 0, or a step past the range |
| `atanI` | `Real.arctan x` | `increasing` | Nothing beyond a rejected operand or a NaN end |
| `asinI`, `acosI` | `Real.arcsin x`, `Real.arccos x` | `increasing`, `decreasing` | An operand that leaves `[-1, 1]` |
| `sinhI`, `tanhI` | `Real.sinh x`, `Real.tanh x` | `increasing4` | A step past the finite range |
| `coshI` | `Real.cosh x` | `increasing` on `abs a` | A step past the finite range |
| `erfI`, `erfcI` | `RealErf.erf x`, `RealErf.erfc x` | `increasing`, `decreasing` | Nothing beyond a rejected operand or a NaN end |
| `tanI` | `Real.tan x` | `increasing` after a test that excludes a pole | An operand that the test does not clear of the poles `π/2 + kπ` |
| `pownI a n` | `x ^ n` for `n : Int64`, as `zpow` | For `\|n\| ≤ 2 ^ 53`, `pow` at the ends of `a` or of `abs a`, by the sign and parity of `n`; otherwise `(x ^ k) ^ 2048 · x ^ l` with `n = 2048 k + l` | A negative `n` with 0 in `a`, a step past the range |
| `powI a b` | `x ^ y`, as `Real.rpow` | The least and the greatest of `pow` at the four corners, two steps outward | A base below 0, a base that reaches 0 with exponents that reach 0, a step past the range |
| `atan2I y x` | `atan2 y x`, the argument of `x + y i` | `atan2` at the corners that each region of the plane selects, three steps outward | A box that meets the origin or the negative x-axis |
| `hypotI a b` | `Real.sqrt (x ^ 2 + y ^ 2)` | `sqrt` of the clamped sum of `sq a` and `sq b`, scaled by `2 ^ ∓600` | A step past the finite range |

The library had no status for the empty set, and this family adds status 2 for it.  Only `hull`, `intersection`, and `meet` produce or read status 2: `hull` returns the other operand when one is empty, `intersection` returns status 2 when an operand is empty or the operands share no point, and every other operation, those of `Program.lean` included, tests `status == 0` and rejects an empty operand with status 1, where IEEE Std 1788-2015 would return the empty set.  A rejected operand gives a rejection everywhere but in `meet`, which treats a rejected enclosure as no information about the quantity and returns the other operand, as the demos' `meet` does.  An operand that leaves a function's domain is rejected, as `logI` rejects an interval that does not lie above zero, so `acosI` rejects `[-2, 0.5]` where the Lambert box's `acosI` clamps the operand to `[-1, 0.5]`.  The domains are those of the request: `(-1, ∞)` for `log1p`, `(0, ∞)` for `log2` and `log10`, `[-1, 1]` for `asin` and `acos`, nonnegative bases for the real power with `0 ^ y` only for `y > 0`, nonzero bases for a negative integer exponent, and the plane without the closed negative x-axis for `atan2`.

A monotone function takes the library's binary64 value at each end of the operand and moves it outward by one step more than its accuracy theorem allows: two steps for `exp`, `expm1`, `exp2`, `exp10`, `log1p`, `log2`, `log10`, `atan`, `asin`, `acos`, `cosh`, `erf`, `erfc`, `tan`, and `pow`, whose theorems allow one, three for `atan2`, whose theorem allows two (`outward3`), and four for `sinh` and `tanh`, whose theorems allow three (`increasing4`).  `cosh` and the even powers split at zero by evaluating on `abs a`, since `cosh x = cosh |x|` and `x ^ n = |x| ^ n` for even `n`.  The real power is monotone in each argument on its domain, so its least and greatest values over a box lie at the corners (`rpow_corners`).  For `|n| > 2 ^ 53`, whose float is not exact, `pownI` writes `n = 2048 k + l` with the truncated quotient and remainder, `|k| ≤ 2 ^ 52`, and multiplies the 2048th power of the enclosure of `x ^ k`, eleven interval squarings (`sq2048`), by the enclosure of `x ^ l`.  A function that reads tables has a form `fIWith` that takes them, as the binary64 functions do, and `fI` applies it to the library's tables; a program that compiles such a function passes its own tables to `fIWith`.

The tangent increases between consecutive poles `π/2 + kπ`, and no double is a pole, since `π` is irrational (`not_pole_value`).  `tanI` accepts an operand when an upper bound `w` of its width and the computed values exclude a pole.  The first test takes `w ≤ 1.5` with the result's ends in order: a pole inside such an operand makes the tangent exceed 0.05 at the lower end and fall below -0.05 at the upper end, and words within three steps of those values keep their signs (`near_no_pole`).  The second takes an operand within `[-c, c]` for the double `c` below `π/2`, which holds no pole (`principal_no_pole`).  The third takes `w` at most the double below `π` with the upper bound of the tangent at the lower end at or below the lower bound at the upper end, which a pole inside excludes by periodicity (`far_no_pole`).  A comparison of the computed tangents alone would reject an operand of two adjacent doubles whose values round in opposite directions, and the first test avoids it.

Mathlib has no real `atan2`, so `atan2 y x` is `Complex.arg (x + y i)`, the angle in `(-π, π]` that the accuracy theorem of the library's `atan2` names, with `atan2 0 0 = 0`.  The quadrant lemmas relate it to `Real.arctan`: `atan2_of_pos` gives `arctan (y / x)` for `x > 0`, `atan2_of_neg_of_nonneg` and `atan2_of_neg_of_neg` give `arctan (y / x) + π` and `arctan (y / x) - π` for `x < 0`, and `atan2_zero_left_pos` and `atan2_zero_left_neg` give `±π/2` on the y-axis.  Right of the y-axis the angle increases with `y`, above the x-axis it decreases with `x`, and below it increases with `x`, so `atan2I` reads the corners that each case fixes, and the library's `atan2` at a corner with `y = ±0` and `x > 0` returns `y` exactly (`atan2_corner_within`).

`hypotI` bounds `√(x² + y²)` with the interval square root of the sum of `sq a` and `sq b`, clamped at 0 since outward rounding moves a square of 0 below 0.  It predates [the binary64 `hypot`](../Float64/Hypot/README.md) of the library and does not call it.  When the larger magnitude of the operands exceeds `2 ^ 500`, both operands are multiplied by `2 ^ -600` and the result by `2 ^ 600`, so that the squares do not overflow, and below `2 ^ -500` the factors are reversed, so that the squares do not underflow to 0.  `hypot_scale` shows that the scaling leaves the real value unchanged, so the enclosure holds whichever branch the comparisons take, and `hypotCore` is the unscaled form.

### Theorems of the elementary functions

Each function `fI` but `hypotI` has four theorems.  `fI_status` states that its status is 0 or 1, never the status 2 of the empty set, so that `hull` cannot drop a failure as an empty operand.  `fI_sound` takes an accepted result and gives the acceptance of the operands and, for every point of the operands, the domain fact that the function's test establishes and the inclusion of the function's value; `encloses_fI` states the inclusion with `Encloses` and drops the domain facts, which matter since Mathlib's functions are total, `Real.arcsin 2 = π / 2` among them; and `fI_accepted` states that an operand that contains a point, lies in the domain, and keeps the function within `2 ^ 1023` in magnitude gives an accepted result, for `tanI` an operand of width at most 1 or within the principal branch, and for `pownI` an exponent of magnitude at most `2 ^ 53`.  [The master theorems](Elementary/Master.lean) state both for each export of the compiled module.

| Theorem | Module | Statement |
|---|---|---|
| `hull_sound`, `hull_accepted`, `hull_values`, `hull_left_empty`, `hull_empty_right`, `hull_rejected`, `encloses_hull_left` | [`SetProof.lean`](Elementary/SetProof.lean) | An accepted hull contains every point of both operands, which are accepted or empty; two intervals that contain a point each give the accepted interval from the smaller lower end to the larger upper end; an empty operand gives the other; a rejected operand with no empty one gives a rejection; the hull encloses what an operand other than the empty set encloses. |
| `intersection_sound`, `intersection_empty`, `intersection_accepted`, `intersection_disjoint`, `intersection_empty_operand`, `intersection_rejected`, `intersection_values` | [`SetProof.lean`](Elementary/SetProof.lean) | An accepted intersection contains every real in both operands, from the larger lower end to the smaller upper end; status 2 means that no real lies in both, and two intervals that contain a point each and share none, or an empty operand, give it; a common point gives acceptance; a rejected operand gives a rejection. |
| `encloses_intersection`, `encloses_meet`, `meet_accepted` | [`SetProof.lean`](Elementary/SetProof.lean) | Both enclose every quantity that both operands enclose; `meet` of two intervals with a common point is accepted. |
| `expI_sound` to `log10I_sound`, `expI_accepted` to `log10I_accepted` | [`ExpLogProof.lean`](Elementary/ExpLogProof.lean) | The exponentials and logarithms, with `-1 < x` or `0 < x` for the logarithms. |
| `atanI_sound`, `asinI_sound`, `acosI_sound` and their `accepted` forms | [`InverseTrigProof.lean`](Elementary/InverseTrigProof.lean) | The inverse functions, with `-1 ≤ x ≤ 1` for `asin` and `acos`; every operand that contains a point is accepted by `atanI`, and every one within `[-1, 1]` by `asinI` and `acosI`. |
| `sinhI_sound`, `tanhI_sound` and their `accepted` forms | [`HyperbolicProof.lean`](Elementary/HyperbolicProof.lean) | The hyperbolic sine and tangent, from values within three steps; `tanh_monotone` supplies the monotonicity that Mathlib lacks. |
| `erfI_sound`, `erfcI_sound` and their `accepted` forms | [`ErfProof.lean`](Elementary/ErfProof.lean) | The error functions of `LeanExe.ProofKit.RealErf`. |
| `coshI_sound`, `pownI_sound`, `powI_sound` and their `accepted` forms | [`PowerProof.lean`](Elementary/PowerProof.lean) | `cosh`, `x ^ n` for every `Int64` exponent with `x ≠ 0` for `n < 0`, accepted for `\|n\| ≤ 2 ^ 53`, and `x ^ y` with `x ≥ 0` and `x > 0` or `y > 0`; `rpow_corners` bounds the real power over a box by its corners. |
| `tanI_sound`, `tanI_accepted`, `tan_monotoneOn`, `not_pole_value`, `principal_no_pole` | [`TanProof.lean`](Elementary/TanProof.lean) | An accepted `tanI` comes from an operand without a pole and contains the tangent of each point; an operand without a pole, of width at most 1 or within the principal branch, on which the tangent stays within `2 ^ 1023`, is accepted; `principal_no_pole` clears the principal branch; the tangent increases on an interval without a pole. |
| `atan2I_sound`, `atan2I_accepted`, `atan2_of_pos` and the other quadrant lemmas | [`Atan2Proof.lean`](Elementary/Atan2Proof.lean) | An accepted `atan2I` comes from a box off the origin and the negative x-axis and contains the angle of each point; every box right of the y-axis, above the x-axis, or below it that contains a point is accepted. |
| `hypotI_sound`, `encloses_hypotI`, `hypot_scale` | [`HypotProof.lean`](Elementary/HypotProof.lean) | An accepted `hypotI` contains `√(x² + y²)` for every pair of points. |
| `increasing4_sound`, `outward3_upper`, `outward4_upper` and their lower forms | [`Outward.lean`](Elementary/Outward.lean) | Three and four steps outward bound a value from a word within two and three steps of its rounding. |
| `increasing_accepted_on` and its siblings, `outward2_accepted_of` | [`Accept.lean`](Elementary/Accept.lean) | The reference of a real of magnitude at most `2 ^ 1023` lies far enough from infinity that the words a few steps from it are finite, so the outward steps accept. |

The theorems hold for the library's tables: `expI`, the other wrappers, and the master theorems fix them, and `fIWith` applied to the same tables is the same term.

### The compiled module and its tests

[The compiled module](Elementary/Compiled.lean) holds the interval functions with the binary64 functions that they call, 168 functions and 13 tables, and its checked build took 364 s with a peak of 5.2 GB on an AArch64 host with two Lean threads.  [The file theorems](Elementary/File.lean) identify `build/verified/libelementary.wasm`, and `make native-verified-libelementary` translates all 168 functions to C, compiles them with CompCert, and runs the cases.  [The case generator](../../../tests/TestSupport/Elementary/Cases.lean) gives each function points, wide intervals, the ends of each domain and intervals across them, the minima of `cosh` and of the even powers, intervals next to and across the poles of `tan`, boxes in each quadrant and across each half-axis for `atan2`, boxes that meet the negative x-axis or hold the origin, operands whose results overflow, and empty, rejected, disjoint, and malformed operands of the set operations, 1,943 cases that `make cases-libelementary` runs in Wasmtime against native Lean.

`make elementary` runs [the mpmath check](../../../tests/elementary/oracle.py): for each case it calls the compiled module in Wasmtime, computes at 60 digits the exact range of the function over the operands from the ends and the critical points inside them, requires an accepted result to contain it, and requires the status that the rules above give, accepted for an operand in the domain whose range stays within `2 ^ 1000` and rejected outside the domain.  All 1,943 cases passed.  The widths, in units in the last place of the exact range's ends, of the accepted results:

| Export | Accepted | Largest distance beyond the range | Median distance |
|---|---|---|---|
| `expI`, `exp2I`, `exp10I` | 21, 19, 20 | 2.43, 2.44, 2.43 | 2.2, 2.0, 2.0 |
| `expm1I` | 20 | 4.04 | 2.2 |
| `log1pI`, `log2I`, `log10I` | 19, 17, 17 | 2.59, 4.0, 4.22 | 2.0, 2.0, 2.05 |
| `atanI`, `asinI`, `acosI` | 23, 17, 17 | 2.61, 2.48, 2.48 | 2.22, 2.0, 2.28 |
| `sinhI`, `coshI`, `tanhI` | 25, 25, 31 | 4.71, 2.71, 8.08 | 4.31, 2.16, 4.0 |
| `erfI`, `erfcI` | 25, 25 | 4.19, 4.1 | 2.13, 2.0 |
| `tanI` | 30 | 2.39 | 2.22 |
| `pownI` for `\|n\| ≤ 2 ^ 53`, `powI` | 364, 10 | 2.5, 2.44 | 2.0, 2.0 |
| `pownI` for `\|n\| > 2 ^ 53` | 111 | 13,460 | 2.0 |
| `atan2I`, `hypotI` | 19, 15 | 3.41, 5.0 | 3.21, 2.62 |
| `hull`, `intersection`, `meet` | 49, 35, 35 | 0 | 0 |

A distance above the steps of the method comes from a range end just below a power of 2, whose result end lies in the next binade, with steps twice the unit of the end's binade: `tanh 20` lies just below 1, and four steps above 1 are eight units of `[1/2, 1)`, and `erf 6`, `log2` of the largest double, and `log10 0.1` give the distances near 4.  The largest distance of `pownI` comes from `(1 + 2 ^ -52) ^ (2 ^ 53 + 1)`, whose enclosure of `x ^ k` the eleven squarings widen 2048 times, a relative width of `3 × 10 ^ -12`.  Relative to the width of the exact range, every result with an exact width above `2 ^ -1000` is at most 1.008 times as wide, except `pownI` with exponents above `2 ^ 53`, at most 3 times, and `tanhI` on `[22, 30]`, whose exact range is `1.6 × 10 ^ -19` wide and whose result reaches four steps beyond 1.  The unscaled `hypotCore` returns the upper end `3.8 × 10 ^ -162` for `(10 ^ -300, 10 ^ -300)` and for `(0, 0)`, the square root of the subnormal to which the squares round, which is the case that the scaling of `hypotI` avoids: `hypotI` returns `[1.4142135623730944 × 10 ^ -300, 1.4142135623730959 × 10 ^ -300]` and `[-2 ^ -1074, 2 ^ -1074]` for them.

## Limits

The theorems concern real numbers between endpoint values and leave the width of a result
unbounded.  An expression in which a variable occurs more than once gives an interval wider than
its range.  `mul` and `div` reject when any of the four corner results overflows, including a
corner that the extreme does not select.  `increasing` and `decreasing` cover only functions
monotone on the whole operand, and they widen each computed value by two steps, the least
widening that a one-step accuracy theorem supports.  `sinI` and `cosI` return an interval wider
than the range by up to the width of the operand.  `enclosure_def` reads the operations of its
table and no others, and its interval function evaluates both branches of a selection.

The elementary functions add their own limits.  `tanI` rejects a pole-free operand outside the
principal branch whose rounded width exceeds the double below `π`, such as
`[1.5707963267948968, 4.71238898038469]`, and one wider than 1.5 whose tangents at the ends lie
within a few steps of each other.  For an exponent
above `2 ^ 53` in magnitude, `pownI` raises an enclosure of `x ^ k` to the 2048th power, which
multiplies its relative width by about 2048, and no theorem states its acceptance.  The status of the
empty set passes through `hull`, `intersection`, and `meet` alone.  The acceptance theorems let a
function reject when its value on the operand exceeds `2 ^ 1023`, within a factor 2 of the
overflow threshold.  `tanI_accepted` covers operands of width at most 1, from the rounding bound
of `LeanExe.ProofKit.F64ErrorTrack.sub_approx` on the width test, and `hypotI` has no acceptance
theorem, since one would need such bounds for every product, sum, and square root of the scaled
branches.  The cases check that `hypotI` accepts `(2 ^ 600, 0)`, `(2 ^ 1000, [1, 2])`, and
`(2 ^ 1022, 2 ^ 1022)`, which the unscaled `hypotCore` rejects.  A record with `lo > hi` or a nonfinite end, which only a caller
that skips `make` builds, passes through the monotone functions to a result that holds no real,
as through `increasing`, and the theorems hold for it without content.

## References

1. IEEE, *IEEE Standard for Interval Arithmetic*, IEEE Std 1788-2015, 2015, [doi:10.1109/IEEESTD.2015.7140721](https://doi.org/10.1109/IEEESTD.2015.7140721).
2. IEEE, *IEEE Standard for Interval Arithmetic (Simplified)*, IEEE Std 1788.1-2017, 2018, [doi:10.1109/IEEESTD.2018.8277144](https://doi.org/10.1109/IEEESTD.2018.8277144).

Neither standard was available while the elementary functions were written.  The list of
functions, the domains of `pow`, `pown`, `log1p`, and `atan2`, the convex hull and the
intersection as set operations, and the empty set as an interval follow the request and a
recollection of the two standards' tables of operations, so this README cites no clause numbers
and quotes no text, and a reader with the standards can check those choices against them.

## Internal references

- [Checked outward rounding](../Bounds/README.md)
- [Shared proof lemmas: Floating-point values and error bounds](../../../LeanExe/ProofKit/README.md#floating-point-values-and-error-bounds)
