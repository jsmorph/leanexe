# The logistic function, log1pexp, and logsumexp

[The implementation](Program.lean) exports three functions of sums of exponentials: the logistic function `1 / (1 + e ^ -x)`, `log1pexp x = log (1 + e ^ x)`, and `logsumexp xs = log Σ e ^ xs[j]` of an array, with the shift by the largest element.  The family groups them because `log1pexp x` is `logsumexp [0, x]` and the logistic function is its derivative, and the three share the method: one exponential of an argument of at most 0, so no exponential overflows.  The results are single values with the error bounds that the proofs give: five representable steps for the logistic function, seven for `log1pexp`, and for `logsumexp` an absolute and relative bound, `(2 n + 8) / 2 ^ 53 + |L| / 2 ^ 53`, which gives two steps where `|L| ≥ 2 n + 8` and stays absolute where cancellation brings `L` near 0.  Every theorem below reports no axioms other than `propext`, `Classical.choice`, and `Quot.sound`.

[The request](request.txt) states what the family provides.  [The review](review.md) records an independent comparison of the statements with the request: the wrong programs that the statements still admit, the changes that it led to, and the choices that the specification documents where C leaves a value open.  The statements and the theorems below are those after the changes.

## Specification

[The specification](Spec.lean) states each function against Mathlib's `Real.exp` and `Real.log` and the value of a binary64 word, with the bound of its proof.  `Spec.Logistic x r` holds when `r` lies within five steps of the rounding of `1 / (1 + e ^ -x)` for finite `x` and within four for `x ≥ 0`, is 1 at `+∞` and `+0` at `-∞`, and is the canonical NaN at a NaN.  `Spec.Log1pexp x r` holds when `r` lies within seven steps of the rounding of `log (1 + e ^ x)` for finite `x` and within six for `x ≤ 0`, is `+∞` at `+∞` and `+0` at `-∞`, and is the canonical NaN at a NaN.

`Spec.LogSumExp xs r` states the accuracy for an array of at most `2 ^ 24` elements and the special values for any array of fewer than `2 ^ 64` elements, the count of the program's loops.  For elements that are finite or negative infinity, at least one finite, `r` is finite and lies within `(2 n + 8) / 2 ^ 53 + |L| / 2 ^ 53` of `L = log Σ e ^ xs[j]`, where negative infinity contributes 0, and within two steps of the rounding of `L` where `|L| ≥ 2 n + 8`.  An element that is a NaN gives the canonical NaN; otherwise an element of `+∞` gives `+∞`, and an empty array or one whose elements are all `-∞` gives `-∞`.  The bound of `n` elements keeps the summation's error factor `n (1 + 2 ^ -28) / 2 ^ 53` below `2 ^ -28`, and an array in WebAssembly's memory of 4 GiB holds fewer than `2 ^ 29` doubles.

| Function | Finite argument | `+∞` | `-∞` | NaN |
|---|---|---|---|---|
| logistic | within 5 steps (4 for `x ≥ 0`) | 1 | `+0` | canonical NaN |
| `log1pexp` | within 7 steps (6 for `x ≤ 0`) | `+∞` | `+0` | canonical NaN |
| `logsumexp` | `(2 n + 8) / 2 ^ 53 + |L| / 2 ^ 53`; 2 steps for `|L| ≥ 2 n + 8` | an element `+∞`: `+∞` | all `-∞` or empty: `-∞` | an element NaN: canonical NaN |

## Algorithm

The logistic function computes `e = exp (-|x|)` and returns `e / (1 + e)` for negative `x` and `1 / (1 + e)` otherwise.  `log1pexp` computes `l = log1p (exp (-|x|))` and returns `l` for `x ≤ 0` and `x + l` otherwise, from `log (1 + e ^ x) = x + log (1 + e ^ -x)`.  `logsumexp` finds the largest element `m` with a scan that ignores NaNs and reports them, and returns `m + log s`, where `s` sums `exp (x - m)` over the elements other than negative infinity; the term of `m` is 1, so `s ≥ 1`.  The functions call the library's [`exp`](../Exp/README.md), [`log`](../Log/README.md), and [`log1p`](../Log1p/README.md), each within one step of its function.

## Proof

| Module | Content |
|---|---|
| `StepError` | One step of `0 ≤ y < 2 ^ 1023` as an error, `3 y / 2 ^ 53` plus `2 ^ -1019` below `2 ^ -1021` (`within_one_error`); two steps through a nearby value (`within_two_near`); the exact operations of the tiny path (`one_add_tiny`, `div_one`, `log1p_tiny`); `exp` at `-∞` and at a NaN. |
| `LogisticTheorem` | For `x ≥ 0`, 3.5 units of roundoff relative to `1 / (1 + t)` with `t = e ^ -|x|` (`pos_real`), four steps; for `x < 0` and `t ≥ 2 ^ -60`, five units (`neg_real`), since `e / (1 + e) - t / (1 + t) = (e - t) / ((1 + e)(1 + t))`; below, `1 + e` rounds to 1 and the result is `e`, within two steps. |
| `Log1pexpTheorem` | `6 1/16` units relative to `log (1 + t)` for `t ≥ 2 ^ -60` (`log1p_stage`), from `log (1 + t) ≥ t / (1 + t)`; the sum `x + l` adds one rounding, seven steps; for `t < 2 ^ -60`, `log1p e = e`. |
| `LogSumExpTerm` | Each term `exp (x - m)` within `3 e ^ (x - m) / 2 ^ 53 + (3/8) / 2 ^ 53` of `e ^ (x - m)` (`term_bound`): the rounding of `x - m` costs at most `0.37 · 2 ^ -53` since `a e ^ -a ≤ 1 / e`, and a difference below `-1024` rounds to at most `-512` or overflows to `-∞`. |
| `LogSumExpLoops` | The scan's invariant (`scan_inv`) and the summation's, `n (1 + 2 ^ -28) T / 2 ^ 53` (`sum_inv`). |
| `LogSumExpTheorem` | The logarithm within `(9/5 n + 15/2) / 2 ^ 53` of `log S` (`log_part_bound`), the final sum by its relative rounding or, beyond `2 ^ 1000`, by the nearest rounding, `logsumexp_error`, and `logsumexp_within`. |
| `SpecTheorem` | The special values and `logistic_spec`, `log1pexp_spec`, and `logsumexp_spec`. |
| `Master`, `File` | The master theorems and the file theorems. |

The bounds are those the proofs reach, and the measured errors below are smaller: the error lemma of one step, `3 y / 2 ^ 53`, counts a step as two units of roundoff at the bottom of a binade, and the logistic function's five steps come from three such units of the exponential with two roundings.  The absolute part of `logsumexp`'s bound comes from `log S` with `1 ≤ S ≤ n`: its error does not shrink with `L`, which `m + log S` can bring to 0.

## Implementation

The program is the repository's own, in the verified compiler's dialect.  The functions take the tables of `exp` and `log` as arguments, and the exports pass `Exp.expTable`, `Log.logTable`, and `Log.logTable2`; a function of the module calls the table-taking forms.  The module's exports are `logistic` (15), `log1pexp` (16), and `logsumexp` (17), after `alloc`, `release`, and the functions of `exp`, `log`, and `log1p`.  `logsumexp` takes its array as a borrowed argument.

## Theorems

| Theorem | Statement |
|---|---|
| `LogisticTheorem.logistic_within` | For finite `x`, `WithinSteps 5 (logisticReal (value x.toBits)) (logistic x).toBits`. |
| `LogisticTheorem.logistic_within_nonneg` | The same with four steps for `0 ≤ value x.toBits`. |
| `Log1pexpTheorem.log1pexp_within` | For finite `x`, `WithinSteps 7 (log1pexpReal (value x.toBits)) (log1pexp x).toBits`. |
| `Log1pexpTheorem.log1pexp_within_nonpos` | The same with six steps for `value x.toBits ≤ 0`. |
| `LogSumExpTheorem.logsumexp_error` | For `xs.size ≤ 2 ^ 24` and `FiniteDomain xs`, the result is finite and lies within `(2 n + 8) / 2 ^ 53 + |L| / 2 ^ 53` of `L = logsumexpReal xs`. |
| `LogSumExpTheorem.logsumexp_within` | Under the same hypotheses and `2 n + 8 ≤ |L|`, `WithinSteps 2 L (logsumexp xs).toBits`. |
| `SpecTheorem.logistic_spec`, `log1pexp_spec`, `logsumexp_spec` | `Spec.Logistic`, `Spec.Log1pexp`, and `Spec.LogSumExp` hold of the programs on every argument. |
| `logistic_master`, `log1pexp_master`, `logsumexp_master` | Each export, called from a ready store, returns without a trap a result that meets its predicate of `Spec` (`Verified.Master`). |
| `File.logsumexp_file`, `logsumexp_file_decode` | `build/verified/logsumexp.wasm` holds `encode compiled.module` and decodes to it; the proof names the master theorems. |

## Tests

`make emit-logsumexp file-logsumexp cases-logsumexp native-verified-logsumexp` writes the module, checks the file theorems, and runs 223 cases of [the case generator](../../../../tests/TestSupport/Numerics/Float64Cases.lean) in Wasmtime and in the C form: the special values, signed zeros, subnormals, arguments near the thresholds of `exp`, and arrays that are empty, hold NaNs and infinities, cancel near `L = 0`, or whose differences overflow, such as `[-1e308, 1e308]`.  `make accuracy-LogSumExpAccuracy` compares the results of [the native check](../../../../tests/TestSupport/Numerics/LogSumExpAccuracy.lean) with references computed with Lean's integers at 480 bits: 100,024 results of the logistic function lie within 2 units of the reference, 12,138 of them unequal, and of `log1pexp` within 1 unit, 4,230 of them unequal; 3,500 sums lie within 0.69 of the proved bound, and those with `|L| ≥ 2 n + 8` within 1 unit of the reference.  `make float64-check` compares the compiled module with mpmath at 60 digits and more: the logistic function and `log1pexp` lie within 1 unit of the reference on 8,027 arguments, and 699 sums lie within 0.68 of the proved bound.

## References

1. ISO/IEC 9899:2018, Programming languages — C, 7.12.6 and Annex F; draft WG14 N2310, https://www.open-std.org/jtc1/sc22/wg14/www/docs/n2310.pdf.
2. IEEE Std 754-2019, IEEE Standard for Floating-Point Arithmetic, IEEE, 2019, DOI 10.1109/IEEESTD.2019.8766229, clause 9.2 (`exp`, `log`, `logp1`).
