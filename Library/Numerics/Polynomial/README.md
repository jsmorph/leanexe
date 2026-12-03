# Polynomials and Chebyshev series in binary64

## Request and kinds of results

[The request](request.txt) asks for the evaluation of a polynomial with binary64 coefficients `a₀, …, aₙ` at a binary64 `x` by Horner's rule, of its value and derivative by the paired recurrence, of its range on an interval of [the interval library](../Interval/README.md) by Horner's rule and by the centered form, of a Chebyshev series `Σₖ cₖ Tₖ(x)` by Clenshaw's recurrence, and of the value by the compensated Horner scheme of Graillat, Langlois, and Louvet, with TwoSum and Dekker's TwoProduct of [the error-free family](../ErrorFree/README.md).  The value, the value with the derivative, the Chebyshev sum, and the compensated value are single values with proved error bounds, for code that evaluates many points.  The two interval forms are enclosures, for results that feed a verdict, an authorization, or a safety check.  [The specification](Spec.lean) states every value against Mathlib: `poly a` is the polynomial `Σᵢ C(aᵢ) Xⁱ` of the coefficients' values, the derivative is `Polynomial.derivative`, and the series is `chebyshev c = Σₖ C(cₖ) T ℝ k` with `Polynomial.Chebyshev.T`.

The first Chebyshev coefficient has weight 1, so `chebyshev c` is `c₀ + c₁ T₁ + …`.  The users that the request names, such as Chebyshev ephemeris segments, store their coefficients with this weight, and the proof is indifferent to the choice: with weight 1 the final step is `x b₁ - b₂ + c₀`, and with weight 1/2 it would be `(b₀ - b₂) / 2`.  [The review](review.md) records the independent reviews of the main statements and the changes that they caused.

## The program

[The program](Program.lean) takes an array of coefficients with the coefficient of `xⁱ` at index `i`, and the empty array is the zero polynomial.  `horner` sets `p ← aₙ` and then `p ← x·p + aᵢ` for `i` from `n - 1` down to 0, TAOCP §4.6.4's rule with one rounded product and one rounded sum per step.  `hornerDeriv` runs the paired recurrence on the pair `(p, d)` from `(aₙ, 0)`: `d ← x·d + p` with the `p` of the previous step, then `p ← x·p + aᵢ`, so its first component is `horner a x` bit for bit (`hornerDeriv_fst`).  `hornerI` and `hornerDerivI` run the same recurrences with the interval library's `add`, `mul`, and `point`, after a test that `X` is accepted, so that a rejected `X` gives a rejected result also for a constant polynomial.

`centered` evaluates `p(c) + p'(X)·(X - c)` with the point `c = center X`, the rounded midpoint `0.5·lo + 0.5·hi` moved into `[lo, hi]` with `fmax` and `fmin`, so that `c` lies in `X` whatever the rounding.  It evaluates `p(c)` with `hornerI` on the point interval of `c`, and `p'(X)` as the second interval of `hornerDerivI`.  `clenshaw` computes `t = x + x` once, runs `bₖ ← t·bₖ₊₁ - bₖ₊₂ + cₖ` for `k` from `n` down to 1 from `bₙ₊₁ = bₙ₊₂ = 0`, and returns `x·b₁ - b₂ + c₀`.  No function allocates: every generated allocation bound is 0.

`compHorner` keeps the Horner value `s` and a correction `c` from `s = aₙ` and `c = 0`.  Each step takes `(p, π) = TwoProduct(x, s)` and `(s, σ) = TwoSum(p, aᵢ)` with the error-free family's `twoProduct` and `twoSum`, and `c ← x·c + (π + σ)`, so that `c` is Horner's rule on the rounded coefficients `π + σ`, evaluated in the same loop.  The result is the rounded sum `s + c`.  The first component of `twoProduct x s` is the float `x·s` and that of the TwoSum is `x·s + aᵢ`, so `s` is bit for bit the state of `horner`.  Each step takes 26 operations: 17 of Dekker's product, whose first is the value's product, 6 of TwoSum, whose first is the value's sum, and 3 of the correction.

## Theorems

| Theorem | File | Statement |
|---|---|---|
| `horner_master` | [`Master.lean`](Master.lean) | A finite result of `horner` lies within `γ_{2n} Σᵢ \|aᵢ\| \|x\|ⁱ + (1 + γ_{2n}) η Σ_{j<n} \|x\|ʲ` of `p(x)`, and the result is finite for finite inputs with `(1 + γ_{2n}) (Σᵢ \|aᵢ\| wⁱ + η Σ_{j<n} wʲ) < 2^1024 - 2^970`, `w = max(1, \|x\|)`. |
| `hornerDeriv_master` | [`Master.lean`](Master.lean) | The value as in `horner_master`; a finite derivative lies within `γ_{2n-1} Σᵢ i \|aᵢ\| \|x\|^(i-1) + (1 + γ_{2n}) η Σ_{j<n} (j + 2) \|x\|ʲ` of `p'(x)`; both are finite under the condition with `Σᵢ (i + 1) \|aᵢ\| wⁱ` and `Σ_{j<n} (j + 2) wʲ`. |
| `hornerI_master` | [`Master.lean`](Master.lean) | An accepted result has an accepted `X`, finite coefficients, and contains `p(t)` for every `t` in `X`; the result is accepted for an accepted `X` with finite ends and finite coefficients with `(1 + 2^-51)^(2n) Σᵢ (\|aᵢ\| + 2^-1072) wⁱ ≤ 2^899`, `w = max(1, \|lo\|, \|hi\|)`. |
| `hornerDerivI_master` | [`Master.lean`](Master.lean) | The value interval as in `hornerI_master`; an accepted derivative interval has an accepted `X`, finite `a₁, …, aₙ`, and contains `p'(t)` for every `t` in `X`; both are accepted under `2 (1 + 2^-51)^(2n) Σᵢ (i + 1)(\|aᵢ\| + 2^-1072) wⁱ ≤ 2^898`. |
| `centered_master` | [`Master.lean`](Master.lean) | As `hornerI_master` for the centered form; acceptance needs also `lo ≤ hi`, `w ≤ 2^890`, and `(1 + 2^-51)^(2n) w Σᵢ (i + 1)(\|aᵢ\| + 2^-1072) wⁱ ≤ 2^890`. |
| `clenshaw_master` | [`Master.lean`](Master.lean) | For `\|x\| ≤ 1` and `n ≤ 2^20`, a finite result lies within `(6n² + 3) u Σₖ \|cₖ\| + 2(n + 1) η` of `Σₖ cₖ Tₖ(x)`, and the result is finite for finite inputs with `(n + 1) Σₖ \|cₖ\| ≤ 2^1020`. |
| `horner_error`, `horner_finite`, `hornerDeriv_error`, `hornerDeriv_finite` | [`HornerProof.lean`](HornerProof.lean) | The same bounds for the Lean functions, for arrays of fewer than `2^64` elements with `2n·u < 1`. |
| `hstate_cases`, `pderiv_cases` | [`HornerProof.lean`](HornerProof.lean) | After `k` steps a state is not finite, or it is finite and within `((1 + u)^(2k) - 1) Σ \|c\| \|x\|ʲ + under` of the exact partial sum, and the derivative within `((1 + u)^(2k-1) - 1)` times the derivative's sum plus `gunder`. |
| `hornerI_encloses`, `hornerDerivI_encloses`, `centered_encloses` | [`IntervalProof.lean`](IntervalProof.lean) | The enclosures, with `Interval.Encloses`, for every real point that `X` encloses. |
| `hornerI_accepts`, `hornerDerivI_accepts`, `centered_accepts` | [`IntervalAccept.lean`](IntervalAccept.lean) | The acceptance of the interval forms under the conditions of the master theorems. |
| `clenshaw_error_states` | [`ClenshawProof.lean`](ClenshawProof.lean) | For `\|x\| ≤ 1`, a finite result lies within the sum over the steps of `((1+u)⁴ - 1) 2\|x\| \|b̂ₖ₊₁\| + ((1+u)² - 1) \|b̂ₖ₊₂\| + u \|cₖ\| + (1+u)² η`, by the computed states `b̂`, plus the bound of the final combination. |
| `clenshaw_error`, `clenshaw_finite` | [`ClenshawProof.lean`](ClenshawProof.lean) | The bound by `Σₖ \|cₖ\|` and the finiteness of `clenshaw_master` for the Lean function. |
| `clenshaw_identity`, `rstate_Q`, `rstate_final`, `rstate_bound` | [`ClenshawSeq.lean`](ClenshawSeq.lean) | `x b₁ - b₂ + c₀ = Σₖ cₖ Tₖ(x)` for the exact states, and for `\|x\| ≤ 1` the bounds of the recurrence `b ← 2x b₁ - b₂ + d` by its inputs. |
| `compHorner_master` | [`Master.lean`](Master.lean) | For finite coefficients and a finite `x` with `\|x\| ≤ 2^996` and `(1 + γ_{2n})(Σᵢ \|aᵢ\| wⁱ + η Σ_{j<n} wʲ) ≤ 2^996`, `w = max(1, \|x\|)`, the result is finite and lies within `u \|p(x)\| + γ_{2n}² Σᵢ \|aᵢ\| \|x\|ⁱ + (1 + γ_{2n}) 2^-1071 Σ_{j<n} \|x\|ʲ` of `p(x)`. |
| `compHorner_error` | [`CompHornerProof.lean`](CompHornerProof.lean) | The same for the Lean function, with `4n·u ≤ 1`. |
| `hseq_split`, `cM_le`, `CompCond.corr`, `comp_final` | [`CompHornerProof.lean`](CompHornerProof.lean) | The exact partial sum is the computed value plus the corrections' value less the products' deviations; the corrections' magnitudes telescope to `((1 + u)^(2k) - 1)` times the magnitude sum; the computed correction lies within the Horner bound of its exact value; and the final arithmetic over the reals. |
| `polynomial_file`, `polynomial_file_decode` | [`File.lean`](File.lean) | `build/verified/polynomial.wasm` holds the encoding of `compiled.module` and decodes to the module of `compiled.bytes`. |

Here `γ_k = k u / (1 - k u)` with `u = 2^-53` (`gamma` and `unit` of the specification), `η = 2^-1075` (`eta`), and `n + 1` is the number of coefficients (`degree`).  An array in the module's memory has fewer than `2^29` elements, which gives `2n·u < 1` for every call, so the master theorems have no hypothesis on the degree of a Horner polynomial.  The axiom reports of the master theorems and the file theorems name only `propext`, `Classical.choice`, and `Quot.sound`.

## The proofs

[The rounding lemmas](Rounding.lean) state that a sum or a product of finite words at or above `2^1024 - 2^970`, the midpoint between the largest double and `2^1024`, rounds to an infinity (`add_overflow`, from `F64Saturate.round_overflow`, and `mul_overflow`), and that an operation with an infinite or NaN operand returns an infinity or a NaN.  A finite result of a chain of operations therefore has finite intermediate results whose exact values lie below the threshold, where `F64TopPack.add_real_relative_top` and `F64TopMul.mul_real_top` give the relative error.  Each Horner step is one application of `fma_step`, which takes errors of the form `(ρ - 1) M + γ` with `ρ = (1 + u)ᵏ`, and the loop invariant is that a state is not finite or is finite with the error of `k` steps.  The bound therefore needs no hypothesis on the inputs, and `SumError.gamma_le` turns `(1 + u)^(2n) - 1` into `γ_{2n}` at the end.

The derivative's state starts at 0, so the first step adds `aₙ` to a zero product and the relative part of the derivative's error carries one rounding less than the value's: `(1 + u)^(2n-1) - 1 ≤ γ_{2n-1}`.  The interval proofs apply `Interval.encloses_add` and `encloses_mul` at each step, and the centered form adds the mean value theorem (`poly_mvt`, from `exists_deriv_eq_slope`) at a point between `c` and `x`, which lies in `X`.  The acceptance proofs bound each outward step by `|w| 2^-52 + 2^-1074` from the gaps of `F64Adjacent` (`nextUp_dist`, `nextDown_dist`), so each operation of the interval library multiplies a bound on the ends by at most `ρ = (1 + 2^-53)(1 + 2^-52)` and adds at most `2^-1073`, which the raised coefficients `|aᵢ| + 2^-1072` absorb.

Clenshaw's analysis needs no Chebyshev polynomials of the second kind.  For `|x| ≤ 1` the recurrence `b ← 2x b₁ - b₂ + d` keeps the quadratic form `Q(b₁, b₂) = b₁² - 2x b₁ b₂ + b₂²` at most `(Σ|d|)²`, since a step adds `2d (x b₁ - b₂) + d²` and `(x b₁ - b₂)² ≤ Q`.  The form bounds the last combination `x b₁ - b₂`, so the computed states, which are the exact recurrence on the inputs `cₖ + εₖ` with the local errors `εₖ`, give a final error of at most `Σ|εₖ|` plus the rounding of the final combination.  The form also bounds `|b₁| - |b₂|`, so the states grow at most linearly, `|b̂ₖ| ≤ m (Σ|c| + Σ|ε|)` after `m` steps, and a fixed point `E* = (1 + 2λ)((λ + u) Σ|c| + n (1 + u)² η)` of the bound on `Σ|ε|`, with `λ = (2((1+u)⁴ - 1) + (1+u)² - 1) n(n-1)/2`, closes the circle for `λ ≤ 1/2`.

Compensated Horner's proof rests on the error-free family's theorems.  `TwoSumProof.twoSum_eft_of_lt` makes each TwoSum exact, `s' + σ = p + aᵢ`, for a finite sum and `|p| < maxFinite`, and `TwoProductErrProof.twoProduct_err` places `p + π` within `2^-1073` of `x·s` under the splittings' overflow conditions alone, without Dekker's exponent condition.  The exact partial sums are therefore `sₖ + E_k - D_k` (`hseq_split`), where `E` is the Horner value of the corrections `qₖ = πₖ + σₖ` and `D` that of the products' deviations, each at most `2^-1073`.  The computed correction is Horner's rule on the rounded `fl(πₖ + σₖ)`, and `fma_step` bounds its distance from `E` as in stage 1 (`CompCond.corr`).  Since `πₖ` is the rounding error of `x·sₖ` and `σₖ` that of `x·sₖ + aᵢ`, `|qₖ| ≤ u(2 + u)|x||sₖ| + u|aᵢ|` plus underflow terms, and with `u(2 + u)(1 + u)^(2k) = (1 + u)^(2k+2) - (1 + u)^(2k)` the corrections' magnitudes telescope to `((1 + u)^(2n) - 1) Σᵢ |aᵢ| |x|ⁱ` (`cM_le`).  `Dot2Proof.one_add_gamma'` of the error-free family gives `(1 + u)((1 + u)^(2n) - 1) ≤ γ_{2n}`, which turns the product of the two factors and the final rounding into `γ_{2n}²`.

## Bounds against the references

The bound of `horner_master` is Higham's bound of §5.1 for Horner's method, `γ_{2n} Σᵢ |aᵢ| |x|ⁱ`, with the term `(1 + γ_{2n}) η Σ_{j<n} |x|ʲ` for products below the normal range.  That term counts one `η` for each product, carried through the later multiplications by `|x|` and the later roundings by `1 + u`, which is the accounting of `LeanExe/ProofKit/F64Horner.lean`, whose `hornerErr` adds `multiplicationUnderflowEpsilon` at each step and multiplies the error so far by `max |x|`.  The derivative's bound has the same form with `|aᵢ|` weighted by `i` and the factor `γ_{2n-1}`, and its underflow term weights `|x|ʲ` by `j + 2`, since each step of the derivative also takes the value's underflow error.  Higham's chapter also treats the derivatives that the paired recurrence computes; as recalled here, without the book at hand, its bound for the computed derivative is `γ_{2n}` times the derivative of the polynomial of the magnitudes at `|x|`, which the relative part of the bound proved here does not exceed.

The checks measure how close the bounds are: over 1,425 Horner cases, among them random polynomials of degrees 0 to 64, the expanded `(x - 1)ⁿ` at points within `2^-40` of its root, and points of subnormal and large magnitude, the largest error was 0.62 of the value's bound and 0.53 of the derivative's.  Over 182 Clenshaw cases the largest error was 0.053 of the bound, since `K(n) = 6n² + 3` covers states that grow linearly in the number of steps, as they do for coefficients of one sign at `x = 1`, and the states of the cases stay smaller.  The first-order part of `K(n)` is `5n² + 2`; one factor of `5n²` comes from treating `t = x + x` as a rounded value, since the development has no lemma for exact doubling of subnormal and small normal words.

The bound of `compHorner_master` has the form that the request gives for the theorem of Graillat, Langlois, and Louvet, `u |p(x)| + γ_{2n}² Σᵢ |aᵢ| |x|ⁱ`, with the term `(1 + γ_{2n}) 2^-1071 Σ_{j<n} |x|ʲ` for the steps below the normal range; the theorem proved here was not compared with the paper.  The term collects Dekker's deviation of at most `2^-1073` at each step, which vanishes when the exponents of `x` and `sₖ` sum to at least `-970`, and the products' errors of at most `η = 2^-1075` in the value and in the correction, each carried through the later multiplications by `|x|`.  The statement review counted about `5η(1 + γ_{2n})` per power of `|x|` where the theorem has `16η(1 + γ_{2n})`.  The check measured the accuracy on the expanded `(x - 1)ⁿ` and `(x - 2)ⁿ` for `n` from 3 to 42 at points near the root, by the condition number `Σᵢ |aᵢ| |x|ⁱ / |p(x)|`; the table gives the median relative errors, with 1 for an error of at least `|p(x)|`.

| Condition number | Horner's rule | Compensated Horner |
|---|---|---|
| 1 to 10⁴ | 2.1e-14 | 4.3e-17 |
| 10⁴ to 10⁸ | 2.3e-12 | 3.1e-17 |
| 10⁸ to 10¹² | 1.3e-7 | 4.5e-17 |
| 10¹² to 10¹⁶ | 1.7e-3 | 3.4e-17 |
| 10¹⁶ to 10²⁰ | 1 | 9.3e-16 |
| 10²⁰ to 10²⁴ | 1 | 5.0e-12 |
| 10²⁴ to 10²⁸ | 1 | 4.3e-8 |
| 10²⁸ to 10³² | 1 | 2.5e-4 |
| above 10³² | 1 | 1 |

Compensated Horner keeps the accuracy of a rounding, below `u/2` in the median, up to condition numbers near `1/u`, where Horner's rule has lost every digit, and its error then grows with the condition number times `u²`, the accuracy of Horner's rule in twice the working precision followed by one rounding.  Over 2,569 cases the largest error was 0.94 of the bound of `compHorner_master`.

## Hypotheses that the references do not state

| Hypothesis | Where | Reason |
|---|---|---|
| The result is finite | Every error bound | The proofs need no step to overflow, and for finite inputs a finite result holds exactly when no step overflows; infinite and NaN inputs give a nonfinite result, so the bounds need no hypothesis on the inputs. |
| `(1 + γ_{2n})(Σ\|aᵢ\| wⁱ + η Σ wʲ) < 2^1024 - 2^970` and its variants | Finiteness of `horner` and `hornerDeriv` | A sufficient condition for the absence of overflow, from a priori bounds on the states; with `a = [2^1023, -2^1023]` and `x = 1` the result 0 is finite although the condition fails. |
| `n ≤ 2^20` | `clenshaw_master` | Keeps `λ ≤ 2^-10`, which the fixed point and the constant `6n² + 3` need. |
| `(n + 1) Σ\|cₖ\| ≤ 2^1020` | Finiteness of `clenshaw` | A sufficient condition; with `c = [2^1020, 2^1020]` and `x = 0` nothing overflows although it fails. |
| The magnitude conditions with `2^-1072` and the thresholds `2^899`, `2^898`, `2^890` | Acceptance of the interval forms | Sufficient conditions under which no outward step leaves the range in which `F64Exact.exponent_le_of_value` bounds the exponent field, with factors that absorb the outward steps. |
| `\|x\| ≤ 2^996` | `compHorner_master` | Dekker's product splits `x`, which needs `(2^27 + 1)\|x\|` below the overflow threshold.  A simplified form: it also excludes `x` between `2^996` and about `2^997`, and constant polynomials at large `x`, which perform no product. |
| `(1 + γ_{2n})(Σ\|aᵢ\| wⁱ + η Σ wʲ) ≤ 2^996` | `compHorner_master` | Bounds every state that Dekker's product splits, and every product, below `2^996`; a simplified form that also excludes a constant term or a final sum between `2^996` and the overflow threshold, which the program computes correctly. |
| `4n·u ≤ 1` | `compHorner_error` | Keeps `γ_{2n} ≤ 1` in the arithmetic of the underflow terms; arrays in memory have fewer than `2^29` elements, so `compHorner_master` has no such hypothesis. |
| `lo ≤ hi` | Acceptance of `centered` | The point `c` lies between the ends only for an ordered interval; the enclosure theorem needs no such hypothesis, since an unordered interval contains no real. |

## Widths of the interval forms

The interval theorems state inclusion and acceptance and bound no width.  `make polynomial` compares the widths of `hornerI` and `centered` with the width of the range of the polynomial on the interval, which it computes from the values at the ends and at the real critical points that Sturm sequences isolate.  The table gives the medians of the ratio of each form's width to the range's width, over random polynomials of degrees 1 to 12 with coefficients below 4 in magnitude on intervals centered in `[-1.5, 1.5]`, and over `(x - 1)ⁿ` for `n` of 3, 5, and 8 on intervals that hold the root 1.

| Operand width | Random, `hornerI` | Random, `centered` | `(x - 1)ⁿ`, `hornerI` | `(x - 1)ⁿ`, `centered` |
|---|---|---|---|---|
| `2^-40` | 1.0015 | 1.0010 | 1.7e50 | 1.2e47 |
| `2^-20` | 1.0000 | 1.0000 | 1.4e26 | 1.7e20 |
| `2^-10` | 1.036 | 1.0017 | 1.3e14 | 1.6e11 |
| `2^-4` | 1.094 | 1.084 | 7.8e6 | 6.2e5 |
| `1/4` | 1.034 | 1.62 | 3.4e4 | 1.0e4 |
| `1` | 1.33 | 3.56 | 227 | 246 |

The centered form is the narrower one for operand widths up to `2^-4`, and the wider one at `1/4` and 1, where the interval `p'(X)` overestimates the range of the derivative and multiplies the width of `X - c`.  Near a multiple root the range is of the order of the operand's width to the power `n`, far below the width that rounding adds, and the centered form is narrower by factors of 10 to 10⁶ up to widths of `1/4`.

## Limits

The enclosure theorems bound no width and do not name the form that a function computes, so the statement of `centered` holds also for interval Horner and for an accepted `[-MAX, MAX]`; the width comparison above rests on the tests alone.  The status rules are stated in one direction exactly and in the other by sufficient conditions: a rejected `X` or a nonfinite coefficient gives a rejected result, and the acceptance conditions lie far below the overflow threshold, so a result may be rejected on inputs whose evaluation would not overflow, such as `a = [2^950]` on `[0, 1]`.  An accepted `X` with an infinite end or with `lo > hi` contains no real number, and the theorems then state nothing about the result, as for the interval library's own operations on such records.

The scalar theorems state nothing about a nonfinite result beyond its being nonfinite, and their finiteness conditions are sufficient only: `horner` on `a = [0, 2^1023, 2^1023]` at `x = -1` computes 0, although the condition fails.  For `|x| > 1` or a degree above `2^20`, `clenshaw_master` states only that the call returns without a trap, and `compHorner_master` states the same outside its hypotheses.  The bound of compensated Horner constrains the result only below condition numbers of about `1/u²`: on the expanded `(x - 1)⁸` at `1 + 2^-20`, `p(x) = 2^-160` and the bound is about `2^-90`, so it accepts the result 0 of Horner's rule as well.  The bound on the derivative is compared with Higham's from recollection, as the references below state.

## Building, running, and testing

```sh
lake build Library.Numerics.Polynomial.Master
make file-polynomial cases-polynomial polynomial
make native-verified-polynomial
```

`make cases-polynomial` runs in Wasmtime the 1,752 cases of [the case inputs](../../../tests/TestSupport/Modules/Polynomial.lean), whose results native Lean computes: empty and constant arrays, the expanded `(x - 1)ⁿ`, arbitrary coefficients up to degree 20, coefficients near the ends of the binary64 range, infinite and NaN coefficients and arguments, intervals that are rejected, unordered, or hold a NaN end, and Chebyshev series that decay and that do not, at points in and outside `[-1, 1]`.  `make native-verified-polynomial` runs the same cases on the module's translation to C, compiled with CompCert 3.18.  `make polynomial` runs [the exact check](../../../tests/polynomial/check.py) with Python's `fractions`: it compares every result with the exact rational value, checks each proved bound, compensated Horner's also at 1,144 points near the multiple roots of the expanded `(x - 1)ⁿ` and `(x - 2)ⁿ`, and the finiteness of every result whose theorem's condition holds, requires every interval case, whose inputs meet the acceptance conditions, to be accepted and to contain the range, and prints the ratios above.

## References

- Donald E. Knuth, The Art of Computer Programming, Volume 2: Seminumerical Algorithms, third edition, Addison-Wesley, 1997, §4.6.4
- Nicholas J. Higham, Accuracy and Stability of Numerical Algorithms, second edition, SIAM, 2002, §5.1, [DOI 10.1137/1.9780898718027](https://doi.org/10.1137/1.9780898718027)
- S. Graillat, Ph. Langlois, N. Louvet, Algorithms for accurate, validated and fast polynomial evaluation, Japan Journal of Industrial and Applied Mathematics 26(2–3):191–214, 2009, [DOI 10.1007/BF03186531](https://doi.org/10.1007/BF03186531)
- C. W. Clenshaw, A note on the summation of Chebyshev series, Mathematical Tables and Other Aids to Computation 9(51):118–120, 1955, [DOI 10.1090/S0025-5718-1955-0071856-0](https://doi.org/10.1090/S0025-5718-1955-0071856-0)

This development did not consult the books or papers.  The forms of Higham's bound and of Clenshaw's recurrence follow the request's statement of them, and the comparison with Higham's bound for the derivative rests on recollection that no one has checked against the book.  The statement of `compHorner_master` follows the request's statement of the bound of Graillat, Langlois, and Louvet, and it was not compared with the paper.
