# Hydraulic pump leak diagnosis

One pump runs through repeated load cycles. Give the command the low-flow, slow-pressure-rise, and abnormal-motor-power flags for each cycle, in that order. It writes the probability of an internal leak after **all cycles so far**, to four decimal places.

```sh
make pump-build
.lake/build/bin/pump-posterior < Demos/Pump/example.csv
```

| Input line | Output line |
|---|---|
| `1,0,0` | `0.1818` |
| `1,1,1` | `0.7273` |
| `0,0,0` | `0.4000` |

Input is headerless CSV. Each field is exactly `0` or `1`. LF, CRLF, and a final line without a newline are accepted. Each answer is flushed immediately. At the first invalid line the command reports its line number on stderr and exits with status 2, preserving earlier output.

## Model

The illustrative prior probability of leakage is 0.10. Each column below gives a joint sensor pattern's likelihood in hundredths. The state stays fixed for one run, and cycles are conditionally independent given that state. The joint table allows dependence among the three sensors in a cycle.

| Condition | 000 | 001 | 010 | 011 | 100 | 101 | 110 | 111 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Healthy | 60 | 9 | 8 | 2 | 10 | 4 | 4 | 3 |
| Leaking | 15 | 5 | 4 | 4 | 20 | 8 | 8 | 36 |

The program keeps eight counters. For pattern counts $n_i$ and table entries $L_i,H_i$, it computes an outward-rounded binary64 interval for

$$
z = \log(1/9) + \sum_{i=0}^7 n_i\log(L_i/H_i).
$$

It converts the log odds to a probability using the logistic function. When the upper score bound is negative it uses $e^z/(1+e^z)$. Otherwise it uses $1/(1+e^{-z})$. If both endpoints round to the same four-place decimal, it prints that decimal. Otherwise it resolves the answer from the counts using exact rational odds, rounding ties upward. A rejected interval or a count above the exact integer range used for conversion also takes this exact path.

Twenty `1,1,1` cycles followed by thirty-six `0,0,0` cycles end at `0.0827`. During the run the display reaches `1.0000`. The counters still retain the evidence needed for the estimate to fall again.

## Proofs and replay

| Theorem | Statement |
|---|---|
| `posterior_conditional` | Under the prior and per-condition likelihoods above, the exact reference equals mathlib's conditional probability of leakage given the observed prefix. |
| `posterior_sound` | An accepted binary64 interval contains the exact posterior for every histogram whose counts are at most $2^{53}$. |
| `digits_correct`, `step_correct` | The selected decimal digits, including a tie or fallback, agree with exact rounding. Each recognized line emits the result for the updated histogram. |
| `digits_conditional` | After any prefix, the output digits equal the rounded conditional probability in mathlib. |
| `posterior_perm` | Permuting rows gives identical final binary64 intervals. |
| `compiled.posterior.implements` | The verified WebAssembly export computes the binary64 kernel on its count array under LeanExe's calling convention. |

The CSV command uses native Lean for stdin and stdout. The proofs cover the line transition and the numerical kernel. The tests exercise the operating-system streams, including output before EOF.

```sh
make pump-build pump
```

`make pump` runs the sample, `tests/pump/check.py` on the command, and `tests/pump/wasm.mjs` on the WebAssembly module that `tools/Emit.lean` writes to `build/pump/pump.wasm`. The native replay checks each prefix against independent rational arithmetic. The WebAssembly replay checks the actual enclosure against exact fractions, including $5/32=0.15625$, where the endpoints select different rounded decimals and the exact answer is `0.1563`.

## Exact integers

A processor without floating point computes the same digits with integers.  For the counts $n_i$ and the table's entries, $A = \prod_i L_i^{n_i}$ and $B = \prod_i H_i^{n_i}$, the posterior is $A/(A + 9B)$, and its four-place rounding with ties upward is $\lfloor (20000A + D)/(2D) \rfloor$ for $D = A + 9B$.  A line multiplies $A$ by the observed pattern's entry $L_r$ and $B$ by its $H_r$.  After $n$ lines every operand of that quotient lies below $2^{6n+15}$, since $L_i \le 36$ and $H_i \le 60$, so it has at most $\lfloor (6n + 46)/32 \rfloor$ limbs of 32 bits.

Every entry of the table factors over 2, 3, and 5, so $A = 2^{a_2} 3^{a_3} 5^{a_5}$ and $B = 2^{b_2} 3^{b_3} 5^{b_5}$ with exponents that are sums of the counts.  The step functions of [`Step.lean`](Step.lean) keep the eight counts in two words of 16-bit fields, recompute $A$ and $B$ from them at each line's end with the bignum library (`smooth`, from `natPow`), and give the output line of the digits, or an error line for an invalid line or a line past a bound (`lineDone`).  The ESP32-C3 program of `tests/TestSupport/RV32/Pump.lean` runs them through the RV32IM back end; [the RV32IM document](../../docs/rv32-bare-metal.md#the-pumps-posterior) describes it.

| Theorem | Statement |
|---|---|
| [`roundedNat_eq`](Exact.lean) | $\lfloor (20000A + D)/(2D) \rfloor$ equals `round4 (exactPosterior h)`, the number that `digits_correct` and `digits_conditional` describe. |
| [`leakProduct_observe`, `healthyProduct_observe`](Exact.lean) | A line multiplies $A$ by $L_r$ and $B$ by $H_r$. |
| [`limbDigits_eq`, `limbDigits_histogram`](Exact.lean) | The bignum library's `natAdd`, `natMul`, and `natDivMod` compute the quotient from the limbs of $A$ and $B$, and for fewer than $2^{31}$ lines it equals `digits h`. |
| [`operands_lt`, `limbs_le`](Exact.lean) | After $n$ lines every operand lies below $2^{6n+15}$ and has at most $\lfloor (6n+46)/32 \rfloor$ limbs. |
| [`lineEnd_fold`](Lines.lean) | A reader whose state is one word, fed a line's bytes one at a time, gives the line's pattern in the byte grammar `linePattern`. |
| [`linePattern_cr`, `linePattern_plain`](Lines.lean) | The byte grammar is the command's: a line's pattern is `readPattern` of its text, with one CR before the LF dropped. |
| [`natPow_eq`, `smooth_eq`](StepProof.lean) | `natPow` gives the limbs of $b^e$ and `smooth` those of $2^x 3^y 5^z$ when they have fewer than $2^{32}$ limbs. |
| [`leakProduct_smooth`, `healthyProduct_smooth`](StepProof.lean) | $A = 2^{a_2} 3^{a_3} 5^{a_5}$ and $B = 2^{b_2} 3^{b_3} 5^{b_5}$. |
| [`countDigits_eq`](StepProof.lean) | On the counts of a histogram of fewer than 65,536 lines, packed in two words, `countDigits` is `digits h`. |
| [`lineDone_line`, `lineDone_invalid`, `lineDone_bound`](StepProof.lean) | At a line's LF, with the reader's state after the line's bytes, `lineDone` counts a line of the grammar below the bound and gives the output line of `digits` of the new histogram, and gives the error line with the line's number otherwise. |
| [`outByte_result`](StepProof.lean) | The bytes of a result's output line are `decimalWords` of the digits and LF. |
| [`windowDigits_eq`](WindowProof.lean) | Over a ring of the patterns `ps`, the fixed-width computation of `Window.lean` gives `digits` of the histogram of the last 32 patterns, with `quot14_eq` for the division and `ringOf_push` for the ring after each pattern. |
| [`windowDigits_conditional`](WindowProof.lean) | The same number is the rounded conditional probability of a leak given those 32 observations, through `digits_conditional`. |
