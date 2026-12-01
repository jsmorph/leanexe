# Hydraulic pump leak diagnosis

One pump runs through repeated load cycles. Give the command the low-flow, slow-pressure-rise, and abnormal-motor-power flags for each cycle, in that order. It writes the probability of an internal leak after **all cycles so far**, to four decimal places.

```sh
tools/leanrun --timeout 30m lake build pump-posterior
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
tools/leanrun --timeout 90m lake build Demos.Pump.Soundness Demos.Pump.Compiled pump-posterior
uv run tests/pump/check.py .lake/build/bin/pump-posterior
mkdir -p build/verified
tools/leanrun --timeout 10m lake env lean --run tools/Emit.lean \
  Demos.Pump.Compiled Demos.Pump.compiled.module build/verified/pump.wasm
node tests/pump/wasm.mjs build/verified/pump.wasm
```

The native replay checks each prefix against independent rational arithmetic. The WebAssembly replay checks the actual enclosure against exact fractions, including $5/32=0.15625$, where the endpoints select different rounded decimals and the exact answer is `0.1563`.
