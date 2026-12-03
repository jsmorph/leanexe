# hypot

[The implementation](Program.lean) exports `hypot x y`, `√(x² + y²)` without spurious overflow or underflow, by Borges's corrected algorithm [3].  The result is a single value with a proved error bound: within one representable step of the nearest-even rounding of `Real.sqrt (x² + y²)`, `F64SignedRounding.WithinSteps 1`, for all finite `x` and `y`, with no hypothesis on their size.  The special values follow C17 Annex F (F.10.4.3) [2].  Every theorem below reports no axioms other than `propext`, `Classical.choice`, and `Quot.sound`.

[The request](request.txt) states what the family provides.  [The review](review.md) records an independent comparison of the statements with the request: the wrong programs that the statements still admit, the changes that it led to, and the choices that the specification documents where C leaves a value open.  The statements and the theorems below are those after the changes.

## Specification

[The specification](Spec.lean) defines `Spec.Hypot x y r`: within one step of the rounding of `Real.sqrt (value x ^ 2 + value y ^ 2)` for finite operands, `+∞` when an operand is infinite, even with a NaN other operand, the canonical NaN when an operand is a NaN and neither is infinite, and the bits of `|x|` when `y` is a zero, or of `|y|` when `x` is a zero.  IEEE 754-2019 lists `hypot` among the recommended operations of clause 9.2, which a conforming implementation rounds correctly [1]; the one-step bound is weaker than correct rounding.  The dialect has no floating-point flags, so the program raises no exceptions, and the theorems say nothing about them.

| Operands | Result | Source |
|---|---|---|
| finite `x`, `y` | within one step of `√(x² + y²)` rounded | C17 7.12.7.3 |
| `±∞` and any other operand, NaN included | `+∞` | C17 F.10.4.3 |
| NaN and a non-infinite operand | canonical NaN | C17 F.10.4.3 |
| `x` and `±0` | `|x|` | C17 F.10.4.3 |

C17 F.10.4.3 also makes `hypot (x, y)`, `hypot (y, x)`, and `hypot (x, -y)` equivalent.  `Spec.Hypot` states one call, so the theorems `HypotTheorem.hypot_comm` and `HypotTheorem.hypot_neg` state the equivalence as equations of the Lean function, which the module computes by its execution theorem.

## Algorithm

With `a ≥ b` the magnitudes of the operands, the program returns `a` when `2 ^ 27 b ≤ a`, since then `a ≤ √(a² + b²) ≤ a (1 + 2 ^ -55)`.  Otherwise it scales `a` and `b` by `2 ^ -600` when `a > 2 ^ 499` and by `2 ^ 600` when `b < 2 ^ -500`, which is exact and leaves `2 ^ -500 ≤ b ≤ a ≤ 2 ^ 499`, so that no square and no error of a square overflows or underflows.  It computes `h = √(fma(a, a, b · b))`, the residual `h² - a² - b²` as `fma(-b, b, h · h - a · a) + fma(h, h, -(h · h)) - fma(a, a, -(a · a))`, and one Newton step `h - r / (2 h)`, Borges's corrected algorithm with a fused multiply-add [3], and scales the result back.  Borges reports the corrected algorithm correctly rounded on all his test cases; the proof gives one step.

WebAssembly has no scalar fused multiply-add, and the error-free products of the ErrorFree family (Dekker's TwoProduct) are not in this repository, so the program calls the library's software fused multiply-add, [`Fma.fma`](../../Arithmetic/Fma/README.md), which rounds once and whose correctness `FmaTheorem.fma_toBits` proves.  The proof takes the nearest property of `fma` from `FmaSpecTheorem.fma_nearest`.

## Implementation

The program is the repository's own, in the verified compiler's dialect.  The module's functions are `alloc` (0), `release` (1), the 128-bit helpers, `roundPack`, `fmaBits`, and `fma` of the Fma family (2 to 15), `hypotCore` (16), and the export `hypot` (17).  The module has no tables.  The scaling constants are written as `Float.ofBits` of their words, and the tests on the scaled values compare words, as Bool values, which the dialect requires of a `let`.

## Theorems

| Theorem | Statement |
|---|---|
| `HypotTheorem.hypot_finite` | For finite `x` and `y`, `WithinSteps 1 (Real.sqrt (value x ^ 2 + value y ^ 2)) (hypot x y).toBits`. |
| `HypotTheorem.hypot_spec` | `Spec.Hypot x y (hypot x y)` for every pair of `Float`s. |
| `HypotTheorem.hypot_comm`, `hypot_neg` | `hypot y x = hypot x y` and `hypot x (-y) = hypot x y` for all `Float`s. |
| `HypotCore.core_bound` | On `2 ^ -500 ≤ b ≤ a ≤ 2 ^ 499`, the corrected root before its last rounding lies within `0.27 · 2 ^ -53 · √(a² + b²)`. |
| `hypot_master` | The export, called from a ready store on any pair, returns without a trap a result that meets `Spec.Hypot` (`Verified.Master`). |
| `File.hypot_file`, `hypot_file_decode` | `build/verified/hypot.wasm` holds `encode compiled.module` and decodes to it; the proof names the master theorem. |

## Proof

| Module | Content |
|---|---|
| `HypotCore` | Rounding rules for each operation, including `rfma` from the fused multiply-add's nearest property, and `core_bound`. |
| `HypotScale` | The constants, the exact scalings by powers of two (`mul_pow2`), and `hypotCore` in its three cases. |
| `HypotTheorem` | The shortcut (`shortcut_spec`), the core range (`case_mid`), the large and small ranges (`case_big`, `case_small`), the special values, `hypot_finite`, and `hypot_spec`. |
| `Master`, `File` | The master theorem and the file theorems. |

The relative error `1.28 · 2 ^ -53` of the result before the scaling back gives one step through `F64RelativeSteps.within_steps_relative` from `17/16 · 2 ^ -1022` on.  A result that overflows is positive infinity, one step above the largest finite double, which the exact value reaches only from `2 ^ 1024 (1 - 1.28 · 2 ^ -53)` on, by `F64FullStep.one_step_binades`.  A subnormal result lies within `1.2 · 2 ^ -1074` of the exact value, by the subnormal rounding of `F64MulBounds.mul_real_adaptive`, and `within_steps_low` gives one step.

## Tests

`make emit-hypot file-hypot cases-hypot native-verified-hypot` writes the module, checks the file theorems, and runs 300 cases of [the case generator](../../../../tests/TestSupport/Numerics/Float64Cases.lean) in Wasmtime and in the C form: the special values, signed zeros, subnormal pairs, the largest finite values, operands whose squares overflow or underflow, and ratios at the shortcut's threshold.  `make accuracy-HypotAccuracy` compares 114,012 results of [the native check](../../../../tests/TestSupport/Numerics/HypotAccuracy.lean) with the integer square root of `x² + y²` scaled to at least 124 bits and rounded with a sticky bit; every result equals the correctly rounded reference, where the naive `√(x · x + y · y)` differs on 5,621 of the 40,000 pairs within a few binades.  `make float64-check` compares 7,676 results of the compiled module with the rounding of Python's `math.isqrt` of the scaled exact sum, and every result equals the correctly rounded reference.

## References

1. IEEE Std 754-2019, IEEE Standard for Floating-Point Arithmetic, IEEE, 2019, DOI 10.1109/IEEESTD.2019.8766229, clause 9.2.
2. ISO/IEC 9899:2018, Programming languages — C, 7.12.7.3 and Annex F (F.10.4.3); draft WG14 N2310, https://www.open-std.org/jtc1/sc22/wg14/www/docs/n2310.pdf.
3. C. F. Borges, Algorithm 1014: An Improved Algorithm for hypot(x,y), ACM Transactions on Mathematical Software 47(1), Article 9, 2021, DOI 10.1145/3428446; preprint arXiv:1904.09481.
