# cbrt

[The implementation](Program.lean) exports `cbrt x`, the real cube root of a binary64 number.  The result is a single value with a proved error bound: within one representable step of the nearest-even rounding of `sign x · |x| ^ (1/3)`, `F64SignedRounding.WithinSteps 1`, for every finite `x`, with `Real.rpow` applied to `|x|`, since `Real.rpow` of a negative base is not the real cube root.  Zeros and infinities return `x` and a NaN the canonical NaN, as C17 Annex F (F.10.4.1) states [2].  Every theorem below reports no axioms other than `propext`, `Classical.choice`, and `Quot.sound`.

[The request](request.txt) states what the family provides.  [The review](review.md) records an independent comparison of the statements with the request: the wrong programs that the statements still admit, the changes that it led to, and the choices that the specification documents where C leaves a value open.  The statements and the theorems below are those after the changes.

## Specification

[The specification](Spec.lean) defines `Spec.cbrtR v = (if v < 0 then -1 else 1) · |v| ^ (1/3)` and `Spec.Cbrt x r`: within one step of the rounding of `cbrtR (value x)` for finite `x`, the bits of `x` for a zero or an infinity, and the canonical NaN for a NaN.  The one-step bound is weaker than the correct rounding of CORE-MATH's `cbrt` [3], and the measured results below are correctly rounded on every argument checked.  IEEE 754-2019 has no `cbrt`, and `cbrt x` is its `rootn(x, 3)`, which clause 9.2 recommends and a conforming implementation rounds correctly [1].  Its special values at zeros and infinities are those above.  The dialect has no floating-point flags, so the program raises no exceptions.

## Algorithm

A finite nonzero `|x|` is `m · 2 ^ (3 q)` with `1 ≤ m < 8`: the program shifts a subnormal significand to bit 52, writes the exponent `e` of the leading bit as `e + 2097 = 3 Q + r` with `r < 3`, and gives `m` the exponent field `1023 + r` and `q = Q - 699`.  The first approximation is `y = pow(m, 1/3)` with [the library's `pow`](../Pow/README.md), whose theorem `PowTheoremPos.pow_pos_within` bounds it within one step of `m ^ (1/3)` rounded, where `1/3` is the double nearest to it; `y` lies within `2 ^ -50` of the cube root.  One Newton step `y - (y³ - m) / (3 y²)` corrects it: the residual `y³ - m` is `fma(y, y · y, -m) + y · fma(y, y, -(y · y))` with the library's software [`Fma.fma`](../../Arithmetic/Fma/README.md), nearly exact, so the corrected value lies within `2 ^ -90` relative of the cube root before its last rounding.  The result is `y 2 ^ q - c 2 ^ q` for the correction `c`, with the sign of `x`.

The method stands in for CORE-MATH's correctly rounded `cbrt` [3] because its proof rests on the existing theorems of `pow` and of the software `fma`, where CORE-MATH's correct rounding would need a proof of its own rounding tests.

## Implementation

The program is the repository's own, in the verified compiler's dialect.  The module's functions are `alloc` (0), `release` (1), the functions of `Fma.fma` (2 to 15) and of `pow` (16 to 24), `cbrtCoreWith` (25), `cbrtWith` (26), and the export `cbrt` (27).  Its tables are `pow`'s logarithm table and `exp`'s table, which `cbrtWith` passes to `Pow.powWith`, since a function of the module calls the table-taking form and only the export reads the tables by name.

## Theorems

| Theorem | Statement |
|---|---|
| `CbrtTheorem.cbrt_finite` | For finite `x`, `WithinSteps 1 (Spec.cbrtR (value x.toBits)) (cbrt x).toBits`. |
| `CbrtTheorem.cbrt_spec` | `Spec.Cbrt x (cbrt x)` for every `Float`. |
| `CbrtCore.approx_y`, `core_cbrt` | For `1 ≤ m < 8`, `pow(m, 1/3)` lies within `2 ^ -50` of `m ^ (1/3)`, and the corrected value within `2 ^ -90`. |
| `cbrt_master` | The export, called from a ready store on any `x`, returns without a trap a result that meets `Spec.Cbrt` (`Verified.Master`). |
| `File.cbrt_file`, `cbrt_file_decode` | `build/verified/cbrt.wasm` holds `encode compiled.module` and decodes to it; the proof names the master theorem. |

## Proof

| Module | Content |
|---|---|
| `CbrtCore` | `1/3 - δ` as the double of `1/3`, the bound on `pow`'s result, the residual's error, and the Newton step on the reals (`newton_real`). |
| `CbrtTheorem` | The reduction `|x| = m s³` (`reduce`), the exact product `y s` and the rounded `c s`, one step by `F64RoundedStep.within_one_add`, the sign by `F64SignedRounding.within_negate`, and the special values. |
| `Master`, `File` | The master theorem and the file theorems. |

## Tests

`make emit-cbrt file-cbrt cases-cbrt native-verified-cbrt` writes the module, checks the file theorems, and runs 65 cases of [the case generator](../../../../tests/TestSupport/Numerics/Float64Cases.lean) in Wasmtime and in the C form: the special values, signed zeros, subnormals, the largest finite values, and perfect cubes.  `make accuracy-CbrtAccuracy` compares 218,014 results of [the native check](../../../../tests/TestSupport/Numerics/CbrtAccuracy.lean) with the integer cube root of the scaled significand, at least 189 bits, rounded with a sticky bit; every result equals the correctly rounded reference, where the C library's `cbrt` lies within 3 units, 114,400 of its results unequal.  `make float64-check` compares 6,025 results of the compiled module with integer cube roots computed in Python, and every result equals the correctly rounded reference.

## References

1. IEEE Std 754-2019, IEEE Standard for Floating-Point Arithmetic, IEEE, 2019, DOI 10.1109/IEEESTD.2019.8766229, clause 9.2 (`rootn`).
2. ISO/IEC 9899:2018, Programming languages — C, 7.12.7.1 and Annex F (F.10.4.1); draft WG14 N2310, https://www.open-std.org/jtc1/sc22/wg14/www/docs/n2310.pdf.
3. A. Sibidanov, P. Zimmermann, S. Glondu, The CORE-MATH project, 2022 IEEE 29th Symposium on Computer Arithmetic (ARITH), pp. 26–34, DOI 10.1109/ARITH54963.2022.00014; https://core-math.gitlabpages.inria.fr/.
