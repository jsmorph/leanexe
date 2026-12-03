# sincos

[The implementation](Program.lean) exports `sincos x`, the pair `(sin x, cos x)` with one argument reduction, from [the Trig family](../Trig/README.md).  `SinCosTheorem.sincos_eq` proves that `sincos x` equals `(Trig.sin x, Trig.cos x)` for every `Float`, so the Trig family's accuracy theorems apply to both results: each lies within one representable step of the nearest-even rounding of `Real.sin x` and `Real.cos x`, `F64SignedRounding.WithinSteps 1`, for every finite `x`, and each is the canonical NaN for an infinite or NaN `x`.  The results are single values with a proved error bound.  Every theorem below reports no axioms other than `propext`, `Classical.choice`, and `Quot.sound`.

[The request](request.txt) states what the family provides.  [The review](review.md) records an independent comparison of the statements with the request: the wrong programs that the statements still admit, the changes that it led to, and the choices that the specification documents where C leaves a value open.  The statements and the theorems below are those after the changes.

## Specification

The C standard has no `sincos`; the GNU C library's `sincos` stores `sin x` and `cos x` through two pointers, and the program returns the pair.  The statement is the equation with the Trig family's functions, whose specifications follow C17 7.12.4 and Annex F (F.10.1.6, F.10.1.5) [1]: `sin ±0` is `±0`, `cos ±0` is 1, and an infinity or a NaN gives a NaN.  `sincos_within` restates the two one-step bounds, and `sincos_master` states them for the compiled module with the canonical NaNs at non-finite arguments.

## Algorithm

`sincosWith` takes the tests on the high word and the reduction of `Trig.sinWith` and `Trig.cosWith`, a port of fdlibm's `sin` and `cos` [2]: below `π/4` in magnitude it evaluates the kernels `Trig.kernelSin` and `Trig.kernelCos` directly, with `x` itself for a tiny sine and 1 for a tiny cosine; at an infinity or a NaN it returns `x - x` twice; and otherwise it runs `Trig.remPio2` once on `|x|` and evaluates both kernels at the reduced argument, with the signs and the exchange of the quadrant `n mod 4`.  The sine of a negative argument is the negated sine of `|x|`.  The reduction is the costly part of each function for large arguments, and `sincos` runs it once where `sin` and `cos` run it twice.

## Implementation

The program is the repository's own, built from the port in [the Trig program](../Trig/Program.lean).  The module's functions are `alloc` (0), `release` (1), the Trig kernels and the reduction (2 to 12), `sincosWith` (13), and the export `sincos` (14), which returns two results; its tables are the words of `2/π` and `π/2`, `Trig.invPi` and `Trig.halfPi`.

## Theorems

| Theorem | Statement |
|---|---|
| `SinCosTheorem.sincos_eq` | `sincos x = (Trig.sin x, Trig.cos x)` for every `Float`. |
| `SinCosTheorem.sincos_within` | For finite `x`, `WithinSteps 1 (Real.sin (value x.toBits)) (sincos x).1.toBits` and the same for `cos` and `.2`. |
| `sincos_master` | The export, called from a ready store on any `x`, returns without a trap a pair within one step of `sin x` and `cos x` for finite `x`, and two canonical NaNs otherwise (`Verified.Master`). |
| `File.sincos_file`, `sincos_file_decode` | `build/verified/sincos.wasm` holds `encode compiled.module` and decodes to it; the proof names the master theorem. |

`sincos_eq` unfolds `sincos`, `Trig.sin`, and `Trig.cos` with `simp only` and closes each branch of the tests by `rfl`, since the branches compute the same terms.

## Tests

`make emit-sincos file-sincos cases-sincos native-verified-sincos` writes the module, checks the file theorems, and runs 61 cases of [the case generator](../../../../tests/TestSupport/Numerics/Float64Cases.lean) in Wasmtime and in the C form: the special values, signed zeros, subnormals, the largest finite value, multiples of `π/2`, and large arguments.  `make accuracy-SinCosAccuracy` checks, on 85,012 arguments of [the native check](../../../../tests/TestSupport/Numerics/SinCosAccuracy.lean), that each pair equals the words of `Trig.sin` and `Trig.cos`, and that its 170,024 values lie within one unit of `Reference.sinCos` at 300 bits, 4,368 of them unequal.  `make float64-check` compares 4,026 pairs of the compiled module with mpmath's `sin` and `cos` at 60 digits and more, and every value lies within 1 unit of the reference.

## References

1. ISO/IEC 9899:2018, Programming languages — C, 7.12.4 and Annex F (F.10.1); draft WG14 N2310, https://www.open-std.org/jtc1/sc22/wg14/www/docs/n2310.pdf.
2. FreeBSD, `lib/msun/src/s_sin.c`, `s_cos.c`, `k_sin.c`, `k_cos.c`, and `e_rem_pio2.c`, from Sun Microsystems' fdlibm, as [the Trig family](../Trig/README.md) cites them.
