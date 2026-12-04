# Rounding and exponent functions

[The implementation](Program.lean) exports the rounding functions `floor`, `ceil`, `trunc`, `round`, and `rint` and the exponent functions `frexp`, `ilogb`, `logb`, `copysign`, `ldexp`, and `scalbn` of the C library for binary64 [1, 2].  Every result is exact: the theorems state each result as a function of the argument's value or fields, with the sign of a zero result and the special values of C17 Annex F, and `ldexp` and `scalbn` as the nearest-even rounding of `x · 2 ^ n`.  The family generalizes to every binary64 input the internal helpers `roundEven` and `floorF` of the Tgamma family, `roundEven`, `floorF`, `pow2`, and `ldexp` of the Erfc family, and `copySign` of the Lgamma family, which those families keep unchanged.  Every theorem below reports no axioms other than `propext`, `Classical.choice`, and `Quot.sound`.

[The request](request.txt) states what the family provides.  [The review](review.md) records an independent comparison of the statements with the request: the wrong programs that the statements still admit, the changes that it led to, and the choices that the specification documents where C leaves a value open.  The statements and the theorems below are those after the changes.

## Specification

[The specification](Spec.lean) states each function against Mathlib's `Int.floor`, `Int.ceil`, and `Int.log` and the fields of the binary64 encoding, independent of the program.  Mathlib's `round` rounds halfway cases up, so `Spec.roundAway` states C's `round` and `Spec.roundEven` states `rint` in the default rounding mode through `Int.floor` and `Int.ceil`, and `Spec.truncR` rounds toward zero.  `Spec.RoundsBy R x y` holds when, for finite `x`, `y` is finite, its value is the integer `R (value x)`, and its sign bit is that of `x`, which fixes the sign of a zero result, and when an infinity or a NaN `x` is returned, a NaN as the canonical NaN of a Lean `Float`.  `Spec.Scales x n y` states `y` as `F64SignedRounding.roundNearestEven (x · 2 ^ n)` for finite nonzero `x`, which is a zero of the sign of `x` when the product underflows to zero and an infinity of that sign at overflow, and `x` itself otherwise.

| Function | Finite nonzero `x` | Zero | Infinity | NaN | Source |
|---|---|---|---|---|---|
| `floor`, `ceil`, `trunc`, `round`, `rint` | the integer of `Int.floor`, `Int.ceil`, `truncR`, `roundAway`, `roundEven`, with the sign of `x` | `x` | `x` | canonical NaN | C17 7.12.9, F.10.6 |
| `frexp` | `(m, k)` with `1/2 ≤ |m| < 1`, sign of `x`, `x = m · 2 ^ k` | `(x, 0)` | `(x, 0)` | `(NaN, 0)` | C17 7.12.6.4, F.10.3.4 |
| `ilogb` | `Int.log 2 |x|` | `-2147483647` | `2147483647` | `2147483647` | C17 7.12.6.5, F.10.3.5 |
| `logb` | `Int.log 2 |x|` as a double, `+0` when it is 0 | `-∞` | `+∞` | canonical NaN | C17 7.12.6.11, F.10.3.11, IEEE 754-2019 5.3.3 |
| `copysign x y` | fields of `x`, sign of `y` | same | same | canonical NaN | C17 7.12.11.1, F.10.8.1 |
| `ldexp x n`, `scalbn x n` | nearest-even rounding of `x · 2 ^ n` | `x` | `x` | canonical NaN | C17 7.12.6.6, 7.12.6.13, IEEE 754-2019 5.3.3 |

C17 lets `FP_ILOGB0` be `INT_MIN` or `-INT_MAX` and `FP_ILOGBNAN` be `INT_MIN` or `INT_MAX`; `ilogb` returns the values of the GNU C library on AArch64, `-INT_MAX` and `INT_MAX` for a 32-bit `int`, as an `Int64`.  C17 leaves the exponent of `frexp` at an infinity or a NaN unspecified, and the program returns 0.  A Lean `Float` has a single NaN, so `copysign` of a NaN returns the canonical NaN, where C would return a NaN with the sign of `y`.  IEEE 754-2019 5.5.1 gives the same result as C for its `copySign`.  The dialect has no floating-point flags, so the functions raise no exceptions, and the theorems say nothing about them.

## Algorithm

The rounding functions work on the words of the operands.  A finite operand of biased exponent `e ≤ 1074` has a fractional part: below `1/2` (`e < 1022`) the result is 0 or, away from zero, 1, and from 1022 to 1074 a shift of the significand by `1075 - e` bits gives the integer part and the dropped bits decide the rounding.  The integer, below `2 ^ 53`, converts to a double exactly, and the operand's sign bit is ORed into the result, so a zero result keeps the sign of the operand.  `floor` and `ceil` choose the rounding of the magnitude from the sign: `floor` of a negative number rounds its magnitude up.  An operand of biased exponent 1075 or more is an integer, an infinity, or a NaN, and the functions return it.

`frexp`, `ilogb`, and `logb` read the exponent field, and for a subnormal operand the position of the significand's highest bit, `Fma.msb64`.  `ldexp` and `scalbn` pass the significand, the sign, and the exponent of the last bit with `n` added, clamped to `[-3000, 3000]`, to `Fma.roundPack` of [the software fused multiply-add](../../Arithmetic/Fma/README.md), which rounds to the nearest double, ties to even, and gives a zero or an infinity of the operand's sign when the value underflows or overflows.  The clamp changes no result, since `|x| · 2 ^ 3000` overflows and `|x| · 2 ^ -3000` underflows for every finite nonzero `x`.

## Implementation

The program is the repository's own, in the verified compiler's dialect.  `verified_compile` generates the module, whose functions are `alloc` (0), `release` (1), the helpers `msb64`, `msb128`, `shl128`, `shr128`, `lowBits128`, `bit128`, and `roundPack` of the Fma family (2 to 8), `roundMag` (9), `roundWith` (10), and the exports `trunc` (11), `floor` (12), `ceil` (13), `round` (14), `rint` (15), `frexp` (16), `ilogb` (17), `logb` (18), `copysign` (19), `ldexp` (21), and `scalbn` (22), with `scaleBits` (20).  The module has no tables.  `frexp` returns a pair, a `Float` and an `Int64`, as two results.

## Theorems

| Theorem | Statement |
|---|---|
| `RoundingTheorem.floor_spec`, `ceil_spec`, `trunc_spec`, `round_spec`, `rint_spec` | `Spec.RoundsBy` of `⌊·⌋`, `⌈·⌉`, `truncR`, `roundAway`, `roundEven` holds of each function on every `Float`. |
| `ExponentTheorem.frexp_spec`, `ilogb_spec`, `logb_spec`, `copysign_spec` | `Spec.Frexp`, `Spec.Ilogb`, `Spec.Logb`, and `Spec.Copysign` hold on every argument. |
| `ScaleTheorem.ldexp_spec`, `scalbn_spec` | `Spec.Scales x n` holds of `ldexp x n` and `scalbn x n` for every `Float` `x` and `Int64` `n`. |
| `ScaleTheorem.scaleBits_spec`, `reference_tiny` | `scaleBits s m k` is the nearest-even word of `(-1) ^ s · m · 2 ^ k`; the reference of a value below `2 ^ -1076` is a zero. |
| `trunc_master`, …, `scalbn_master` | Each export of `compiled.module`, called from a ready store on any argument, returns without a trap a result that meets the predicate of `Spec` (`Verified.Master`). |
| `File.rounding_file`, `rounding_file_decode` | `build/verified/rounding.wasm` holds `encode compiled.module` and decodes to it; the proof names every master theorem. |

## Proof

| Module | Content |
|---|---|
| `RoundingReal` | The roundings of `q + d` for an integer `q` and `0 ≤ d < 1`, and of `m / 2 ^ s`; the roundings commute with negation. |
| `RoundingWords` | `roundMag` and `roundWith` on words: the small case, the shifted significand, and the exact conversion of the integer with the sign bit ORed in. |
| `RoundingTheorem` | `roundMag_spec` for the four roundings of a magnitude, `roundWith_spec`, and the five theorems. |
| `ExponentTheorem` | The binade of a finite nonzero word, `Int.log 2` of its magnitude, the word of `frexp`'s significand, and the four theorems. |
| `ScaleTheorem` | `scaleBits_spec` from `FmaRoundPack.roundPack_spec` and `FmaNearestEven.signed_reference`, the clamp, and the theorems of `ldexp` and `scalbn`. |
| `Master`, `File` | The master theorems and the file theorems. |

## Tests

`make emit-rounding file-rounding cases-rounding native-verified-rounding` writes the module, checks the file theorems, and runs 1,490 cases of [the case generator](../../../../tests/TestSupport/Numerics/Float64Cases.lean) in Wasmtime and in the C form that CompCert compiles: both zeros, subnormals, the largest finite values, halfway cases of every rounding function, the doubles next to `2 ^ 52`, and exponents of `ldexp` and `scalbn` at the ends of the binary64 range and of `Int64`.  `make accuracy-RoundingAccuracy` compares 2,236,888 results of [the native check](../../../../tests/TestSupport/Numerics/RoundingAccuracy.lean) with references computed from the exact value of each argument with Lean's integers, and every result equals its reference; the C library's `floor`, `ceil`, and `round` equal the references as well.  `make float64-check` compares the compiled module's results with references computed with Python's integers and `fractions`, and every result equals its reference.

## References

1. IEEE Std 754-2019, IEEE Standard for Floating-Point Arithmetic, IEEE, 2019, DOI 10.1109/IEEESTD.2019.8766229, clauses 5.3 (roundToIntegral, scaleB, logB) and 5.9 (the details of roundToIntegral).
2. ISO/IEC 9899:2018, Programming languages — C, 7.12.6, 7.12.9, 7.12.11, and Annex F; draft WG14 N2310, https://www.open-std.org/jtc1/sc22/wg14/www/docs/n2310.pdf.
