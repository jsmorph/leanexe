# Remainders

[The implementation](Program.lean) exports `fmod`, the IEEE remainder `remainder`, and `remquo` of the C library for binary64 [1, 2].  Every result is exact: for finite `x` and finite nonzero `y`, `fmod x y` is `x - trunc(x / y) · y` and `remainder x y` is `x - n · y` with `n` the integer nearest to `x / y`, ties to even, and `remquo` returns that remainder with an integer that carries the low bits of `n` and the sign of `x / y`.  The special values follow C17 Annex F (F.10.7).  Every theorem below reports no axioms other than `propext`, `Classical.choice`, and `Quot.sound`.

[The request](request.txt) states what the family provides.  [The review](review.md) records an independent comparison of the statements with the request: the wrong programs that the statements still admit, the changes that it led to, and the choices that the specification documents where C leaves a value open.  The statements and the theorems below are those after the changes.

## Specification

[The specification](Spec.lean) states the three functions against the values of their operands, with `Rounding.Spec.truncR` and `Rounding.Spec.roundEven` for the quotient's rounding.  `Spec.Invalid x y` collects the operands for which C17 F.10.7 gives a NaN: a NaN operand, an infinite `x`, or a zero `y`.  `fmod`'s result has the sign of `x`, and a zero result of `remainder` has the sign of `x`.  The integer of `remquo` has the magnitude of `n` modulo `2 ^ 31` and the sign of `x / y`, the product of the operands' signs; C17 requires at least the low three bits, and the program keeps 31.

| Operands | `fmod x y` | `remainder x y` | integer of `remquo x y` |
|---|---|---|---|
| finite `x`, finite `y ≠ 0` | `x - trunc(x / y) · y`, sign of `x` | `x - n y`, `n` nearest, ties to even | `±(|n| mod 2 ^ 31)`, sign of `x / y` |
| finite `x`, infinite `y` | `x` | `x` | 0 |
| NaN operand, infinite `x`, or zero `y` | canonical NaN | canonical NaN | 0 |

C17 leaves the integer of `remquo` unspecified where the remainder is a NaN, and the program returns 0.  The dialect has no floating-point flags, so the invalid exception of a NaN result is not raised, and the theorems say nothing about exceptions.

## Algorithm

A finite nonzero operand is `m · 2 ^ (e - 1075)` with its significand `m < 2 ^ 53` and grid exponent `e`, the biased exponent or 1 for a subnormal.  When `e_x ≥ e_y`, the program divides `m_x · 2 ^ (e_x - e_y)` by `m_y` with one division of words and then 11 bits of the shift at a time, each step a division of a word below `2 ^ 64` by `m_y`, and the quotient's low word collects the step quotients.  When `e_x < e_y` the quotient is 0 and the remainder is `m_x` on the grid of `x`.  `fmod` returns the remainder `r`; `remainder` returns `r` or `r - m_y`, as the comparison of `2 r` with `m_y` and the parity of the quotient's low bit decide.  The result lies below `2 ^ 53` on the grid of the smaller operand, so it packs into a word without rounding.

## Implementation

The program is the repository's own, in the verified compiler's dialect.  The module's functions are `alloc` (0), `release` (1), the helpers of the division (2 to 10), and the exports `fmod` (11), `remquo` (12), and `remainder` (13); `remquo` returns a `Float` and an `Int64` as two results.  The module has no tables.

## Theorems

| Theorem | Statement |
|---|---|
| `RemainderTheorem.fmod_spec` | `Spec.Fmod x y (fmod x y)` for every pair of `Float`s. |
| `RemainderTheorem.remainder_spec` | `Spec.Remainder x y (remainder x y)` for every pair. |
| `RemainderTheorem.remquo_spec` | `Spec.Remquo x y (remquo x y)` for every pair. |
| `RemainderWords.shiftRem_spec`, `packExact_spec`, `divRem_spec` | The division loop computes `(x · 2 ^ d) mod y` with the low word of the quotient; the packing of an exact result; the division of the magnitudes on the common grid. |
| `fmod_master`, `remquo_master`, `remainder_master` | Each export, called from a ready store on any pair, returns without a trap a result that meets the predicate of `Spec` (`Verified.Master`). |
| `File.remainder_file`, `remainder_file_decode` | `build/verified/remainder.wasm` holds `encode compiled.module` and decodes to it; the proof names the master theorems. |

## Proof

| Module | Content |
|---|---|
| `RemainderWords` | The loop invariant `x · 2 ^ (11 k) = Q y + R` of `shiftRem`, the exact packing, and `divRem` on the grid of the smaller operand. |
| `RemainderTheorem` | `x / y = ±(Q + r / b)` from `divRem_spec`, the truncation and the nearest integer from `r` and the low bit of `Q`, and the special cases from the tests on the fields. |
| `Master`, `File` | The master theorems and the file theorems. |

## Tests

`make emit-remainder file-remainder cases-remainder native-verified-remainder` writes the module, checks the file theorems, and runs 729 cases of [the case generator](../../../../tests/TestSupport/Numerics/Float64Cases.lean) in Wasmtime and in the C form: the special values, signed zeros, subnormals, the largest finite values, quotients at and next to halfway cases, and the quotient of the largest finite double by the smallest subnormal, near the overflow of the quotient.  `make accuracy-RemainderAccuracy` compares 460,056 results of [the native check](../../../../tests/TestSupport/Numerics/RemainderAccuracy.lean) with references computed with Lean's integers on the common scale of the operands, and every result equals its reference.  `make float64-check` compares the compiled module's results with references computed with Python's `fractions`, and every result equals its reference.

## References

1. IEEE Std 754-2019, IEEE Standard for Floating-Point Arithmetic, IEEE, 2019, DOI 10.1109/IEEESTD.2019.8766229, clause 5.3.1 (remainder).
2. ISO/IEC 9899:2018, Programming languages — C, 7.12.10 and Annex F (F.10.7); draft WG14 N2310, https://www.open-std.org/jtc1/sc22/wg14/www/docs/n2310.pdf.
