# Decimal conversion in a scratch: `parse64With` and `print64EcmaWith`

The module `Scratch` gives forms of [`parse64`](../ParseFloat/README.md) and [`print64Ecma`](../PrintFloat/README.md) that work in an array of words, the scratch, which the caller allocates once, moves into each call, and receives back.  `parse64With general x s` returns `parse64 general s` and the scratch, and `print64EcmaWith x w` returns the length of the text of `print64Ecma w` and the scratch, which holds the text from position `RX` on.  A scratch has at least `SIZE`, 1,208, words, and the words it holds before a call do not change the result.  The generated bounds of both functions are 0, so a program that keeps one scratch in its state reads and writes any number of binary64 values without raising the allocator's `top`, which `parse64` and `print64Ecma` raise by the blocks of their limb arithmetic and their text at every call.

## Specification

`ScratchParse` and `ScratchPrint` prove, for every flag, string, word, and scratch of at least `SIZE` words, that the new forms return what the existing functions return:

```lean
theorem parse64With_eq (general : Bool) (x s : Array UInt64) (hx : SIZE.toNat ≤ x.size) :
    (parse64With general x s).1 = parse64 general s ∧
      (parse64With general x s).2.size = x.size
theorem print64EcmaWith_eq (x : Array UInt64) (w : UInt64) (hx : SIZE.toNat ≤ x.size) :
    (print64EcmaWith x w).1.toNat = (print64Ecma w).size ∧
      (print64EcmaWith x w).2.extract RX.toNat (RX.toNat + (print64EcmaWith x w).1.toNat) =
        print64Ecma w ∧
      (print64EcmaWith x w).2.size = x.size
theorem print64Ecma_size_le (w : UInt64) : (print64Ecma w).size ≤ 42
theorem parse64With_bound (general : Bool) (x s : Array UInt64) :
    compiled.parse64With.bound (general, { val := x }, s) = 0
theorem print64EcmaWith_bound (x : Array UInt64) (w : UInt64) :
    compiled.print64EcmaWith.bound ({ val := x }, w) = 0
```

Every theorem about `parse64` and `print64Ecma` therefore applies to the new forms, and `parse64With_master` and `print64EcmaWith_master` restate `parse64_master` and `print64Ecma_master` for the exports `parse64With` and `print64EcmaWith`, with the scratch's size in the domain and the bound 0.

## Allocation of the existing functions

The generated bound of a function counts the bytes by which the allocator's `top` can rise during a call, with no reuse of freed blocks, as [the manual's section on bounds](../../../../docs/verified-manual.md#bounds-and-total-execution) states.  The equations `bound_eq` of `ParseFloat.compiled` and `PrintFloat.compiled` give the terms below.  The limb routines build every result as a new array.  `mulSmall.bound` is the `min` of the unpaid and the paid charges of a loop of `push`es, `growCost` or `paidGrowCost 1` for each limb, plus `growCost` of the carry limb.  `shl.bound (a, k)` is `mulSmall.bound` plus `blockCost` of the `a.size + 1 + k / 32` limbs of its `build`, and `sub.bound` is a loop of `push`es.  `divStep.bound (d, j, s)` is `shl.bound (d, j)` plus `sub.bound` when the step subtracts, `divBits.bound` is `loopCost` of `divStep.bound` over its `bits` steps, and `scaledQuot.bound` is the two `shl.bound`s plus `divBits.bound`.  `mulPow10.bound (a, k)` is `loopCost` of `k / 9` `mulSmall.bound`s plus one more.

| Function | Terms of its bound | Sizes |
|---|---|---|
| `parse64` | 0 for the infinities, the NaNs, and the hexadecimal and fast paths.  Otherwise `decParse.bound`, which is `digitsVal.bound`, `blockCost 0` and `loopCost` of one `mulSmall.bound` for each 9 of the kept digits, plus `decRound.bound`, which charges `mulSmall.bound (D, 2, 1)` when a dropped digit is nonzero, `mulPow10.bound` of the significand or of the divisor, `blockCost 1` of the divisor, and `scaledQuot.bound` with 56 steps | The kept digits are at most 768, so the significand has at most 86 limbs whatever the string's length, and the tests of `decRound` before the division bound the power of ten by `10 ^ 309` in the dividend and `10 ^ 1092` in the divisor |
| `print64Ecma` | `special.bound`, a `blockCost` of at most 9 words, for the non-finite words and the zeros.  Otherwise `shortest.bound`, `loopCost` of `found.bound` at each exponent that its search's condition tests, at most 2,000, then `range.bound` and one or two `quotAt.bound`s at the exponent found and the one below, where `found.bound` is `range.bound`, two `quotAt.bound`s, and `quotAt.bound` is `limbsOf.bound` (`blockCost 2`), `blockCost 1`, `mulPow10.bound`, and `scaledQuot.bound` with 63 steps.  Then `ecmaLayoutW.bound`, the `blockCost`s of `byte1`, `noBytes`, `digitsFrom`, and `zeros` and a `growCost` for each `++` | The power of ten lies between `10 ^ -2323` and `10 ^ 321`; the text has at most 42 bytes |

The bounds therefore grow with the number of digits kept, the size of the power of ten, and the number of exponents the search tries, and every call charges them again.  `parse64` also reads its string as an array of exactly the string's length, so a caller whose string lies inside a larger buffer builds that array.  `parse64With` takes the same array, and a caller that must not allocate reads its buffer with its own copy of the scanner over `decRoundAt` and `fastPathAt`.

## Regions

The new forms hold each number as a region of the scratch, an offset and a count of limbs.  `limbAt` reads a limb and gives 0 past the count, `mulSmallTo` writes the limbs of `mulSmall` into the same region or another one, `shlTo` writes those of `shl` into another region, `subAt` subtracts in place, and `leAt` and `bitLenAt` read.  Each region holds the largest array that the corresponding definition builds on any input.

| Region | Offset | Words | Holds | Largest |
|---|---|---|---|---|
| `RA` | 0 | 264 | The parser's significand, doubled and multiplied by its power of ten in place, and the printer's `limbsOf N` multiplied by its power of ten | 261 limbs: `mulPow10 (limbsOf N) 2323` |
| `RB` | 264 | 128 | The divisor: 1 or 2 times a power of ten | 123 limbs: `mulPow10` of one limb by `10 ^ 1092` |
| `RN` | 392 | 328 | `shl` of the dividend, then the remainder of the division | 325 limbs |
| `RD` | 720 | 216 | `shl` of the divisor | 212 limbs |
| `RT` | 936 | 224 | `shl` of the shifted divisor at each step of the division | 214 limbs |
| `RX` | 1160 | 48 | The printer's text | 42 bytes |

The bounds that size the regions follow from the definitions alone: `wordBits` is at most 64, `bitLen` of `n` limbs at most `32 n + 32`, `numDigits` at most 19, the kept digits at most 768, `startExp` of a binary64 word between `2 ^ 62 - 322` and `2 ^ 62 + 321` (`ScratchPrint.startExp_range`), and the search's count at most 2,000 (`ScratchPrint.search_le`).  They use no property of the values, such as the stop of the search after 28 exponents (`PrintFloatSteps.search_le`), so the regions are larger than the inputs need.

## Implementation

[The program](Program.lean) follows the definitions of `ParseFloat`, `PrintFloat`, and `Uscale` step by step, with each array replaced by a region.  The condition of `shortest`'s search calls `found`, which a condition cannot do with a scratch it must return, so `searchW` keeps in its state the count of exponents tried, whether a multiple was found, and the scratch, and stops after the same test.  The texts are written with `set!` at increasing positions.

| Function | Role |
|---|---|
| `limbAt`, `mulSmallTo`, `shlTo`, `cmpStepAt`, `leAt`, `subAt`, `bitLenAt` | `limb`, `mulSmall`, `shl`, `cmpStep`, `le`, `sub`, `bitLen` on regions |
| `divStepAt`, `divBitsAt`, `scaledQuotAt`, `mulPow10At` | `divStep`, `divBits`, `scaledQuot`, `mulPow10` on the regions of the table |
| `digitsValAt`, `decRoundAt`, `decParseAt`, `fastPathAt`, `parse64With` | The parser with its significand at `RA` |
| `quotAtW`, `rangeW`, `foundW`, `searchW`, `shortestW` | The printer's search, each returning the scratch |
| `putDigits`, `putZeros`, `putFixed`, `ecmaLayoutAt`, `specialAt`, `print64EcmaWith` | The text at `RX` and its length |

## Theorems

`Holds x o a` states that the scratch `x` holds the elements of `a` from position `o` on, and `Frame x y lo hi` that `y` has the size of `x` and the same elements outside `[lo, hi)`.  `ScratchArith.loop_rel` pairs the steps of two loops of one count, so each writing function's theorem compares its loop with the loop of the function it replaces, element for element, with no hypothesis on the limbs.  Every theorem below depends only on `propext`, `Classical.choice`, and `Quot.sound`.

| Theorem | Module | Statement |
|---|---|---|
| `limbAt_eq`, `leAt_eq`, `bitLenAt_eq` | `ScratchArith` | The reads of regions that hold arrays equal `limb`, `le`, and `bitLen` of the arrays. |
| `mulSmallTo_spec`, `shlTo_spec`, `subAt_spec`, `mulPow10At_spec`, `loop_set_spec` | `ScratchArith` | The writes hold `mulSmall`, `shl`, `sub`, `mulPow10`, and a `build` in their destination, with the arrays' sizes, and change nothing outside it. |
| `divStepAt_spec`, `divBitsAt_spec`, `scaledQuotAt_spec` | `ScratchArith` | The division at `RN` by `RD` gives `divStep`'s, `divBits`'s, and `scaledQuot`'s results for every pair of regions within their sizes. |
| `wordBits_le`, `bitLen_le` | `ScratchArith` | The bit lengths that bound the shifts. |
| `digitsValAt_spec`, `decRoundAt_spec`, `decParseAt_spec`, `parse64With_eq` | `ScratchParse` | The parser's steps and `parse64With_eq` above. |
| `quotAtW_eq`, `rangeW_eq`, `foundW_eq`, `searchW_eq`, `shortestW_eq` | `ScratchPrint` | The printer's search, for every exponent between `2 ^ 62 - 2330` and `2 ^ 62 + 330`. |
| `ecmaLayoutAt_eq`, `specialAt_eq`, `print64EcmaWith_holds`, `print64EcmaWith_eq` | `ScratchPrint` | The texts of `ecmaLayoutW` and `special` for every significand and exponent, and `print64EcmaWith_eq` above. |
| `ecmaLayoutW_size_le`, `print64Ecma_size_le` | `ScratchPrint` | A layout of ECMA-262 and the text of `print64Ecma` have at most 42 bytes, so a caller can write two more bytes after the text within the region `RX`. |
| `parse64With_bound`, `print64EcmaWith_bound` | `Compiled` | The generated bounds are 0. |
| `parse64With_master`, `print64EcmaWith_master` | `Master` | The exports `parse64With` and `print64EcmaWith` meet the properties of `parse64_master` and `print64Ecma_master` and allocate nothing. |

## Tests

[`ScratchAccuracy.lean`](../../../../tests/TestSupport/Numerics/ScratchAccuracy.lean) runs the native code of `parse64With` on the 1,030 strings of [`data/strconv/parse-cases.txt`](../../../../data/strconv/parse-cases.txt) in their grammars and `print64EcmaWith` on the 563 binary64 words of [`data/strconv/print-cases.txt`](../../../../data/strconv/print-cases.txt), with one scratch for every call, and requires each result to equal `parse64`'s or `print64Ecma`'s and the scratch to keep its size.

## Limits

The module gives no forms of `parse32`, `print64`, `print32`, or `print32Ecma`.  A scratch of fewer than `SIZE` words can give other results, since `set!` past the end of an array changes nothing, and the theorems exclude it.  The forms repeat the work of the existing functions step by step, so they take the same time, apart from the allocations they avoid.
