# Library

The library groups reusable implementations and their proofs by algorithm family.  Native definitions use the dialect that the verified compiler accepts.  Separate modules compile those definitions and state the properties of the resulting WebAssembly.

## Algorithms

| Area | Forms | Contents |
|---|---|---|
| [Random generators](../index.md#3-pseudorandom-number-generators) | WASM SPEC WASMF C | LCG, Park–Miller, xorshift64, SplitMix64, word-to-float conversion, shared orbit lemmas, random shuffling, selection sampling, and reservoir sampling. |
| [Sorting](Sorting/README.md) | WASM SPEC WASMF C CALIGN | Insertion sort, straight insertion, Shellsort, quicksort, selection, heapsort, merge sort, and radix sort on arrays of `UInt64`, and the sort, selection, binary search, stable argsort, gather, and merge with a tree of losers of binary64 encodings in IEEE 754-2019's `totalOrder`. |
| [Arrays](Arrays/README.md) | WASM SPEC WASMF C | Counting, first-match search, binary search, ordered removal, bounded filtering, prefix clearing, repetition, and word scaling. |
| [Lists](Lists/README.md) | WASM WASMF C | Word-list range, sum, reversal, and increment. |
| [Trees](Trees/README.md) | WASM SPEC WASMF C | Binary tree of words, structural operations, search-tree insertion, tree search and insertion by Algorithm T, and balanced tree insertion by Algorithm A and deletion. |
| [Queues](Queues/BinaryHeap/README.md) | WASM SPEC WASMF C | Priority queue of words as a binary heap. |
| [Hash tables](HashTables/LinearProbing/README.md) | WASM SPEC WASMF C | Hash table of words with linear probing and deletion. |
| [Graphs](../index.md#13-graphs-and-combinatorial-search) | WASM SPEC WASMF C | Topological sorting, equivalence classes by Algorithm E and with path compression and union by size, and shortest paths by Dijkstra's algorithm. |
| [Combinatorics](../index.md#13-graphs-and-combinatorial-search) | WASM SPEC WASMF C | Exact cover by Algorithm X with dancing links, and the next arrangement in lexicographic order by Algorithm L. |
| [Arithmetic](../index.md#1-arithmetic) | WASM SPEC WASMF C | Software FMA, limb arithmetic, multiple-precision addition, subtraction, multiplication, and division, unrounded scaling, Euclidean and binary GCD, modular inverse, modular exponentiation and the strong probable-prime test, factor counting, the sieve of Eratosthenes, and bounded integer square root. |
| [Arbitrary-precision integers](Numerics/Bignum/README.md) | WASM SPEC WASMF C | Naturals and integers of any size in base-`2^32` limbs, with canonical results proved equal to the exact `ℕ` and `ℤ` results: comparison, sum, difference, product, truncated and Euclidean division, and decimal text that reads back exactly, by the schoolbook algorithms, Karatsuba's product, divide-and-conquer reading and printing, and Burnikel and Ziegler's recursive division. |
| [Binary64 functions](../index.md#6-elementary-and-special-functions) | WASM SPEC WASMF C A64 | Elementary and special functions with their accuracy proofs, and the exact rounding, exponent, and remainder functions. |
| [Decimal conversion](../index.md#9-conversion-between-decimal-strings-and-binary-numbers) | WASM SPEC WASMF C A64 | Parsing and shortest-decimal printing of binary64 and binary32 values, and reading and printing of `Int64` values. |
| [Polynomials and Chebyshev series](Numerics/Polynomial/README.md) | WASM MASTER WASMF C | Horner's rule for the value and the derivative of a polynomial with error bounds of Higham's form, its interval form and the centered form with enclosures, Clenshaw's recurrence for Chebyshev series with a bound of order `n² u Σₖ |cₖ|`, and compensated Horner with the bound `u |p(x)| + γ_{2n}² Σᵢ |aᵢ| |x|ⁱ` plus underflow terms. |
| [Fourier transforms](Numerics/Fourier/README.md) | WASM WASMF C | DFT, inverse transform, and power spectrum. |
| [Reductions](Numerics/Reductions/README.md) | WASM WASMF C | Word and binary64 folds, including pairwise summation. |
| [Error-free transformations](Numerics/ErrorFree/README.md) | WASM WASMF C | TwoSum, Fast2Sum, Veltkamp's splitting, TwoProduct by Dekker's product and by the software FMA, Kahan's compensated summation, and Sum2 and Dot2 of Ogita, Rump, and Oishi. |
| [Linear algebra](Numerics/LinearAlgebra/README.md) | WASM WASMF C | Vector and matrix operations in binary64 and binary32. |
| [Statistics](../index.md#5-statistics) | WASM WASMF C | Mean and sum of squares. |
| [Arithmetic bounds](Numerics/Bounds/README.md) | WASM SPEC WASMF C | Checked outward-rounded operations and their real bounds. |
| [Interval arithmetic](Numerics/Interval/README.md) | WASM MASTER WASMF C | Intervals of binary64 endpoints with a status, inclusion theorems for arithmetic, square roots, and monotone functions, enclosures of the elementary functions of IEEE 1788, `atan2`, `hypot`, and the integer and real powers, and the set operations hull and intersection. |
| [Limiters](Numerics/Limiters/README.md) | WASM SPEC WASMF C | Minmod and its real slope and face properties. |
| [Decimation filter](Numerics/Filters/Cic/README.md) | WASM SPEC A64 | The cascaded integrator–comb filter: its specification over ℤ, its block form over ℤ and 64-bit words, the exactness of its word outputs under Hogenauer's bound, and a program of order 3, decimation 8, and delay 1 with an AArch64 Image. |
| [Packed bytes](Bytes/Packed.lean) | – | Byte strings held eight bytes to a word, as the libraries that take byte strings state their arguments. |
| [Little-endian values](Bytes/LittleEndian.lean) | – | Values of byte strings read least significant byte first, and of the bytes of a word, which the SipHash and XXH64 proofs use. |
| [Hashing](Hashing/README.md) | WASM SPEC WASMF C CALIGN METAL A64 M7 | SHA-224, SHA-256, SHA-384, SHA-512, SHA-512/224, and SHA-512/256, with the FIPS 180-4 transcription and equivalence proofs they use, HMAC-SHA-256 and HMAC-SHA-512 with a transcription of FIPS 198-1, SHA3-224, SHA3-256, SHA3-384, SHA3-512, SHAKE128, and SHAKE256 with a transcription of FIPS 202, CRC-32 and CRC-32C with a transcription of ITU-T V.42 and RFC 3720 and a bitwise CRC-32 without a table, SipHash-2-4 and SipHash-1-3 with a transcription of the SipHash paper, and XXH64 with a transcription of the xxHash specification. |
| [Regular expressions](Regex/README.md) | WASM SPEC WASMF C | Matcher for regular expressions over bytes given at run time, by the position automaton, with Glushkov's theorem and a specification on Mathlib's languages. |
| [String matching](Strings/Kmp/README.md) | WASM SPEC WASMF C | Every occurrence of a pattern in a text of bytes, by the algorithm of Knuth, Morris, and Pratt. |

The Forms column gives the union of the codes that [the algorithm index](../index.md) gives an area's entries outside parentheses, which are the forms of the library's own modules.  The index's key defines the codes, and its rows also name the forms that other programs provide.  The index also states the mathematical results and domains of the families.  A dash marks an area of definitions that the libraries use and that no module compiles on its own.

## Modules and imports

Each family's `Program` module defines its native functions.  `Library.Native` imports every `Program` module of the library.  `tools/source-layout` fails when a `Program` module is missing from `Library.Native` or reaches a module of `Verified` through its imports.

`Compiled`, or `Verified` in the LCG, Park–Miller, and xorshift families, runs `verified_compile` and holds the module with its generated execution, allocation, and trap-free theorems, and with its native theorems when the module translates to C.  `File`, or a module whose name contains `File`, states the file theorems of the module that `make emit` writes to `build/verified/`.  `Proof` and the larger families' named theorem modules state mathematical properties.  `Library` imports the implementations and the main proof targets.  [The examples](../Examples) and [the application demos](../Demos/README.md) import library functions and compile them among their own functions, with their own cases.  Execution tests and reference calculators use [test support](../tests/TestSupport).

## Proof scope

The theorems that `verified_compile` generates state that the module computes its Lean definition under the representation, ownership, memory, and recursion premises.  Mathematical theorems state further properties: period, rounding error, or an equation with an independent specification.  The named statements determine each function's guarantees.

[The insertion example](../Verified/Examples/Insert.lean) proves an allocation bound, `sortInsert_bound`, for its own compilation of insertion sort.  [Tree search and insertion](Trees/Search/README.md) states the membership and ordering theorems of search-tree insertion, `mem_keys_insert` and `ordered_insert`.  The reduction and linear-algebra implementations preserve their operation order, wrapping word arithmetic, default reads from short arrays, and floating-point exceptional cases.

## Builds and tests

```sh
make layout doc-links
lake build Library.Native
lake build Library.Sorting.Insertion.Compiled
```

The static checks cover import rules, registry paths, and local documentation links.  `Library.Native` builds the native definitions.  `make build` builds the complete library, and `make check` runs [the full check](../docs/verified-manual.md#the-full-check).  The [cold-cache procedure](../docs/verified-manual.md#memory-heavy-numerical-proofs) builds the memory-heavy proofs one at a time before the parallel build of the aggregate.  `make emit` writes and validates the registered modules, `make cases` compares their cases with native Lean, `make file-theorems` checks the file theorems, and `make accuracy` runs the accuracy checks.  The full check also runs the GPU tests.
