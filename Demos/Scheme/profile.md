# The profile's choices

R4RS leaves some behavior to the implementation, permits restrictions, and calls some situations errors without requiring their detection.  This document states the choices of this interpreter, each beside the clause that permits it.  The reference semantics of `Demos/Scheme/Semantics/` defines each choice, and the executable machine implements the same choice, so a test can compare their outcomes byte for byte.  [The clause inventory](inventory.md) lists the essential features and their status.

## Numbers

The profile implements exact integers in a limited range and inexact real numbers as IEEE 754 binary64 values, the subset of the numerical tower that the user chose on 2026-11-29.  §6.5.3 permits an implementation to support a coherent subset of the numerical tower and a limited range of each type, and it requires exact integers throughout the range of indexes and lengths.  The supported range of exact integers is the signed 61-bit range from −2^60 to 2^60 − 1, which contains every length and index that the heap can hold.  The reference semantics computes every numeric procedure on exact integers over Lean's `Int`, and a separate predicate, `Numeric.Profile.representable`, decides whether an exact result lies in the range.  A result or a numeral outside the range ends the run with an implementation restriction, which §1.3.2 and §6.5.3 permit.  A later profile with integers of any size replaces the predicate and the machine's numeric layer, and it changes no rule of the semantics.  The profile has no exact rationals other than integers and no complex numbers, so an exact result that is no integer, and a result that would be complex, exact or inexact, are implementation restrictions.  The library's functions return a NaN where the value is complex, and the profile reports the restriction instead of that NaN, which would be a wrong value.

| Situation | Outcome | Clause |
|---|---|---|
| An exact result in the range | The result, even when an intermediate machine word would overflow, as in `(+ 1152921504606846975 1 -1)` | §6.5.3 |
| An exact integer result outside the range | Implementation restriction | §6.5.3, §1.3.2 |
| `(/ n1 n2)` of exact integers whose quotient is an integer | The quotient, so `(/ 12 4)` is 3 | §6.5.5 |
| `(/ n1 n2)` of exact integers whose quotient is no integer, such as `(/ 1 2)` | Implementation restriction | §6.5.3 |
| Division by zero in `/` of exact integers, and in `quotient`, `remainder`, or `modulo` | Error | §6.5.5, §1.3.2 |
| A numeral with a fraction or a complex part | Implementation restriction | §6.5.3, §6.5.4 |
| A numeral with the prefix `#e` and digits of its radix | The exact integer it denotes | §6.5.4 |
| A decimal numeral of radix 10 with the prefix `#e`, as in `#e1.0`, `#e1e3`, or `#e12#` | The exact integer that it denotes, `1`, `1000`, and `120`; a value that is no integer, as `#e1.5`, is the restriction for a result that is no integer, and an integer outside the range the restriction for the range | §6.5.4, §6.5.3 |
| `quotient`, `remainder`, `modulo` | Truncated quotient, remainder with the sign of the dividend, and modulo with the sign of the divisor | §6.5.5 |
| `exact?` and `inexact?` | `#t` and `#f` for an exact integer, `#f` and `#t` for a binary64 value | §6.5.5 |
| `floor`, `ceiling`, `truncate`, `round` of an exact integer | The argument | §6.5.5 |

### Inexact numbers

An inexact number is a binary64 value: the reference semantics holds Lean's `Float`, whose arithmetic is Lean's model of IEEE 754 binary64 with rounding to nearest, ties to even, the model that the verified compiler translates and that the library's theorems use, and the executable interpreter holds the value's 64 bits in an immutable object of kind 12.  Every inexact result is a fresh object, and the arena has no collector yet, so a loop of floating-point operations runs out of space in a small arena.  Numerals are read by the library's `parse64`, values are written through its `print64Ecma`, and the elementary functions are the library's functions, so that the library's theorems on those functions apply to the Scheme procedures: `parse64` rounds every decimal numeral correctly, `print64Ecma` writes the shortest decimal that reads back as the value, and each elementary function's result lies within the number of representable steps of the nearest-even rounding of the exact result that [the library's index](../../index.md#6-elementary-and-special-functions) states for its domain.

| Situation | Outcome | Clause |
|---|---|---|
| A numeral of radix 10 with a decimal point, an exponent, or `#` in place of digits, as in `1.5`, `.5`, `1e3`, `12#`, `1#.#`, without the prefix `#e` | The binary64 value nearest to the number it denotes, ties to even, from `parse64`: `1e400` is `+inf.0` and `-1e-400` is `-0.0` | §6.5.4, §7.1.1 |
| The exponent markers `e`, `s`, `f`, `d`, and `l`, in either case | Each denotes binary64 | §6.5.4 |
| The prefix `#i` and digits of the radix, as in `#i5` or `#i#x10` | In radix 10 the binary64 value that `parse64` gives the digits, of any length, so `#i-0` is `-0.0`; in radixes 2, 8, and 16 the binary64 value nearest to the exact integer, which must lie in the 61-bit range | §6.5.4 |
| `+inf.0`, `-inf.0`, `+nan.0`, and `-nan.0`, in any case and after any prefix but `#e` | The infinities and the NaN, the names of R6RS and R7RS, so that the written forms read back | none; an extension |
| The prefix `#e` with one of these names, as `#e+inf.0`, and a decimal numeral in radix 2, 8, or 16, as `#x1.5` | Implementation restriction for a number outside the profile | §6.5.3 |
| The written form of a binary64 value (`write` and the outcome's text) | The shortest decimal that reads back as the value, in the layout of ECMA-262's Number::toString that `print64Ecma` writes, followed by `.0` when that layout has neither a point nor an exponent: `1.0`, `0.5`, `-0.0`, `100.0`, `0.000001`, `1e-7`, `1.5e-7`, `123456789012345680000.0`, `1e+21`.  The layout is plain from `1e-6` up to below `1e21`.  The infinities and every NaN are written `+inf.0`, `-inf.0`, and `+nan.0` | §6.5.6; the user's decision on float printing |
| Contagion | Every numeric procedure with an inexact argument returns an inexact number, except the comparisons and predicates, which return booleans, so `(* 0 1.5)` is `0.0` | §6.5.2 |
| `+` and `*` with an inexact argument | Each argument converted to binary64, an exact integer by `exact->inexact`, and combined from the first argument to the last: `(+ 1e16 1.0 -1e16)` is `0.0` | §6.5.5 |
| `-` and `/` with an inexact argument | The IEEE operation on the converted arguments, with no error for a zero divisor: `(/ 1 0.0)` is `+inf.0`, `(/ 0 0.0)` is `+nan.0`, `(/ 1.0 0)` is `+inf.0`, and `(- 0.0)` is `-0.0` | §6.5.5 |
| `=`, `<`, `>`, `<=`, `>=` | Exact comparison of the values, which keeps the comparisons transitive: `(= 9007199254740993 9007199254740992.0)` is `#f`.  `-0.0` equals `0.0`, and a NaN is unordered, so every comparison with a NaN is `#f`, `(= +nan.0 +nan.0)` included | §6.5.5 |
| `zero?`, `positive?`, `negative?` | Exact comparison with 0: `(zero? -0.0)` is `#t`, and each is `#f` for a NaN | §6.5.5 |
| `max`, `min` with an inexact argument | IEEE 754's maximum and minimum of the converted arguments: a NaN for a NaN argument, and `-0.0` below `0.0`; `(max 3.9 4)` is `4.0` | §6.5.5 |
| `abs` of an inexact number | Its magnitude, with the sign cleared, so `(abs -0.0)` is `0.0` | §6.5.5 |
| `quotient`, `remainder`, `modulo`, `gcd`, `lcm` with an inexact argument | Integer arguments, exact or inexact, computed exactly on their integers, with the binary64 value of the result: `(quotient 7.0 2)` is `3.0`, and `(remainder -4.0 2)` is `0.0`.  An inexact argument that is no integer is an error, an argument or an exact result outside the 61-bit range an implementation restriction, as `(lcm 1e18 3.0)` is, and a zero divisor an error | §6.5.5, §6.5.3 |
| `odd?`, `even?` of an inexact number | The parity of its integer, of any magnitude; an inexact argument that is no integer is an error | §6.5.5 |
| `floor`, `ceiling`, `truncate`, `round` of an inexact number | IEEE 754's roundToIntegral toward −∞, toward +∞, toward 0, and to nearest with ties to even, an inexact number with the sign of the argument on a zero result: `(round 2.5)` is `2.0`, `(round -0.4)` is `-0.0`, and `(ceiling -0.5)` is `-0.0`.  An infinity or a NaN is its own result | §6.5.5 |
| `exact->inexact` | The binary64 value nearest to the exact integer, ties to even: `(exact->inexact 9007199254740993)` is `9007199254740992.0`.  An inexact argument is its own result | §6.5.5 |
| `inexact->exact` | The exact integer of a finite inexact integer in the 61-bit range: `(inexact->exact -0.0)` is `0`.  An inexact number that is no integer, as `0.5`, is the restriction for a result that is no integer, one outside the range the restriction for the range, and an infinity or a NaN the restriction for a number outside the profile.  An exact argument is its own result | §6.5.5, §6.5.3 |
| `eqv?`, `eq?`, and the comparisons of `memv`, `memq`, `assv`, `assq`, and `case` on inexact numbers | Two inexact numbers are the same object when their bits are equal or both are NaNs: `(eqv? 0.0 -0.0)` is `#f` and `(eqv? +nan.0 (/ 0. 0.))` is `#t`.  An exact and an inexact number are never the same: `(eqv? 2 2.0)` is `#f` | The user's decision of 2026-11-29, the rule of R6RS §11.5 and R7RS §6.1, and a departure from the text of R4RS §6.2, under which `eqv?` of two inexact numbers is `=`, so that `(eqv? 0.0 -0.0)` would be `#t` and `(eqv? +nan.0 +nan.0)` `#f` |
| `integer?`, `rational?`, `real?`, `complex?`, `number?` of an inexact number | `integer?` is `#t` for a finite value with an integral value, `rational?` for a finite value, and the others for every value | §6.5.5 |
| `sqrt` of an exact integer | The exact root of a nonnegative square, `(sqrt 16)` is `4`; otherwise `f64.sqrt` of the converted argument, `(sqrt 2)` is `1.4142135623730951`.  A negative exact integer, whose root is complex, is the restriction for a number outside the profile | §6.5.5, §6.5.3 |
| `sqrt` of an inexact number | `f64.sqrt`, the correctly rounded root, `-0.0` for `-0.0`; a negative argument is the restriction for a number outside the profile | §6.5.5, §6.5.3 |
| `expt` of exact integers | For an exponent of 0 or more, the exact power, `(expt 0 0)` is 1, and the restriction for a power outside the range.  For a negative exponent, the exact power of 1 and −1, a division by zero for 0, and the restriction for a result that is no integer for any other base | §6.5.5, §6.5.3 |
| `expt` with an inexact argument | The library's `pow` of the converted arguments: `(expt 0.0 0)` is `1.0` and `(expt -2.0 3)` is `-8.0`.  A negative base with an exponent that is no integer and no NaN, as in `(expt -8.0 0.5)` and `(expt -2.0 +inf.0)`, is the restriction for a number outside the profile | §6.5.5, §6.5.3 |
| `exp`, `log`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan` with one or two arguments | The library's function on the converted arguments, an inexact result for every argument: `(exp 0)` is `1.0` and `(log 0)` and `(log -0.0)` are `-inf.0`.  An argument whose value is complex, a negative argument of `log` and an argument of `asin` or `acos` beyond 1 in magnitude, as in `(log -1)` and `(asin 2)`, is the restriction for a number outside the profile, for exact and inexact arguments alike.  A NaN argument gives `+nan.0`.  `(atan y x)` is the library's `atan2 y x` | §6.5.5, §6.5.3; R4RS marks these procedures as not essential |
| The extras `exp2`, `exp10`, `expm1`, `log2`, `log10`, `log1p`, `sinpi`, `cospi`, `tanpi`, `sinh`, `cosh`, `tanh`, `asinh`, `acosh`, `atanh`, `erf`, `j0`, `j1`, `y0`, and `y1` | The library's function of the same name on the converted argument, an inexact result for every argument: `(log2 8)` is `3.0` and `(atanh 1)` is `+inf.0`.  An argument whose value is complex, a negative argument of `log2`, `log10`, `y0`, and `y1`, an argument of `log1p` below −1, of `acosh` below 1, and of `atanh` beyond 1 in magnitude, as in `(log1p -2)` and `(y0 -1)`, is the restriction for a number outside the profile.  A pole keeps the library's value: `(y0 0)` is `-inf.0`, and `(tanpi 0.5)` is `+inf.0`.  A NaN argument gives `+nan.0`, and an infinite argument of `sinpi`, `cospi`, and `tanpi` gives `+nan.0`, as `sin` of an infinity does.  Each function's accuracy theorem holds on the domain that its row of the index states; the bounds of the Bessel functions are absolute errors in units of `2^-53` times a modulus, and those of `jn` and `yn` exclude `2 ≤ \|x\| < 2^302` with `\|n\| > \|x\|/2` | none; procedures of §6 of [the library's index](../../index.md#6-elementary-and-special-functions) |
| `(jn n x)`, `(yn n x)` | The library's `jn` and `yn` of the order `n`, an exact integer in the range of C's `int`, from −2^31 to 2^31 − 1, and the converted argument `x`.  An inexact order, even an integral one, and an `x` that is no number are errors for the wrong type, an order outside the range the restriction for the range, and for `yn` a negative `x` the restriction for a number outside the profile, in that order of tests.  A call with a large order runs the library's recurrence over the order in one step of the machine, so `(jn 2147483647 1)` takes about 2^31 passes of a loop, which the fuel does not count | none; as the row above |

Scheme observes no bits of a NaN.  Every NaN is written `+nan.0`, `eqv?` makes every NaN the same, every comparison with a NaN is `#f`, `inexact->exact` rejects it, and no procedure returns the bits of a value.  The reference semantics has one NaN, since Lean's model of binary64 has one, and the executable interpreter's objects hold whatever NaN bits its operations produce: the canonical NaN `0x7FF8000000000000` in native Lean, whose `Float.toBits` returns it for every NaN, and in the WebAssembly module under the deterministic floating-point profile, which the C Wasmtime host provides by enabling Cranelift's NaN canonicalization.  No outcome depends on which NaN an object holds.

## Syntax and data

| Choice | Clause |
|---|---|
| Identifiers are folded to lower case when read.  Characters and strings keep their case. | §2, §6.4 |
| The syntactic keywords of §2.1 are reserved, and a binding or a reference of one as a variable is a syntax error. | §2.1, §7.1.1 |
| Characters are ASCII.  The character names are `space` and `newline`, in any case. | §6.6, §7.1.1 |
| Whitespace is space, line feed, tab, carriage return, and form feed.  A byte above 127 outside a comment, or a control byte other than whitespace outside a comment, a string, and a character, is a read error. | §2.2, §6.6 |
| A token that begins with a digit, with `+`, `-`, or `.` and is no peculiar identifier, or with `#` and one of the letters `b o d x e i`, is a numeral.  A numeral of prefixes, an optional sign, and digits of its radix denotes an exact integer, or with `#i` an inexact one, and the decimal numerals of radix 10 and the names `+inf.0`, `-inf.0`, `+nan.0`, and `-nan.0` denote inexact numbers, as the section on numbers states.  Any other numeral whose bytes are digits of its radix, `#`, `.`, `/`, `+`, `-`, `@`, or one of the letters `e s f d l i` reports the implementation restriction for numbers outside the profile, and a numeral with another byte is a read error. | §6.5.3, §6.5.4, §7.1.1 |
| `#f` is the only false value.  The empty list is true and distinct from `#f`. | §3.2, §6.1 |
| The operator of a call is evaluated first, and then the operands from left to right, in every call. | §4.1.3 |
| `letrec` follows the rewrite rule of §7.3: every location of the group is bound to the undefined marker, every initializer is evaluated into a fresh temporary, and then each value is assigned before the body. | §4.2.2, §7.3 |
| Every derived form follows its rewrite rule of §7.3, with temporaries that no source identifier can name and with `memv` as the standard procedure, which no binding can capture. | §7.3 |
| `(letrec () body)` is `(let () body)`, since the rule's second `let` would have no body. | §7.3 |
| Quasiquote builds a fresh pair for every pair of a list template and a fresh vector for every vector template, and its introduced calls of `cons`, `list`, `append`, and `list->vector` name the standard procedures, which no binding can capture. | §4.2.6, §7.1.4 |
| The symbols `quasiquote`, `unquote`, and `unquote-splicing` in a template position other than those of §7.1.4 are a syntax error. | §4.2.6 |
| Quoted constants and the program's text are immutable, and storing into them is an error. | §3.5, §4.1.2 |
| A quoted constant denotes one object for every evaluation of its quotation. | §4.1.2 |
| A program is read whole before any form runs, so a read error ends the run before any evaluation.  Each top-level form is expanded when the run reaches it, so a syntax error ends the run at that form. | §5.1 |
| A top-level `begin` whose forms are all definitions is the sequence of those definitions.  Any other `begin` is an expression. | §5.2, §7.1.5 |
| A top-level definition of a bound variable assigns it, and one of an unbound variable binds a fresh location. | §5.2.1 |
| The value of a program is the value of its last form, and a definition's value is the unspecified value. | §5.1 |

## Procedures and control

| Choice | Clause |
|---|---|
| `call-with-current-continuation` and `call/cc` are bound to one procedure value, and both bindings can be passed, applied, assigned, or shadowed. | §6.9 |
| An escape procedure has unlimited extent and accepts one argument. | §6.9, §7.2 |
| A call of a procedure with a rest parameter stores fresh pairs for the surplus arguments, also when `apply` supplies them from a list. | §4.1.4, §6.9 |
| `map` calls its procedure on the elements from left to right, and `for-each` does as §6.9 requires. | §6.9 |
| `map` and `for-each` signal an error when a list ends before another or is not a proper list, after the calls of the earlier elements. | §6.9, §1.3.2 |
| An empty vector or string is a distinct object, so `eqv?` of two of them is `#f`. | §6.2 |
| `length`, `reverse`, `append`, `list-ref`, `memq`, `memv`, `assq`, `assv`, `list->vector`, and `apply` signal an error for an argument that must be a list and is no proper list, a circular list included, and `assq` and `assv` for an element of the list that is no pair.  `map`, `for-each`, `apply`, and `call-with-current-continuation` signal an error for a first argument that is no procedure before any call. | §6.3, §6.9, §1.3.2 |
| `eq?` and `eqv?` agree on every value of this profile, inexact numbers included. | §6.2 |

## Errors and outcomes

Every error situation that the interpreter can detect is signalled, including those that the report calls only "an error", which §1.3.2 permits.  The report's required signals are a subset of these.  A run ends with one of the outcomes below, and the executable's result is a status byte followed by text.  The text of a value is its external representation as `write` produces it, with `#<procedure>` for a procedure and `#<unspecified>` for the unspecified value, which have no standard representation (§3.3).

| Status | Outcome | Text |
|---|---|---|
| 0 | Value | The value's external representation |
| 1 | Read error | The kind and the byte offset at which the reader detected it |
| 2 | Syntax error | The kind of the malformed form |
| 3 | Error | The kind, with an irritant for an unbound variable |
| 4 | Implementation restriction | The kind |
| 5 | Out of space | None |
| 6 | Fuel exhausted | None |
| 7 | Output limit | None |

The reference semantics has no bound on its store and no fuel in its rules, so its outcomes are those of statuses 0 to 4, and a run that reaches none of them diverges.  The executable adds statuses 5 to 7 for its arena, its step budget, and its output buffer.  The output buffer holds at least the status byte, so a size of 0 bytes counts as 1, and an outcome whose bytes do not fit the buffer, a value's text or an error's, gives status 7 alone, so that every result starts with its status byte.
