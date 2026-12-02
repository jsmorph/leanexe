# The profile's choices

R4RS leaves some behavior to the implementation, permits restrictions, and calls some situations errors without requiring their detection.  This document states the choices of this interpreter, each beside the clause that permits it.  The reference semantics of `Demos/Scheme/Semantics/` defines each choice, and the executable machine implements the same choice, so a test can compare their outcomes byte for byte.  [The clause inventory](inventory.md) lists the essential features and their status.

## Numbers

The profile implements exact integers and no other numbers.  §6.5.3 permits an implementation to support a coherent subset of the numerical tower and a limited range of each type, and it requires exact integers throughout the range of indexes and lengths.  The supported range is the signed 61-bit range from −2^60 to 2^60 − 1, which contains every length and index that the heap can hold.  The reference semantics computes every numeric procedure over Lean's `Int`, and a separate predicate, `Numeric.Profile.representable`, decides whether an exact result lies in the range.  A result or a numeral outside the range ends the run with an implementation restriction, which §1.3.2 and §6.5.3 permit.  A later profile with integers of any size replaces the predicate and the machine's numeric layer, and it changes no rule of the semantics.

| Situation | Outcome | Clause |
|---|---|---|
| An exact result in the range | The result, even when an intermediate machine word would overflow, as in `(+ 1152921504606846975 1 -1)` | §6.5.3 |
| An exact integer result outside the range | Implementation restriction | §6.5.3, §1.3.2 |
| `(/ n1 n2)` whose quotient is an integer | The quotient, so `(/ 12 4)` is 3 | §6.5.5 |
| `(/ n1 n2)` whose quotient is no integer, such as `(/ 1 2)` | Implementation restriction | §6.5.3 |
| Division by zero in `/`, `quotient`, `remainder`, or `modulo` | Error | §6.5.5, §1.3.2 |
| A numeral with a fraction, a decimal point, an exponent, the prefix `#i`, or a complex part | Implementation restriction | §6.5.3, §6.5.4 |
| A numeral with the prefix `#e` | The exact integer it denotes, when it denotes one | §6.5.4 |
| `quotient`, `remainder`, `modulo` | Truncated quotient, remainder with the sign of the dividend, and modulo with the sign of the divisor | §6.5.5 |
| `exact?` and `inexact?` | `#t` and `#f` for every number | §6.5.5 |
| `number?`, `complex?`, `real?`, `rational?`, `integer?` | `#t` exactly for numbers | §6.5.5 |
| `floor`, `ceiling`, `truncate`, `round` | The argument | §6.5.5 |

## Syntax and data

| Choice | Clause |
|---|---|
| Identifiers are folded to lower case when read.  Characters and strings keep their case. | §2, §6.4 |
| The syntactic keywords of §2.1 are reserved, and a binding or a reference of one as a variable is a syntax error. | §2.1, §7.1.1 |
| Characters are ASCII.  The character names are `space` and `newline`, in any case. | §6.6, §7.1.1 |
| Whitespace is space, line feed, tab, carriage return, and form feed.  A byte above 127 outside a comment, or a control byte other than whitespace outside a comment, a string, and a character, is a read error. | §2.2, §6.6 |
| A token that begins with a digit, with `+`, `-`, or `.` and is no peculiar identifier, or with `#` and one of the letters `b o d x e i`, is a numeral.  A numeral of prefixes, an optional sign, and digits of its radix denotes an exact integer, unless a prefix is `#i`.  Any other numeral whose bytes are digits of its radix, `#`, `.`, `/`, `+`, `-`, `@`, or one of the letters `e s f d l i` reports the implementation restriction for numbers outside the profile, and a numeral with another byte is a read error. | §6.5.3, §6.5.4, §7.1.1 |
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
| `eq?` and `eqv?` agree on every value of this profile. | §6.2 |

## Characters, strings, symbols, and vectors

| Choice | Clause |
|---|---|
| The characters are the 128 ASCII codes.  `integer->char` of an integer outside 0 to 127 is an error of the wrong type. | §6.6 |
| `char-alphabetic?` holds for the 52 ASCII letters, `char-numeric?` for the 10 digits, `char-whitespace?` for space, tab, line feed, form feed, and carriage return, `char-upper-case?` for `A` to `Z`, and `char-lower-case?` for `a` to `z`.  `char-upcase` and `char-downcase` change the letters alone. | §6.6 |
| The comparisons of characters and strings follow the ASCII codes, and a string that is a proper prefix of another comes first.  The `-ci` comparisons fold the upper-case letters to lower case first, as the reader folds identifiers, so `(char-ci<? #\Z #\_)` is `#f`. | §6.6, §6.7 |
| `make-string`, `string`, `list->string`, `substring`, `string-append`, and `number->string` return fresh mutable strings.  `symbol->string` returns a fresh immutable string at each call, so `string-set!` on it is an error and two of its results for one symbol are not `eqv?`. | §6.4, §6.7 |
| `(make-string k)` holds `k` spaces.  `(make-vector k)` holds `k` unspecified values, and `(make-vector k fill)`, which is not essential, is an error of arity. | §6.7, §6.8 |
| `string->symbol` keeps the case of the string's bytes, and the symbol is interned with the symbols of the program's text: `(string->symbol "car")` is the symbol `car`, and `(string->symbol "Car")` is a different symbol, which `write` writes as its bytes. | §6.4 |
| `number->string` writes an exact integer's digits, with the letters `a` to `f` above 9, after a minus sign when it is negative, and with no prefix.  The radix of `number->string` and `string->number` must be the exact integer 2, 8, 10, or 16, and another radix is an error of the wrong type. | §6.5.6 |
| `string->number` returns `#f` for a string that is no numeral of §7.1.1 in its radix, which a prefix of the string overrides, and for a numeral the value that the reader gives it: an exact integer for prefixes, an optional sign, and digits, unless a prefix is `#i`, and the implementation restriction for an integer outside the range and for every other numeral, such as `1.5`, `1/2`, `1#`, `+i`, `#i5`, or `#e1.0`, as the reader reports it in a program's text. | §6.5.6, §6.5.3 |
| `equal?` compares two pairs by their cars and then their cdrs, two vectors of the same length by their elements in order, and two strings by their characters, and any other values, or values that `eqv?` holds for, by `eqv?`, which holds for two unspecified values, so `(equal? (make-vector 2) (make-vector 2))` is `#t`.  It compares one pair of values at each step, so `equal?` of two circular structures that agree at every comparison does not end, as §6.2 permits: the executable reports *fuel exhausted* or *out of space*.  `(equal? c c)` is `#t` for any `c`, since `eqv?` holds. | §6.2 |
| `member` and `assoc` check their list as `memv` and `assv` do, an error for an improper or circular list and for `assoc` an element that is no pair, before the first comparison. | §6.3 |
| A procedure of strings or vectors signals an argument of the wrong type first, then an index out of range, then a store into an immutable object, so `(string-set! "abc" 5 #\x)` is an index out of range.  A negative length of `make-string` or `make-vector` is an argument of the wrong type, and a negative index is an index out of range. | §6.7, §6.8, §1.3.2 |

## Input and output

| Choice | Clause |
|---|---|
| The current input port and the current output port are the console's, and no other port exists yet; a call of an input or output procedure with a port argument signals an error, since no value is a port. | §6.10.1 |
| The export `run` has an empty console input, so `read`, `read-char`, and `peek-char` return the end-of-file object, and its result holds the program's output after the status byte and before the outcome's text. | §6.10.2, §6.10.3 |
| A session of the engine sends each call of an output procedure to its host as one write request, and the call returns when the host has written every byte of it, so the bytes of a call that fails are the prefix that the host reports. | §6.10.3 |
| The bytes of one call of an output procedure must fit the output buffer, and for `run` the output and the outcome's text together; otherwise the outcome is *output limit*. | §6.10.3, §1.3.2 |
| A byte above 127 in the console input is a read error at its offset, for `read-char` and `peek-char` as for `read`. | §6.6, §6.10.2 |
| `read` gives the data that it reads fresh mutable storage. | §6.10.2, §3.5 |
| The end-of-file object is one object, so `eqv?` of two of them is `#t`, and its written form is `#<eof>`. | §6.10.2, §3.3 |
| A write of a circular structure does not end in the reference semantics, and the executable reports *output limit* when the buffer is full. | §6.10.3 |
| An interactive session reads its forms from the console input, at the offset where the last form's reading or the last input procedure left it, and its result echo is the outcome of each form.  An error ends the form, and the next form runs in the same top-level environment; after a read error, reading goes on after the line of the error; *out of space* ends the session. | §6.10.2 |
| A fault of a session names the line and the column of its form: the innermost call, `if`, assignment, or definition under evaluation, the innermost list under expansion, or the token under reading, each counted from 1. | §1.3.2 |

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
| 8 | Host failure | `output failure` or `input failure`: the host of a session reported that a write or a read failed |

The reference semantics has no bound on its store and no fuel in its rules, so its outcomes are those of statuses 0 to 4, and a run that reaches none of them diverges.  The executable adds statuses 5 to 7 for its arena, its step budget, and its output buffer, and a session of the engine adds status 8 for its host.  A session's budget is no outcome: `runFor` returns when its budget ends, and the next call continues.  The output buffer holds at least the status byte, so a size of 0 bytes counts as 1, and an outcome whose bytes do not fit the buffer, a value's text or an error's, gives status 7 alone, so that every result starts with its status byte.
