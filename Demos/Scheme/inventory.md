# Clause inventory of R4RS's essential features

This inventory lists every form and procedure that the [Revised⁴ Report](https://standards.scheme.org/official/r4rs.pdf) marks essential, at the arities that the report marks essential, with the clause that defines it and its status in this interpreter.  §1.3.1 makes a feature essential only when its entry says so, so a non-essential arity of an essential procedure, such as `(- z1 z2 z3)` or `(apply proc arg1 … args)`, appears under its own row as outside the profile.  [The profile](profile.md) states the implementation choices that the report leaves open, each with its clause, and [the journal](devnotes.md) records the stages of the work.

A status of *implemented and tested* marks a feature of milestones 1 and 2 that the reference semantics of `Demos/Scheme/Semantics/` and the executable machine of `Demos/Scheme/Machine/`, compiled by the verified compiler, implement, and that the programs of its Cases column test: the reference semantics by the theorem below, and the machine in native Lean and in the compiled module by the case executable `verified-cases-scheme`.  The Reference column names the definitions of the namespace `Demos.Scheme.Semantics` that implement the feature, the Machine column those of the namespace `Demos.Scheme.Machine` of the executable machine, and the Cases column the programs of the corpus `Demos.Scheme.Corpus.all` that test it.  The theorem `corpus_outcomes` of `Demos/Scheme/Semantics/CorpusCheck.lean` states that the reference semantics gives every program of the corpus its expected outcome, which the corpus states by hand.  A status of *milestone 4* assigns the feature to the complete language of the design's fourth milestone.  The report's syntax keywords `=>`, `delay`, `do`, `let*`, and `else` in a position other than a final clause belong to non-essential forms, and the reserved-keyword rule of §2.1 still applies to them.

## Syntax

| Form | Clause | Status | Reference | Machine | Cases |
|---|---|---|---|---|---|
| Variable reference | §4.1.1 | Implemented and tested | `expand`, `step` on `.var` | `expandStep`, `varCode` | `shared-cell`, `unbound`, `letrec-undefined` |
| `(quote datum)`, `'datum` | §4.1.2 | Implemented and tested | `expand`, `allocExpr` | `expandForm` | `dotted-data`, `quoted-vector`, `immutable-literal` |
| Self-evaluating constants: booleans, numbers, characters, strings | §4.1.2 | Implemented and tested | `expand` | `expandStep` | `string-char`, `range-max` |
| Procedure call `(operator operand …)` | §4.1.3 | Implemented and tested | `step`, `Frame.fn`, `Frame.arg` | `expandStep`, `startList`, `evalStep`, `returnStep`, `applyClosure` | `operand-order`, `operator-first`, `not-procedure`, `arity` |
| `(lambda formals body)`, with formals `(var …)`, `var`, and `(var … . var)` | §4.1.4 | Implemented and tested | `expand`, `lambdaFormals`, `bindArgs` | `expandLambda`, `parseFormals`, `lambdaDone`, `applyClosure` | `apply-rest-fresh`, `fresh-reentry`, `duplicate`, `arity` |
| `(if test consequent alternate)` | §4.1.5 | Implemented and tested | `expand`, `Frame.branch` | `expandIf`, `evalStep` | `repeated-escape`, `one-armed-if` |
| `(set! var expression)` | §4.1.6 | Implemented and tested | `expand`, `Frame.assign` | `expandSet`, `returnStep` | `shared-cell`, `set-unbound` |
| `(cond clause …)`, with `(test expression …)`, `(test)`, and a final `(else expression …)` | §4.2.1, §7.3 | Implemented and tested | `expandCond` | `expandCondStep` | `cond-test-clause`, `else-misplaced` |
| `(case key clause …)`, with a final `else` clause | §4.2.1, §7.3 | Implemented and tested | `expandCase` | `expandCase`, `caseClause`, `caseBody` | `case-capture`, `case-else`, `case-none`, `duplicate-case` |
| `(and test …)` | §4.2.1, §7.3 | Implemented and tested | `expandAnd`, `andCore` | `expandOrAnd`, `andCore` | `and-temporaries`, `and-once`, `or-and-empty` |
| `(or test …)` | §4.2.1, §7.3 | Implemented and tested | `expandOr`, `orCore` | `expandOrAnd`, `orCore` | `or-42`, `or-temporaries`, `or-once`, `or-and-empty` |
| `(let bindings body)` | §4.2.2, §7.3 | Implemented and tested | `letCore` | `expandLet`, `startBindings` | `or-42`, `keyword-variable` |
| `(letrec bindings body)` | §4.2.2, §7.3 | Implemented and tested | `letrecCore` | `expandLetrec` | `letrec-reentry`, `letrec-staging`, `letrec-mutual`, `letrec-undefined` |
| `(begin expression …)` | §4.2.3, §7.3 | Implemented and tested | `beginCore` | `expandForm`, `beginCore` | `begin-expression` |
| `(quasiquote template)`, `` `template ``, with `unquote`, `unquote-splicing`, nesting, and vector templates | §4.2.6, §7.1.4 | Implemented and tested | `qq` | `expandQQ` | `quasiquote-capture`, `nested-quasiquote`, `quasiquote-vector`, `quasiquote-double` |
| Top-level `(define var expression)` | §5.2, §5.2.1 | Implemented and tested | `expandTop`, `Frame.define` | `topExpand`, `returnStep` | `redefinition`, `forward-global`, `define-shorthand` |
| Top-level `(begin definition …)` | §5.2, §7.1.5 | Implemented and tested | `expandTops`, `allDefinitions` | `allDefinitions`, `topWalk` | `begin-definitions`, `internal-define` |
| A program: a sequence of commands and definitions | §5.1, §7.1.5 | Implemented and tested | `start`, `prepare`, `Frame.top` | `startEval`, `topRun`, `returnStep` | `toplevel-reentry`, `empty-program` |

The forms below are not essential, and the profile omits them.

| Form | Clause |
|---|---|
| `(if test consequent)` | §4.1.5 |
| `(test => recipient)` clauses of `cond` | §4.2.1 |
| `let*` | §4.2.2 |
| `do` and named `let` | §4.2.4 |
| `delay` | §4.2.5 |
| `(define (var formals) body)` and `(define (var . formal) body)` | §5.2 |
| Internal definitions | §5.2.2 |

## External representations

| Feature | Clause | Status | Reference | Machine | Cases |
|---|---|---|---|---|---|
| Identifiers, with case folding | §2.1, §7.1.1 | Implemented and tested | `readAtom` | `readAtom`, `intern` | `case-folding` |
| Comments and whitespace | §2.2, §7.1.1 | Implemented and tested | `skipAtmosphere` | `skipAtmosphere` | `repeated-escape` |
| Booleans `#t`, `#f` | §6.1, §7.1.1 | Implemented and tested | `readHash` | `readHash` | `predicates` |
| Integers in radixes 2, 8, 10, and 16, with exactness prefixes | §6.5.4, §7.1.1 | Implemented and tested | `readNumeral` | `Numeric.readNumeral` | `radixes`, `inexact-literal`, `range-literal` |
| Decimal numerals of radix 10, with a point, an exponent of any marker, or `#` in place of digits, and the prefix `#i` | §6.5.4, §7.1.1 | Implemented and tested | `readNumeral`, `Binary64.isDecimal`, `Binary64.decimalValue`, `Binary64.exactDecimal` | `Numeric.readNumeral`, `Flonum.isDecimalB`, `Flonum.decimalBits`, `Flonum.exactDecimalB` | `decimal-literal`, `numerals`, `numeral-prefixes`, `numeral-exact-decimal`, `numeral-exact-fraction`, `numeral-exact-digits`, `numeral-exact-long-digits`, `numeral-hash-digit`, `numeral-radix-decimal`, `numeral-inexact-range` |
| The written form of inexact numbers | §6.5.6, §6.10.3 | Implemented and tested | `Binary64.write` | `emitFlonum`, `Flonum.finiteText` | `write-integral` to `write-converted-sum`, `zero-written`, `infinities`, `nan` |
| Characters `#\x`, `#\space`, `#\newline` | §6.6, §7.1.1 | Implemented and tested | `readChar` | `readChar` | `string-char`, `bad-char` |
| Strings with `\"` and `\\` | §6.7, §7.1.1 | Implemented and tested | `readString` | `readString` | `string-char` |
| Lists, dotted lists, and vectors | §6.3, §6.8, §7.1.2 | Implemented and tested | `readList`, `readVector` | `readStep`, `readClose`, `deliver` | `dotted-data`, `bad-dot`, `incomplete`, `unexpected-close` |
| Abbreviations `'`, `` ` ``, `,`, `,@` | §6.3, §7.1.2 | Implemented and tested | `abbreviated` | `readStep`, `deliver` | `quasiquote-quote` |

## Procedures

| Procedures | Arities | Clause | Status | Reference | Machine | Cases |
|---|---|---|---|---|---|---|
| `not`, `boolean?` | 1 | §6.1 | Implemented and tested | `applySimple` | `applySimple` | `not`, `predicates` |
| `eqv?`, `eq?` | 2 | §6.2 | Implemented and tested | `eqv` | `applySimple`, `Flonum.eqvWord` | `callcc-names`, `empty-vectors`, `signed-zero`, `nan`, `memv-assv-flonum` |
| `equal?` | 2 | §6.2 | Milestone 4 | | | |
| `pair?`, `car`, `cdr`, `null?`, `list?`, `length`, `reverse` | 1 | §6.3 | Implemented and tested | `applySimple` | `applySimple`, `properLength` | `cycle-list`, `length-reverse`, `predicates` |
| `cons`, `set-car!`, `set-cdr!`, `list-ref`, `memq`, `memv`, `assq`, `assv` | 2 | §6.3 | Implemented and tested | `applySimple`, `memFind`, `assFind` | `applySimple`, `memFind`, `assFind` | `alias-mutation`, `list-ref`, `list-ref-range`, `member-assoc` |
| `caar` through `cddddr`, the 28 compositions of two to four `car`s and `cdr`s | 1 | §6.3 | Implemented and tested | `cxrNames`, `cxrWalk` | `cxrWalk` | `cxr` |
| `list`, `append` | 0 or more | §6.3 | Implemented and tested | `State.list`, `applySimple` | `applySimple`, `appendLists` | `append` |
| `member`, `assoc` | 2 | §6.3 | Milestone 4 | | | |
| `symbol?`, `symbol->string`, `string->symbol` | 1 | §6.4 | Milestone 4 | | | |
| `number?`, `complex?`, `real?`, `rational?`, `integer?`, `exact?`, `inexact?` | 1 | §6.5.5 | Implemented and tested | `applyNumeric`, `Numeric.eval`, `Binary64.predicate`, `Binary64.eval` | `Numeric.compute`, `Flonum.inexact` | `predicates`, `numeric-types`, `numeric-types-numbers`, `numeric-predicates`, `contagion-exactness` |
| `=`, `<`, `>`, `<=`, `>=` | 2 or more | §6.5.5 | Implemented and tested | `Numeric.chain`, `Binary64.chain`, `Binary64.cmp` | `Numeric.chainHolds`, `Flonum.chainCmp`, `Flonum.cmpWords` | `comparisons`, `exact-comparison`, `comparison-transitive`, `nan` |
| `zero?`, `positive?`, `negative?`, `odd?`, `even?`, `abs` | 1 | §6.5.5 | Implemented and tested | `Numeric.eval`, `Binary64.eval` | `Numeric.compute`, `Flonum.inexact` | `parity`, `subtraction`, `abs-overflow`, `signed-zero`, `integer-operations`, `parity-type` |
| `max`, `min` | 1 or more | §6.5.5 | Implemented and tested | `Numeric.eval`, `Binary64.eval` | `Numeric.compute`, `Flonum.foldArgs` | `max-min`, `max-min-zero-nan`, `integer-operations` |
| `+`, `*` | 0 or more | §6.5.5 | Implemented and tested | `Numeric.eval`, `numResult`, `Binary64.eval` | `Numeric.sum`, `Numeric.product`, `Flonum.foldArgs` | `sum-cancel`, `sum-overflow`, `product-zero`, `product-overflow`, `contagion-values`, `sum-order`, `write-sum` |
| `-`, `/` | 1 or 2 | §6.5.5 | Implemented and tested | `Numeric.eval`, `Numeric.divide`, `Binary64.eval` | `Numeric.compute`, `Numeric.divide`, `Flonum.inexact` | `subtraction`, `subtraction-three`, `divide-exact`, `divide-rational`, `divide-zero`, `divide-one`, `contagion-values`, `infinities` |
| `quotient`, `remainder`, `modulo` | 2 | §6.5.5 | Implemented and tested | `Numeric.eval`, `Binary64.eval` | `Numeric.compute`, `Flonum.exactOp` | `division-signs`, `quotient-overflow`, `integer-operations`, `integer-operation-type`, `integer-operation-range`, `integer-operation-zero` |
| `gcd`, `lcm` | 0 or more | §6.5.5 | Implemented and tested | `Numeric.eval`, `Binary64.eval` | `Numeric.compute`, `Numeric.gcdWord`, `Flonum.exactOp` | `gcd-lcm`, `integer-operations` |
| `floor`, `ceiling`, `truncate`, `round` | 1 | §6.5.5 | Implemented and tested | `Numeric.eval`, `Binary64.roundIntegral` | `Numeric.compute`, `Flonum.roundBits` | `rounding`, `rounding-inexact`, `rounding-zero-sign`, `rounding-special` |
| `number->string`, `string->number` | 1 or 2 | §6.5.6 | Milestone 4 | | | |
| `char?`, `char-alphabetic?`, `char-numeric?`, `char-whitespace?`, `char-upper-case?`, `char-lower-case?`, `char->integer`, `integer->char`, `char-upcase`, `char-downcase` | 1 | §6.6 | Milestone 4 | | | |
| `char=?`, `char<?`, `char>?`, `char<=?`, `char>=?`, `char-ci=?`, `char-ci<?`, `char-ci>?`, `char-ci<=?`, `char-ci>=?` | 2 | §6.6 | Milestone 4 | | | |
| `string?`, `string-length`, `string->list`, `list->string` | 1 | §6.7 | Milestone 4 | | | |
| `make-string` | 1 or 2 | §6.7 | Milestone 4 | | | |
| `string` | 0 or more | §6.7 | Milestone 4 | | | |
| `string-ref` | 2 | §6.7 | Milestone 4 | | | |
| `string-set!`, `substring` | 3 | §6.7 | Milestone 4 | | | |
| `string=?`, `string<?`, `string>?`, `string<=?`, `string>=?`, `string-ci=?`, `string-ci<?`, `string-ci>?`, `string-ci<=?`, `string-ci>=?` | 2 | §6.7 | Milestone 4 | | | |
| `string-append` | 0 or more | §6.7 | Milestone 4 | | | |
| `vector?`, `list->vector` | 1 | §6.8 | Implemented and tested | `applySimple` | `applySimple`, `listToVector` | `predicates`, `list-to-vector`, `quasiquote-vector` |
| `make-vector`, `vector-length`, `vector->list` | 1 | §6.8 | Milestone 4 | | | |
| `vector` | 0 or more | §6.8 | Milestone 4 | | | |
| `vector-ref` | 2 | §6.8 | Milestone 4 | | | |
| `vector-set!` | 3 | §6.8 | Milestone 4 | | | |
| `procedure?` | 1 | §6.9 | Implemented and tested | `applySimple` | `applySimple` | `predicates` |
| `apply` | 2 | §6.9 | Implemented and tested | `applyPrim` | `applyPrim` | `apply-rest-fresh`, `callcc-through-apply` |
| `map`, `for-each` | 2 or more | §6.9 | Implemented and tested | `mapNext`, `forEachNext` | `applyPrim`, `mapNext`, `carsAndCdrs` | `map-reentry`, `map-order`, `map-lists`, `map-unequal`, `for-each` |
| `call-with-current-continuation`, with the alias `call/cc` | 1 | §6.9 | Implemented and tested | `applyPrim`, `Proc.escape` | `applyPrim`, `applyStep` | `repeated-escape`, `letrec-reentry`, `toplevel-reentry`, `escape-arity` |
| `call-with-input-file`, `call-with-output-file` | 2 | §6.10.1 | Milestone 4 | | | |
| `input-port?`, `output-port?`, `open-input-file`, `open-output-file`, `close-input-port`, `close-output-port`, `eof-object?` | 1 | §6.10.1, §6.10.2 | Milestone 4 | | | |
| `current-input-port`, `current-output-port` | 0 | §6.10.1 | Milestone 4 | | | |
| `read`, `read-char`, `peek-char`, `newline` | 0 or 1 | §6.10.2, §6.10.3 | Milestone 4 | | | |
| `write`, `display`, `write-char` | 1 or 2 | §6.10.3 | Milestone 4 | | | |
| `load` | 1 | §6.10.4 | Milestone 4 | | | |

R4RS marks the procedures below as not essential, and the profile implements them in the family of binary64 floating point, with the reference definitions of `Demos/Scheme/Semantics/Float.lean`, `Flonum.result`, and the machine's of `Demos/Scheme/Machine/Float.lean`, `Flonum.applyFlonum` and `Flonum.callStep`.  The elementary functions are the library's functions that the column names, so the library's accuracy theorems apply to them.  The case executable also compares each elementary function with the reference on the library's own test inputs.

| Procedures | Arities | Clause | Status | Library function | Cases |
|---|---|---|---|---|---|
| `exact->inexact`, `inexact->exact` | 1 | §6.5.5 | Implemented and tested, an extra | | `exactness-conversion`, `exact-to-inexact-rounding`, `inexact-to-exact-fraction`, `inexact-to-exact-infinity`, `inexact-to-exact-nan`, `inexact-to-exact-range`, `exactness-type` |
| `exp`, `log` | 1 | §6.5.5 | Implemented and tested, an extra | `Exp.exp`, `Log.log` | `elementary-values`, `elementary-type` |
| `sin`, `cos`, `tan` | 1 | §6.5.5 | Implemented and tested, an extra | `Trig.sin`, `Trig.cos`, `Tan.tan` | `elementary-values` |
| `asin`, `acos` | 1 | §6.5.5 | Implemented and tested, an extra | `Asin.asin`, `Asin.acos` | `elementary-values` |
| `atan` | 1 or 2 | §6.5.5 | Implemented and tested, an extra | `Atan.atan`, `Atan.atan2` | `elementary-values`, `atan-type`, `atan-arity` |
| `sqrt` | 1 | §6.5.5 | Implemented and tested, an extra | `Float.sqrt`, the operation `f64.sqrt` | `sqrt-exact`, `sqrt-negative`, `elementary-values` |
| `expt` | 2 | §6.5.5 | Implemented and tested, an extra | `Pow.pow` | `expt-exact`, `expt-range`, `expt-range-large`, `expt-fraction`, `expt-zero-negative`, `expt-inexact`, `expt-arity` |
| `exp2`, `exp10`, `expm1` | 1 | none | Implemented and tested, an extra | `Exp2.exp2`, `Exp2.exp10`, `Tanh.expm1` | `extras-exact`, `extras-special`, `extras-ranges` |
| `log2`, `log10`, `log1p` | 1 | none | Implemented and tested, an extra | `Log2.log2`, `Log10.log10`, `Log1p.log1p` | `extras-exact`, `extras-special`, `extras-ranges`, `log2-complex`, `log10-complex`, `log1p-complex` |
| `sinpi`, `cospi`, `tanpi` | 1 | none | Implemented and tested, an extra | `Sinpi.sinpi`, `Sinpi.cospi`, `Sinpi.tanpi` | `extras-exact`, `extras-special`, `extras-ranges` |
| `sinh`, `cosh`, `tanh` | 1 | none | Implemented and tested, an extra | `Sinh.sinh`, `Sinh.cosh`, `Tanh.tanh` | `extras-exact`, `extras-special`, `extras-ranges`, `sinh-arity` |
| `asinh`, `acosh`, `atanh` | 1 | none | Implemented and tested, an extra | `Asinh.asinh`, `Asinh.acosh`, `Asinh.atanh` | `extras-special`, `extras-ranges`, `acosh-complex`, `atanh-complex` |
| `erf` | 1 | none | Implemented and tested, an extra | `Erf.erf` | `extras-exact`, `extras-special`, `extras-ranges`, `extras-type` |
| `j0`, `j1`, `y0`, `y1` | 1 | none | Implemented and tested, an extra | `Bessel.j0`, `Bessel.j1`, `Bessel.y0`, `Bessel.y1` | `extras-exact`, `extras-special`, `extras-ranges-bessel`, `y0-complex`, `y1-complex` |
| `jn`, `yn` | 2 | none | Implemented and tested, an extra | `Bessel.jn`, `Bessel.yn` | `extras-special`, `extras-ranges-bessel`, `yn-complex`, `jn-order-type`, `jn-order-range`, `yn-order-range`, `yn-order-before-domain`, `jn-argument-type`, `jn-arity` |

The extras of the rows from `exp2` on are the functions of §6 of [leanexe's index](../../index.md#6-elementary-and-special-functions) under their library names, which R4RS does not define.  The index's `erfc`, `tgamma`, `lgamma`, and `lgammaR` are not implemented: the verified compiler names each listed function's generated declarations by the last component of its name, and the helpers of `Erfc`, `Tgamma`, `Lgamma`, and `Bessel` share such components, `entry` among them, so that one compile of the module can list the helpers of only one of the four, as [the journal](devnotes.md#extras) records.

The rows of track C, the decimal numerals, the written form of inexact numbers, the inexact arguments of the procedures of §6.5.5, and these extras, are tested on the reference semantics by the corpus check in the kernel and on the machine in native Lean by the case executable.  Their test on the compiled module waits for the compile of an integration round.

The alias `call/cc` is no R4RS name.  The design asks for it, and it is an ordinary top-level binding to the same procedure value as `call-with-current-continuation`.  The non-essential arities and procedures that the profile omits include `(- z1 z2 z3 …)`, `(/ z1 z2 z3 …)`, `(apply proc arg1 … args)`, `(make-vector k fill)`, `list-tail`, `string-copy`, `string-fill!`, `vector-fill!`, `force`, `char-ready?`, `with-input-from-file`, `with-output-to-file`, `transcript-on`, `transcript-off`, and the procedures of §6.5.5 on rationals and complex numbers, `numerator`, `denominator`, `rationalize`, `make-rectangular`, `make-polar`, `real-part`, `imag-part`, `magnitude`, and `angle`.
