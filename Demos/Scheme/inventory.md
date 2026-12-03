# Clause inventory of R4RS's essential features

This inventory lists every form and procedure that the [Revised⁴ Report](https://standards.scheme.org/official/r4rs.pdf) marks essential, at the arities that the report marks essential, with the clause that defines it and its status in this interpreter.  §1.3.1 makes a feature essential only when its entry says so, so a non-essential arity of an essential procedure, such as `(- z1 z2 z3)` or `(apply proc arg1 … args)`, appears under its own row as outside the profile.  [The profile](profile.md) states the implementation choices that the report leaves open, each with its clause, and [the journal](devnotes.md) records the stages of the work.

A status of *implemented and tested* marks a feature of milestones 1 and 2, or a data procedure of milestone 4, that the reference semantics of `Demos/Scheme/Semantics/` and the executable machine of `Demos/Scheme/Machine/`, compiled by the verified compiler, implement, and that the programs of its Cases column test: the reference semantics by the theorem below, and the machine in native Lean and in the compiled module by the case executable `verified-cases-scheme`.  The Reference column names the definitions of the namespace `Demos.Scheme.Semantics` that implement the feature, the Machine column those of the namespace `Demos.Scheme.Machine` of the executable machine, and the Cases column the programs of the corpus `Demos.Scheme.Corpus.all` that test it.  The theorem `corpus_outcomes` of `Demos/Scheme/Semantics/CorpusCheck.lean` states that the reference semantics gives every program of the corpus its expected outcome, which the corpus states by hand.  For the data procedures of milestone 4, the case executable has run in native Lean, and the cases on the compiled module wait for the next integration round's compile.  A status of *milestone 4* assigns the feature to the complete language of the design's fourth milestone.  The report's syntax keywords `=>`, `delay`, `do`, `let*`, and `else` in a position other than a final clause belong to non-essential forms, and the reserved-keyword rule of §2.1 still applies to them.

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
| A program: a sequence of commands and definitions | §5.1, §7.1.5 | Implemented and tested | `start`, `prepare`, `Frame.top` | `prepStart`, `prepNext`, `prepAdd`, `prepError`, `startEval`, `returnStep` | `toplevel-reentry`, `empty-program` |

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
| Integers in radixes 2, 8, 10, and 16, with exactness prefixes | §6.5.4, §7.1.1 | Implemented and tested | `readNumeral` | `Numeric.readNumeral` | `radixes`, `inexact-literal`, `decimal-literal`, `range-literal` |
| Characters `#\x`, `#\space`, `#\newline` | §6.6, §7.1.1 | Implemented and tested | `readChar` | `readChar` | `string-char`, `bad-char` |
| Strings with `\"` and `\\` | §6.7, §7.1.1 | Implemented and tested | `readString` | `readString` | `string-char` |
| Lists, dotted lists, and vectors | §6.3, §6.8, §7.1.2 | Implemented and tested | `readList`, `readVector` | `readStep`, `readClose`, `deliver` | `dotted-data`, `bad-dot`, `incomplete`, `unexpected-close` |
| Abbreviations `'`, `` ` ``, `,`, `,@` | §6.3, §7.1.2 | Implemented and tested | `abbreviated` | `readStep`, `deliver` | `quasiquote-quote` |

## Procedures

| Procedures | Arities | Clause | Status | Reference | Machine | Cases |
|---|---|---|---|---|---|---|
| `not`, `boolean?` | 1 | §6.1 | Implemented and tested | `applySimple` | `applySimple` | `not`, `predicates` |
| `eqv?`, `eq?` | 2 | §6.2 | Implemented and tested | `eqv` | `applySimple` | `callcc-names`, `empty-vectors` |
| `equal?` | 2 | §6.2 | Implemented and tested | `Strings.apply`, `Strings.equalNext`, `Strings.equalChildren` | `Strings.startEqual`, `Strings.equalNext`, `Strings.equalChildren` | `r4rstest-6.2-equal`, `equal-structures`, `equal-cycle-same`, `equal-cycle-differ` |
| `pair?`, `car`, `cdr`, `null?`, `list?`, `length`, `reverse` | 1 | §6.3 | Implemented and tested | `applySimple` | `applySimple`, `properLength` | `cycle-list`, `length-reverse`, `predicates` |
| `cons`, `set-car!`, `set-cdr!`, `list-ref`, `memq`, `memv`, `assq`, `assv` | 2 | §6.3 | Implemented and tested | `applySimple`, `memFind`, `assFind` | `applySimple`, `memFind`, `assFind` | `alias-mutation`, `list-ref`, `list-ref-range`, `member-assoc` |
| `caar` through `cddddr`, the 28 compositions of two to four `car`s and `cdr`s | 1 | §6.3 | Implemented and tested | `cxrNames`, `cxrWalk` | `cxrWalk` | `cxr` |
| `list`, `append` | 0 or more | §6.3 | Implemented and tested | `State.list`, `applySimple` | `applySimple`, `appendLists` | `append` |
| `member`, `assoc` | 2 | §6.3 | Implemented and tested | `Strings.apply`, `Strings.memberNext` | `Strings.startEqual`, `Strings.memberNext` | `r4rstest-6.3-members`, `member-assoc`, `member-identity`, `member-improper`, `assoc-non-pair` |
| `symbol?`, `symbol->string`, `string->symbol` | 1 | §6.4 | Implemented and tested | `Strings.simple` | `Strings.applySymbols`, `Strings.stringToSymbol`, `Strings.stringEntry` | `r4rstest-6.4`, `symbol-names`, `symbol-string-immutable`, `symbol-string-fresh` |
| `number?`, `complex?`, `real?`, `rational?`, `integer?`, `exact?`, `inexact?` | 1 | §6.5.5 | Implemented and tested | `applyNumeric`, `Numeric.eval` | `Numeric.compute` | `predicates`, `numeric-types`, `numeric-types-numbers` |
| `=`, `<`, `>`, `<=`, `>=` | 2 or more | §6.5.5 | Implemented and tested | `Numeric.chain` | `Numeric.chainHolds` | `comparisons` |
| `zero?`, `positive?`, `negative?`, `odd?`, `even?`, `abs` | 1 | §6.5.5 | Implemented and tested | `Numeric.eval` | `Numeric.compute` | `parity`, `subtraction`, `abs-overflow` |
| `max`, `min` | 1 or more | §6.5.5 | Implemented and tested | `Numeric.eval` | `Numeric.compute` | `max-min` |
| `+`, `*` | 0 or more | §6.5.5 | Implemented and tested | `Numeric.eval`, `numResult` | `Numeric.sum`, `Numeric.product` | `sum-cancel`, `sum-overflow`, `product-zero`, `product-overflow` |
| `-`, `/` | 1 or 2 | §6.5.5 | Implemented and tested | `Numeric.eval`, `Numeric.divide` | `Numeric.compute`, `Numeric.divide` | `subtraction`, `subtraction-three`, `divide-exact`, `divide-rational`, `divide-zero`, `divide-one` |
| `quotient`, `remainder`, `modulo` | 2 | §6.5.5 | Implemented and tested | `Numeric.eval` | `Numeric.compute` | `division-signs`, `quotient-overflow` |
| `gcd`, `lcm` | 0 or more | §6.5.5 | Implemented and tested | `Numeric.eval` | `Numeric.compute`, `Numeric.gcdWord` | `gcd-lcm` |
| `floor`, `ceiling`, `truncate`, `round` | 1 | §6.5.5 | Implemented and tested | `Numeric.eval` | `Numeric.compute` | `rounding` |
| `number->string`, `string->number` | 1 or 2 | §6.5.6 | Implemented and tested for exact integers | `Strings.numberText`, `Strings.isNumeral`, `Strings.stringToNumber` | `Strings.numberToString`, `Strings.numeralStep`, `Strings.stringToNumber` | `r4rstest-6.5.6`, `number-string-radixes`, `string-number-radixes`, `string-number-invalid`, `string-number-decimal`, `string-number-range` |
| `char?`, `char-alphabetic?`, `char-numeric?`, `char-whitespace?`, `char-upper-case?`, `char-lower-case?`, `char->integer`, `integer->char`, `char-upcase`, `char-downcase` | 1 | §6.6 | Implemented and tested | `Strings.simple` | `Strings.applyChars` | `r4rstest-6.6-classes`, `char-conversions`, `integer-char-range` |
| `char=?`, `char<?`, `char>?`, `char<=?`, `char>=?`, `char-ci=?`, `char-ci<?`, `char-ci>?`, `char-ci<=?`, `char-ci>=?` | 2 | §6.6 | Implemented and tested | `Strings.simple`, `Strings.Order.holds` | `Strings.applyChars`, `Strings.holds` | `r4rstest-6.6-compare`, `r4rstest-6.6-ci`, `char-case-folding` |
| `string?`, `string-length`, `string->list`, `list->string` | 1 | §6.7 | Implemented and tested | `Strings.simple`, `Strings.newString` | `Strings.applyStringReads`, `Strings.applyStringBuilds`, `Strings.stringToList`, `Strings.fillFromList` | `r4rstest-6.7-basics`, `r4rstest-6.7-lists`, `string-list-fresh`, `list-string-type` |
| `make-string` | 1 or 2 | §6.7 | Implemented and tested | `Strings.simple` | `Strings.applyStringBuilds`, `Strings.newString` | `r4rstest-6.7-basics`, `make-string-fill`, `make-string-negative` |
| `string` | 0 or more | §6.7 | Implemented and tested | `Strings.simple` | `Strings.applyStringBuilds`, `Strings.reverseList` | `r4rstest-6.7-basics` |
| `string-ref` | 2 | §6.7 | Implemented and tested | `Strings.simple` | `Strings.applyStringReads` | `r4rstest-6.7-basics`, `string-ref-index`, `string-chunks` |
| `string-set!`, `substring` | 3 | §6.7 | Implemented and tested | `Strings.simple` | `Strings.applyStringReads`, `Strings.setChunkByte`, `Strings.applyStringBuilds`, `Strings.copyBytes` | `r4rstest-6.7-basics`, `string-literal-immutable`, `string-set-index-first`, `substring-range`, `substring-fresh` |
| `string=?`, `string<?`, `string>?`, `string<=?`, `string>=?`, `string-ci=?`, `string-ci<?`, `string-ci>?`, `string-ci<=?`, `string-ci>=?` | 2 | §6.7 | Implemented and tested | `Strings.simple`, `Strings.compareBytes` | `Strings.applyStringReads`, `Strings.compareStrings` | `r4rstest-6.7-compare`, `r4rstest-6.7-ci`, `char-case-folding` |
| `string-append` | 0 or more | §6.7 | Implemented and tested | `Strings.simple` | `Strings.applyStringBuilds`, `Strings.copyBytes` | `r4rstest-6.7-basics`, `string-append-fresh`, `string-chunks` |
| `vector?`, `list->vector` | 1 | §6.8 | Implemented and tested | `applySimple` | `applySimple`, `listToVector` | `predicates`, `list-to-vector`, `quasiquote-vector` |
| `make-vector`, `vector-length`, `vector->list` | 1 | §6.8 | Implemented and tested | `Strings.simple` | `Strings.applyVectors`, `Strings.newVector`, `Strings.vectorToList` | `r4rstest-6.8`, `make-vector-unspecified`, `make-vector-fill`, `vector-list-fresh` |
| `vector` | 0 or more | §6.8 | Implemented and tested | `Strings.simple` | `Strings.applyVectors`, `Strings.vectorOfArgs` | `r4rstest-6.8`, `vector-chunks` |
| `vector-ref` | 2 | §6.8 | Implemented and tested | `Strings.simple` | `Strings.applyVectors`, `vectorRef` | `r4rstest-6.8`, `vector-ref-index` |
| `vector-set!` | 3 | §6.8 | Implemented and tested | `Strings.simple` | `Strings.applyVectors`, `Strings.vectorSet` | `r4rstest-6.8`, `vector-literal-immutable`, `vector-set-index-first`, `vector-chunks` |
| `procedure?` | 1 | §6.9 | Implemented and tested | `applySimple` | `applySimple` | `predicates` |
| `apply` | 2 | §6.9 | Implemented and tested | `applyPrim` | `applyPrim` | `apply-rest-fresh`, `callcc-through-apply` |
| `map`, `for-each` | 2 or more | §6.9 | Implemented and tested | `mapNext`, `forEachNext` | `applyPrim`, `mapNext`, `carsAndCdrs` | `map-reentry`, `map-order`, `map-lists`, `map-unequal`, `for-each` |
| `call-with-current-continuation`, with the alias `call/cc` | 1 | §6.9 | Implemented and tested | `applyPrim`, `Proc.escape` | `applyPrim`, `applyStep` | `repeated-escape`, `letrec-reentry`, `toplevel-reentry`, `escape-arity` |
| `call-with-input-file`, `call-with-output-file` | 2 | §6.10.1 | Milestone 4 | | | |
| `input-port?`, `output-port?`, `open-input-file`, `open-output-file`, `close-input-port`, `close-output-port` | 1 | §6.10.1 | Milestone 4 | | | |
| `eof-object?` | 1 | §6.10.2 | Implemented and tested | `Ports.applyIO` | `Ports.apply` | `eof-objects` |
| `current-input-port`, `current-output-port` | 0 | §6.10.1 | Milestone 4 | | | |
| `read`, `read-char`, `peek-char` | 0 | §6.10.2 | Implemented and tested on the console input | `Ports.applyIO`, `readDatum` | `Ports.portCall`, `Ports.readCharStep`, `readStep`, `tokenReady` | `read-char-eof`, `eof-objects` |
| `read`, `read-char`, `peek-char` with a port | 1 | §6.10.2 | Milestone 4: a port argument signals *wrong type* until ports are values | `Ports.applyIO` | `Ports.portCall` | `input-port-argument` |
| `newline` | 0 | §6.10.3 | Implemented and tested on the console output | `Ports.applyIO` | `Ports.portCall`, `Ports.writeOut` | `newline` |
| `write`, `display`, `write-char` | 1 | §6.10.3 | Implemented and tested on the console output | `Ports.applyIO`, `writeVal`, `Console.displayVal` | `Ports.portCall`, `Ports.writeOut`, `emitAtom` | `write-string`, `display-string`, `write-chars`, `write-list`, `display-list`, `abbc`, `output-before-error`, `write-char-type`, `write-arity` |
| `newline`, `write`, `display`, `write-char` with a port | 1 or 2 | §6.10.3 | Milestone 4: a port argument signals *wrong type* until ports are values | `Ports.applyIO` | `Ports.portCall` | `output-port-argument` |
| `load` | 1 | §6.10.4 | Milestone 4 | | | |

The rows of §6.10 that name the console's ports are tested by the ports family's corpus programs, by the case executable's programs of that family in `tests/TestSupport/Scheme/Cases/Ports.lean`, and by its checks of the engine's sessions, `TestSupport.Scheme.Cases.Ports.engineChecks`, which run `read`, `read-char`, and `peek-char` on given console inputs.  The compiled module has not yet run them: the next integration round compiles the machine with the family and runs the case lines on the emitted module.

The alias `call/cc` is no R4RS name.  The design asks for it, and it is an ordinary top-level binding to the same procedure value as `call-with-current-continuation`.  The non-essential arities and procedures that the profile omits include `(- z1 z2 z3 …)`, `(/ z1 z2 z3 …)`, `(apply proc arg1 … args)`, `(make-vector k fill)`, `list-tail`, `string-copy`, `string-fill!`, `vector-fill!`, `force`, `char-ready?`, `with-input-from-file`, `with-output-to-file`, `transcript-on`, `transcript-off`, and the inexact and complex procedures of §6.5.5.
