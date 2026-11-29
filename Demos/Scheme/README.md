# R4RS Scheme

This demo is an interpreter for the essential features of R4RS Scheme, with a reference semantics in ordinary Lean and an executable reader, expander, and evaluator in the verified compiler's dialect.  The work follows the milestones of a design that a user supplied, and this tree holds its first, the source contract, and its second, the executable reader, expander, and evaluator compiled to a WebAssembly module.  [The clause inventory](inventory.md) lists every essential form and procedure with its status, [the profile](profile.md) states the choices that the report leaves to an implementation, and [the journal](devnotes.md) records the decisions and the stages.

## The reference semantics

The modules of `Demos/Scheme/Semantics/` define the meaning of a program's bytes under the profile.  The reader of `Read.lean` gives the data of §7.1.2, and the expander of `Expand.lean` rewrites each datum into the abstract syntax of §7.2.1 by the rules of §7.3 and the quasiquotation rules of §4.2.6 and §7.1.4.  `Value.lean` defines the values, which follow the domains of §7.2.2, the stores, and the frames, and the machine of `Machine.lean` is one step function over configurations of an expression, an environment, a list of frames, and a store.  `Numeric.lean` computes every numeric procedure over `Int`, and the profile's restriction to the 61-bit range is the separate predicate `Demos.Scheme.Semantics.Numeric.fixnum`.  `Binary64.lean` computes the procedures with an inexact argument over Lean's `Float`, reads decimal numerals through the library's `parse64`, and writes binary64 values through its `print64Ecma`, and `Float.lean` defines the exactness conversions and the elementary functions by the library's Lean functions.  `Outcome.lean` gives the bytes of an outcome, a status byte and a text, which the executable interpreter will write for the same program.

| Theorem | Statement |
|---|---|
| `Demos.Scheme.Semantics.Results.or_case` | The rules lead `(let ((_ 42)) (or #f _))` to the value 42, and every final configuration they reach from it is that value. |
| `Demos.Scheme.Semantics.Results.repeated_escape` | The same for the repeated-escape program of the design and the list `(13 3)`. |
| `Demos.Scheme.Semantics.Results.letrec_reentry` | The same for the `letrec` re-entry program and the list `(10 1)`. |
| `Demos.Scheme.Semantics.Results.outcomes` | The bytes of the three outcomes are status 0 followed by `42`, `(13 3)`, and `(10 1)`. |
| `Demos.Scheme.Semantics.CorpusCheck.corpus_outcomes` | The reference semantics gives each program of [the corpus](Corpus.lean) the outcome that the corpus states by hand. |
| `Demos.Scheme.Semantics.final_unique` | A run reaches at most one final configuration. |

The kernel evaluates each run, and the theorems depend on the axioms `propext`, `Classical.choice`, and `Quot.sound` alone.  `lake build Demos.Scheme.Semantics.Results Demos.Scheme.Semantics.CorpusCheck` builds and checks them in about 55 s, with a peak of 3.0 GiB for the corpus.

## The transcription of §7.2

`Demos/Scheme/Report.lean` transcribes the formal semantics of §7.2, printed pages 34 to 36.  Lean admits only strictly positive inductive types, and E occurs to the left of the arrows of F = L × (E* → K → C), so each λ-abstraction of the equations whose value is a procedure's function, an expression or command continuation, or an argument of `single` or `tievals` is a constructor of a code type whose fields are its free variables, and each equation is one clause of `Demos.Scheme.Report.step`, which cites its equation and page.  The module's docstring lists each rule that the report leaves to the implementation, to prose, or to nothing, with its clause, among them `K`, `new`, `wrong`, `permute`, the answers, the initial environment, `cdr`, and the elided clauses of `eqv`.  `Demos/Scheme/ReportCheck.lean` computes the three programs through the transcription, under the reference reader and expander, as a cross-check of the reference semantics, not a proof of adequacy.

| Theorem | Statement |
|---|---|
| `Demos.Scheme.ReportCheck.report_or_case`, `report_repeated_escape`, `report_letrec_reentry` | The equations of §7.2 give the three programs the answers 42, `(13 3)`, and `(10 1)`. |
| `Demos.Scheme.ReportCheck.cross_check` | On the three programs, the transcription's answer is the reference semantics's result. |
| `Demos.Scheme.ReportCheck.cross_check_more` | The same for nine programs that reach rest lists, `apply`, `car`, `cdr`, `set-car!`, `eqv?`, an escape through `apply`, and the translation of definitions. |
| `Demos.Scheme.Report.new_unallocated` | The allocator meets the axiom of p. 34: `new σ` is not in use in `σ`. |

## The executable interpreter

The modules of `Demos/Scheme/Machine/` hold the interpreter in the verified compiler's dialect: one record with an arena of five-word slots and an output buffer, and a step function that dispatches on the phase.  The reader reads one token at each step, the expander follows the reference expander function by function, and the evaluator follows the reference machine's rules over code, chains of cells, and frames, each with its pending work in frames of the arena.  A continuation is a chain of frames that no rule changes, so an escape procedure resumes the same work as often as it is called.  `Demos.Scheme.Machine.runWith names mode cap outCap fuel src` runs at most `fuel` steps and returns a status byte and text: in mode 0 the data of the program, in mode 1 the code of its forms in a tagged form, and in mode 2 the value of its last form.  The case executable `verified-cases-scheme` of `tests/TestSupport/Scheme/CasesMain.lean` compares the three modes with the reference semantics on the corpus and 66 programs of syntax, compares mode 2 with the outcomes that the corpus states by hand, checks the outcomes of an exhausted fuel, a full arena, and a full output buffer, and fails at a difference.

## The compiled module

`Demos/Scheme/Verified.lean` compiles the machine's functions with `verified_compile`, and the wrapper `Demos.Scheme.Machine.run mode cap outCap fuel src` passes the table of names to `runWith`, so the export `run` takes the arguments of the profile's ABI and returns the outcome's bytes.  Every step function's generated bound is 0, so a run allocates the arena and the output buffer once and the result's buffer at its end, whatever the program and the number of steps.  `Demos/Scheme/MachineResults.lean` evaluates the three acceptance programs in the kernel through `runWith`, and `Demos/Scheme/Call.lean` composes the repeated-escape result with the call theorem.

| Theorem | Statement |
|---|---|
| `Demos.Scheme.Machine.run_call` | The module's bytes decode to the module, its export `run` is function 132, and its start store is ready.  From a ready store with a borrowed buffer of source bytes and room for `runBound cap outCap` bytes, function 132 returns without a trap a new buffer that holds `run mode cap outCap fuel src`, leaves a ready store, keeps every region of the heap, and raises `top` by at most `runBound cap outCap`. |
| `Demos.Scheme.Machine.run_bound` | The generated bound of `run` is at most `runBound cap outCap`: the blocks of `5 min(cap, 2^24)` words and of `outSize outCap` words, which is `min(outCap, 2^24)` or 1 when `outCap` is 0, and a buffer of at most `outSize outCap` bytes, 21,216 bytes for an arena of 512 slots and an output buffer of 64 bytes (`runBound_512_64`). |
| `Demos.Scheme.Machine.run_export_unique` | `run` is the only export of that name. |
| `Demos.Scheme.MachineResults.orCase_runWith`, `repeatedEscape_runWith`, `letrecReentry_runWith` | In mode 2 with an arena of 512 slots, an output buffer of 64 bytes, and 1,000 steps, the machine gives the three programs status 0 and `42`, `(13 3)`, and `(10 1)`. |
| `Demos.Scheme.MachineResults.orCase_agrees`, `repeatedEscape_agrees`, `letrecReentry_agrees` | Those bytes are the reference semantics's outcomes of the programs. |
| `Demos.Scheme.Machine.repeatedEscape_call` | The module's bytes decode to the module, its export `run` is function 132, and the function, called on the repeated-escape program's bytes with those arguments, returns a buffer that holds status 0 and `(13 3)`. |

`lake build Demos.Scheme.Verified` took 5,005 s with a peak of 12.8 GB at two threads on a 19-core AArch64 host shared with other jobs, the kernel evaluations of `Demos.Scheme.MachineResults` and the call theorems 88 s with a peak of 8.6 GB, and the file theorems of `Demos/Scheme/File.lean`, checked against `build/verified/scheme.wasm`, 85 s with a peak of 16.4 GB.  The case executable's 522 lines, each a program, a mode, and the bytes that native Lean computes, register the module's cases for `tests/verified/run.sh --cases scheme`, and each line also requires 2 blocks to stay allocated after the call, the source's and the result's.  `tests/verified/run.sh --cases scheme` with the Wasmtime host of `tools/build-wasmtime-host.sh` emits and validates the module and passes all 522 lines, with their bytes and blocks, in 44 s.  The theorems depend on the axioms `propext`, `Classical.choice`, and `Quot.sound` alone.

The theorems leave these points open.  The machine meets the reference semantics by theorem on the three acceptance programs at one tuple of arguments, and the case executable compares the two on the corpus and the syntax programs; the refinement for every program is the plan of [the journal](devnotes.md).  No theorem shows that a host can reach a ready store with a source buffer from the module's start store through `alloc`, which the call theorem assumes.  The corpus's expected outcomes, written by the author of the reference semantics, test that semantics against a reading of the report, not against an independent implementation.  The cross-check of §7.2 shares the reference reader and expander, so it checks the transcription's core evaluation alone, and it compares answers that are data.

