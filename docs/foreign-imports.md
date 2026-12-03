# Foreign imports in the verified compiler

This note designs calls from a program that the verified compiler compiles to functions of a C library, and it describes the implementation on this branch.  The program is a WASI action written in Lean, `verified_compile_wasi` compiles it, and the compiler's theorems take the contract of each C function as a premise.  The design keeps from the C-import proof of concept its binding record, its generated C bridge with the assignment of the C symbol to a function pointer of the declared type, and its header of word conversions, `hosts/foreign/word_abi.h`.  It leaves out the proof of concept's separate language, which built WebAssembly in a state monad, and its proofs that unfold `Wasm.run` for one module.

Three words have fixed senses here.  The program is the Lean program and the WebAssembly module or native executable that runs it, and the C function is the library function that the program calls.  Talos runs a module's imports through a host environment, `Wasm.HostEnv`, a list of host functions, `Wasm.HostFn`, and leanexe's WASI theorems call the provider of the imports the host (`LeanExe.Wasi.Host` of `LeanExe/Wasi/Semantics.lean`), so this note uses that word only for these objects and for the programs of `hosts/`.

## Decision

A call of a C function takes the form of a WASI action, against the pure-expression form of the first prototype, in which a C function with an exact function contract was a callee of the pure dialect.  Most useful C functions have results that C does not determine exactly, such as libm's `sin`, whose accuracy C11 5.2.4.2.2 paragraph 6 leaves to the implementation, or read and write buffers, and only the action form states such contracts: the reply is a relation of the host, and the call may write a declared region of memory.  The action form also costs less: the WASI compiler already sequences effects with proofs, while the pure form needed the quantifier over every host environment in `LeanExe.Pipeline.ImplementsA` and its relatives replaced throughout the pure compiler's specifications and proofs.  The pure compiler stays unchanged, an exact function contract such as that of `toupper` is the special case of a relation that the arguments determine, and this branch removes the first prototype's entry form.

## Source form and meaning

A C function is reached as a flat call, the form of WASI Preview 1's functions in `LeanExe.Wasi.Call` of [the call descriptions](../LeanExe/Wasi/Calls.lean), whose description now names the module of its import: `wasi_snapshot_preview1` by default, and the bridge's module, such as `libc`, for a C function.  `LeanExe.Wasi.Call.foreign` admits such a call when its module is not WASI's, it has no reporter, its parameters are words (`word64`), bytes that the function reads (`input`), a window of a buffer that it fills (`output`), and result words (`result64`), and its name is none of `path_open`, `fd_close`, and `fd_renumber`.  The flat calls of WASI describe all four forms already, so a call of a C function uses their semantics, their code, and their proofs: `LeanExe.Wasi.Action.sys`, the rules `sys_return`, `sys_trap`, and `sys_reject` of `LeanExe.Wasi.Exec`, the host's relation `Host.sys`, the event `Event.sys`, which records the call with its module, and `Verified.Wasi.Command.sys` with the flat form of `Verified.Wasi.SysForm`.

[The C calls](../Verified/Wasi/Foreign.lean) give the program two actions.  `Verified.Wasi.foreign call words inputs` calls a function with words and inputs, each in the order of the call's parameters, and returns `WordResult`, the errno and the first result word.  `Verified.Wasi.foreignFill call buffer words inputs` calls a function that fills a window of `buffer`, whose start and count the words hold at the position of the output parameter, and returns `FillResult`, the errno, the window's length, and the buffer with the window replaced by the bytes that the function wrote, or set to 0 after an errno.  [The example](../Verified/Examples/WasiForeign.lean) binds `toupper`, `strnlen`, and `memset` of the C library and calls them:

```lean
def toupperC : CFunction where
  call := { name := "toupper", params := [.word64, .result64], «module» := "libc" }
  header := "ctype.h"
  symbol := "toupper"
  params := [.word .int 0]
  result := .word .int

def classify (c : UInt64) : Action UInt64 := do
  let reply ← foreign toupperC.call [c] []
  if reply.errno != 0 then
    pure 999
  else if reply.value.toInt64 < 0 then
    pure (recover reply.value)
  else
    pure reply.value

verified_compile_wasi callable := [recover, classify]
```

`main` of the example reads up to 16 bytes of standard input, finds with `strnlen` the bytes before the first zero byte, upper-cases each of them with `toupper` in a loop, fills the rest of the 16 bytes with `.` with `foreignFill memsetC.call upper [length.value, 16 - length.value, 46] []`, and writes the 16 bytes.  The reflector of [the WASI frontend](../Verified/Wasi/Reflect.lean) reads the words and the inputs of `foreign` and `foreignFill` as list literals, binds an operand that is not a variable to one first, and writes one `Command.sys` of the flat form, which `Verified.Wasi.Reflect.foreign_eq` and `Verified.Wasi.Reflect.foreignFill_eq` relate to the action by `rfl` after the substitution of the operands' values.  A `CFunction` adds to the call the C declaration that the bridge calls: the header, the symbol, each C parameter as a word, the address of a buffer, or a buffer's length, with its C type, and the result as a word of a C type or a value that the bridge ignores, such as the pointer that `memset` returns.

The module numbers its imports as every WASI module does: the stream imports `fd_read`, `fd_write`, and `proc_exit` first, then the flat calls of `p.sysCalls`, those of C functions among them, in the order of their first use, and the functions of the program's pure part relocated past all of them (`Verified.Wasi.Relocation.instructionWith`).  `Verified.Wasi.ABI.callImport` takes the import's module from the call.  The command form of the example imports `libc` `strnlen`, `toupper`, and `memset` as functions 3, 4, and 5.

## Contract of a binding

A C function's contract has three parts, and the compiler's theorems state the first two through `Verified.Wasi.sysContract` of [the host assumptions](../Verified/Wasi/HostSpec.lean), which `hostSpecWith host p.sysCalls` gives for each call of the program.  The reply's meaning is the host's relation `Host.sys`: the Talos import of the call replies as the relation permits for the request that its core arguments lower.  The part of memory that the call may change is the call's output regions, its output windows and result words: `GuestFrame` keeps every byte outside them, the memory's pages, the globals, and the other parts of the store, and `ShownAt` places the reply's outputs in their regions on errno 0.  The program's code then builds its `FillResult` from the window, as for `random_get`.

What the C function returns is a property of the host's relation that the program's proofs assume.  `ToupperContract host` of the example states that a call of `toupper` on a word of its domain, `EOF` or the values of `unsigned char` (C11 7.4 paragraph 1), returns errno 0 and the result word of `toupperSpec`, the value of C11 7.4.2.2 in the "C" locale, and leaves the world unchanged.  `StrnlenContract` states the value of POSIX.1-2017's `strnlen` on the input, and `MemsetContract` states the bytes of C11 7.24.6.1, `n` copies of the low eight bits of a word inside the range of `int`, and errno 61 for a word outside it.  `classify_exec` proves from `ToupperContract` that every run of `classify` on a word of the domain returns `classifySpec c` and leaves the world unchanged, and the generated `callable.classify.implements` carries that run to the module's export under `hostSpecWith`.  `LeanExe.Wasi.Host.TotalFor.satisfiableWith` builds, for any host relation that answers every admitted request, a host environment that satisfies `hostSpecWith host calls`, so the premise is satisfiable for the calls of C functions as for WASI's.  The contract assumes what no proof covers: (a) the C function behaves as its standard states on the arguments that the contract admits, here in the "C" locale, which holds while nothing in the process calls `setlocale`; and (b) the bridge's conversions and its call realize the host's relation, which the contract restates in Lean without a relation to the C text.

## Word ABI

A flat call of a C function has the core type of WASI's flat calls, `Verified.Wasi.ABI.callType`: a word is an `i64`, an input or an output an `i32` address and an `i32` length, a result word the `i32` address of eight bytes, and the call returns an `i32` errno.  The Wasmtime host and the native executable read the core arguments by the kinds of the call's parameters, check that each buffer and result word lies in memory, and call the bridge's function `lxb_<k>(words, buffers, lengths, results)`, which `Verified.Wasi.bridgeText` of [the bridge](../Verified/Wasi/ForeignBridge.lean) writes.  The bridge converts each word and length that the C function takes to the parameter's C type with the functions of `hosts/foreign/word_abi.h`, which check the type's range, and on a value outside it returns errno 61 (`overflow`) without calling the function, so that no word narrows silently and the program receives a specified reply.  On errno 0 the host stores each result word at its address, least significant byte first.

| C type | Word to C | C to word |
|---|---|---|
| `int` | Two's-complement value in `[-2^31, 2^31)`, otherwise errno 61 | Sign extension |
| `unsigned int` | Below `2^32`, otherwise errno 61 | Zero extension |
| `long`, `long long` | Every word, as two's complement | Two's complement |
| `unsigned long`, `unsigned long long`, `size_t` | Every word | The value |

The header states its platform assumptions as `_Static_assert`s, so that a platform that violates one fails to compile the bridge: 8-bit bytes and 64-bit `unsigned long long`, `long` (LP64, which excludes LLP64 Windows and 32-bit targets), `long long`, and `size_t`, and a 32-bit `int`.  No conversion relies on behavior that C11 leaves to the implementation: a word above the signed maximum is decoded by arithmetic, and a signed value becomes a word by the conversion to an unsigned type, which C11 6.3.1.3 defines modulo `2^64`.  Pointers are addresses of the call's buffers and nothing else, so a C function sees only the windows that the program passes.  The design passes `double` and `float` as their bit patterns, with `memcpy` between the word and the value, and states their contracts on Talos's `IEEE64` and `IEEE32` patterns, but the implementation has no floating-point type yet.  Structures passed by value, variadic functions, callbacks into the program, pointers that a C function keeps after it returns, and `errno` are out of scope, and a function that reports through `errno` needs a C adapter, bound in its place, that returns the status as its result.

## Native execution

The native executable of a WASI program with C functions is Lean's interpreter of actions, `LeanExe.Wasi.Action.run`, as for the running-sum demos: `foreign-native` of [the native driver](../tests/TestSupport/Foreign/Native.lean) runs the example's actions with a host that serves each call of a C function through the same bridge, which [the glue](../tests/foreign/native_glue.c) loads with `dlopen`.  The translator to C cannot serve: `LeanExe.Native.violation` refuses WASI modules, whose wrappers use 32-bit arithmetic, loads, and stores outside its subset, as functions of `Verified.Examples.WasiSys.command.module` do, and which import functions and declare a table.  No theorem relates the interpreter to `Exec`, as the WASI manual states for every WASI program, and an output buffer that the interpreter passes starts as zeros, where Wasmtime passes the window's bytes, so a C function that writes fewer bytes than its window can give different results in the two, and its contract must leave those bytes free.

The native simulation of a call site of a C function therefore needs the translator to accept WASI modules: the 32-bit instructions and the imports, with their proofs, and the C side of the stream imports.  For the call itself, the translation would declare each import an `EF_external` function, whose semantics in the Lean copy of Clight is the parameter `X : LClight.ExtSem`, and the native theorem would take as a premise that `X.external_functions_sem` of the import realizes the call's contract, as `hostSpecWith` does for Talos.  CompCert's compiler theorem holds for every external semantics that satisfies its `extcall_properties`, so the step to assembly also needs the contract's image to satisfy them.

## Trust base

| Layer | What it trusts |
|---|---|
| Lean statement | Lean's kernel with `propext`, `Classical.choice`, and `Quot.sound`, Talos's semantics, and the WASI definitions that [the trusted-base document](trusted-base.md#wasi-wasi-preview-1-modules) lists, `sysContract` and `hostSpecWith` among them.  For a C function, the description of its call and the contract of the host's relation that the program's proof assumes, such as `ToupperContract`. |
| C function | It behaves as its standard states on the arguments that the contract admits, here C11 7.4.2.2 in the "C" locale, POSIX.1-2017's `strnlen`, and C11 7.24.6.1, and nothing in the process changes the locale. |
| Bridge | The conversions of `word_abi.h` and the generated `lxb_<k>`, which the contracts restate without a relation to the C text.  The C compiler for the bridge, whose rejection of a function pointer of the wrong type checks the declaration against the header. |
| Wasmtime | Wasmtime passes the core arguments and the errno unchanged.  The Wasmtime host's loader of `--foreign`, which `dlopen`s the bridge and reads its table, and its callback, which checks each buffer and result word against memory and stores the result words. |
| Native executable | Lean's interpreter of actions, which no theorem relates to `Exec`, the glue that calls the bridge, and the Lean compiler. |

## Alternatives

| Alternative | Reason for the choice |
|---|---|
| The pure-expression form, a C function with an exact contract as a callee of the pure dialect | The decision above gives the reasons against it. |
| New constructors `Action.foreign`, `Exec.foreign_return` and `Exec.foreign_trap`, a field `Host.foreign`, `Event.foreign`, and `Command.foreign`, as the first version of this note proposed | A flat call of WASI already has a word, an input, an output window, and a result word, and its code and proofs, `command_sys_spec_with` and the rest of `Verified/Wasi/Sys*.lean`, hold for any description.  New constructors would repeat them and add a case to every function and proof by induction over actions, commands, and events.  A description that names the bridge's module gives the same semantics with a change to the description, to the import's module, and to the two places that require a description of `Call.table`. |
| A typed function and a reflection equation for each C function, as `tools/wasi-calls.py` generates for WASI | The two generic actions with list literals need one reflection rule and two equations for every C function, and the reflector binds the operands as it does for typed functions. |
| A trap for a word outside its C type, as the first prototype's bridge raised | Errno 61 is a reply that the program tests and that the contract states, as `Call.reject` gives WASI's arguments, while a trap ends the run. |
| zlib's `crc32` for the C function that reads a buffer | `strnlen` of the C library takes a buffer and its length as directly and adds no dependency. |
| The translator to C as the native path | It refuses WASI modules, as the section on native execution states. |

## Decided questions

1. The form of a call of a C function.  Decision: a flat call whose description names the bridge's module, for the reasons in the alternatives.  The names `foreign` and `foreignFill` are the program's actions, and `Call.foreign` is the condition.
2. The handle discipline.  The handle check (`Verified.Wasi.Command.HandleCheck`) and `LeanExe.Wasi.WellBracketed` required each call to be one of the descriptions of `Call.table`, from which they read the `.handle` positions.  They now admit `LeanExe.Wasi.Call.described`, a description of the table or a call of a C function, which has no `.handle` position and none of the names that open, close, or renumber descriptors, and `tests/wasi/HandleCheck.lean` accepts a C call and refuses a `libc` call named `fd_close` and one with a `.word32` parameter.
3. A rejected word.  Decision: errno 61 without a call.  The Wasmtime host reports a trap that its callback raises, for a buffer or a result word outside memory, with the status of a trap, 2, where it reported Wasmtime's error status 1.
4. The first prototype.  Decision: remove its entry form, its relocation, its translation with imports, its example, and its test, which the decision replaces.  The commit that added them keeps them.
5. The native executable.  Decision: Lean's interpreter of actions with the bridge, since the translator to C refuses WASI modules.

## Open questions

1. The native simulation.  The native simulation of a call site needs the translator to accept WASI modules first.  Recommendation: extend the translator's subset with the 32-bit instructions of the WASI wrappers and with function imports as `EF_external` functions, prove the extension, and then prove the call site, rather than a simulation of a C call alone in a module that the translator does not produce.
2. Floating-point types.  Recommendation: add `float` and `double` to `CType` with bit-pattern conversions, and a `sin` binding whose contract bounds the error, which exercises a relation that C does not determine exactly.
3. The Linux shim.  `Verified.Shim` serves the stream imports and `shimCalls`, and an AArch64 Linux executable of a program with C functions has no implementation of them.  Recommendation: leave C functions out of the shim, since a static executable that the back end writes links no C library.

## Implementation and tests

| Theorem | Statement |
|---|---|
| `Verified.Wasi.Reflect.foreign_eq`, `Verified.Wasi.Reflect.foreignFill_eq` | The flat `sys` command of a C call denotes `foreign` or `foreignFill` of its operands' values. |
| `callable.classify.implements`, `command.start` | The generated theorems of the example's modules under `hostSpecWith`, with the contract of each C call's import as `sysContract`. |
| `classify_exec` | Under `ToupperContract`, every run of `classify` on a word of the domain returns `classifySpec c` and leaves the world unchanged. |

The example's theorems print the axioms `propext`, `Classical.choice`, and `Quot.sound`, and the axiom walk `make axioms` finds no other axiom in the repository's declarations.  `make foreign` runs `tests/foreign/run.sh`: it writes the modules with `tools/Emit.lean`, the bridge, a bridge of `toupper` with the result type `long`, and the inputs of `main` with `tests/foreign/Emit.lean`, requires the C compiler to reject the wrong bridge, and runs each case of `tests/foreign/classify-cases.txt` and `tests/foreign/main-cases.txt` with `foreign-native` and under the Wasmtime host.  The cases of `classify` cover lower-case and other letters, the ends of `unsigned char`, `EOF`, which gives 99, and two words outside `int`, which the bridge rejects with errno 61, so that `classify` returns 999, and those of `main` cover inputs with and without a zero byte, an empty input, and one longer than the buffer.
