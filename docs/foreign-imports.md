# Foreign imports in the verified compiler

This note designs calls from a program that the verified compiler compiles to functions of a C library, and it describes the prototype on this branch, which compiles one such call.  It redoes the C-import proof of concept, the language `LeanExe.Foreign` of its handoff, inside `verified_compile`: the program is a set of ordinary Lean definitions with Lean meanings, and the compiler's theorem about it takes the contract of each C function as a premise.  The design keeps the proof of concept's binding record, its generated C bridge with the assignment of the C symbol to a function pointer of the declared type, its header of word conversions, now `hosts/foreign/word_abi.h`, and its native translation with the imports first in the function index space.  It leaves out the proof of concept's separate language, which built WebAssembly in a state monad, and its proofs that unfold `Wasm.run` for one module.

Three words have fixed senses here.  The program is the Lean program and the WebAssembly module or native executable compiled from it, and the C function is the library function that the program calls.  Talos runs a module's imports through a host environment, `Wasm.HostEnv`, a list of host functions, `Wasm.HostFn`, each a Lean function from a store and argument values to a result, and leanexe's WASI theorems call the provider of the imports the host (`LeanExe.Wasi.Host` of `LeanExe/Wasi/Semantics.lean`), so this note uses that word only for these objects and for the programs of `hosts/`.

## Source form and meaning

The design has two levels.  The first covers C functions with a function contract, whose calls are terms of the pure dialect, and the prototype implements one form of it.  The second covers C functions with effects, whose calls are actions that the WASI frontend sequences, and this note designs it without an implementation.

### C functions with a function contract

A C function that returns a value determined by its arguments and changes no part of the program's store has a function contract.  `Verified.Foreign.Fn α β` of [the bindings](../Verified/Foreign/Binding.lean) holds the function's `Binding`, the set `domain` of arguments on which the program may call it, its Lean `meaning`, and two proofs, `args_fit` and `result_fits`, that the domain's arguments and the meaning's results lie within the ranges of the declared C types.  A `CoeFun` instance makes `upper c` stand for `upper.meaning c`, so a program calls the C function by applying it, and the program's meaning is Lean's own meaning of the definitions.  [The example](../Verified/Examples/Foreign.lean) states `toupper` of C11 7.4.2.2 in the "C" locale, in which every C program starts (C11 7.11.1.1):

```lean
def toupperC (c : Int64) : Int64 := if 97 ≤ c ∧ c ≤ 122 then c - 32 else c

def upper : Fn Int64 Int64 where
  binding :=
    { «module» := "libc", name := "toupper", header := "ctype.h", symbol := "toupper",
      params := [.int], result := .int }
  domain c := c = -1 ∨ (0 ≤ c ∧ c ≤ 255)
  meaning := toupperC
  args_fit _ h := .cons (holds_int (by have := domain_toInt h; omega)) .nil
  result_fits _ h := .cons (holds_int (toupperC_toInt (domain_toInt h))) .nil

def recover (r : Int64) : Int64 := r + 100

def classifyReply (r : Int64) : Int64 := if r < 0 then recover r else r

def classify (c : Int64) : Int64 := classifyReply (upper c)

verified_compile (foreign := [upper]) compiled := [recover, classifyReply, classify]
```

The domain is that of C11 7.4, which leaves `toupper` undefined except on `EOF` and the values of `unsigned char`, and it uses -1 for `EOF`, the value of glibc and musl.  The prototype accepts one form of call: a listed definition `f x := g (b x)`, which applies a listed definition `g` to the reply of a C function `b` on the parameter `x`, with one word in each of `x`, the reply, and the result.  [The command](../Verified/Reflect/Foreign.lean) compiles the other listed definitions with `verified_compile compiled.pure := [recover, classifyReply]`, unchanged, and builds the program's module from them.  The design's full form of this level adds an expression `Expr.foreign` to [the source language](../Verified/Source.lean), whose `denote` applies the meaning, so that a call may occur anywhere an expression may, in loops and folds included.  A call with a function contract has no effect to sequence: its reply depends on its arguments alone, and the store is unchanged after it, so the compiled code may make the call wherever the source term places it.

### C functions with effects

A C function that reads or changes state outside the program, such as a clock, a file, or a session of a network library, has a reply that is a relation, and its calls must keep their order.  These calls follow the WASI actions.  The design adds to `LeanExe.Wasi.Action` of [the actions](../LeanExe/Wasi/Action.lean) a constructor `foreign (b : Binding) (args : List UInt64) (next : UInt64 → Action α)`, beside `sys`, and to `LeanExe.Wasi.Exec` the rules `foreign_return` and `foreign_trap`, after `sys_return` and `sys_trap`, with a field `foreign : World → Binding → List UInt64 → Transfer UInt64 → World → Prop` of `LeanExe.Wasi.Host` and an event `Event.foreign` that records the call and its reply.  A program then writes `let r ← upper c` in an action, and its meaning is the set of its executions under every host relation, as for a WASI program.  `verified_compile_wasi` reflects the call to a command `Command.foreign` of [the typed effect language](../Verified/Wasi/Source.lean), whose code passes the words to the import and binds the reply, and the generated `.implements` theorems take, beside `hostSpecWith host p.sysCalls`, a contract of each foreign import in the form of `sysContract`.  A function contract is the special case of a relation that the arguments determine and that leaves the world unchanged.

### Index space

WebAssembly numbers the imported functions before the defined ones, and the prototype keeps that numbering through both translations.  `Verified.Foreign.link` of [the linked module](../Verified/Foreign/Module.lean) places the imports of the bindings first, then the functions of the module without imports that `verified_compile` builds, relocated by the number of imports, then one entry for each foreign definition.  The relocation is that of the WASI modules (`Verified.Wasi.Relocation.instructionWith`), with a shift of `c`, the number of imports, in place of `3 + calls.length`, and with the function types kept at their positions.  [The relocation](../Verified/Foreign/Relocation.lean) proves that a run of a relocated function equals the run of the original at every fuel, whatever the two host environments (`Verified.Foreign.Relocation.run_transport`), by the induction of `Verified.Wasi.PureTransport.transport_fuel_with` and its per-instruction lemmas.

| Function | WebAssembly index | C function of the translation |
|---|---|---|
| Import `i` | `i` | `funId i`, an `EF_external` named `lxi_<i>` |
| `alloc`, `release` | `c`, `c + 1` | `funId c`, `funId (c + 1)` |
| Function `k` of the module without imports | `c + k` | `funId (c + k)` |
| Entry `j` | `c + N + j`, for `N` functions without imports | `funId (c + N + j)` |

`Verified.Foreign.translate` of [the native translation](../Verified/Foreign/Native.lean) translates every function with `LeanExe.Native.trFunction` and the signatures of the imports and the defined functions in this order, so a `call i` translates to a call of `funId i`, and it declares each import as an `EF_external` function.  `LeanExe.Native.translate` refuses a module with imports (`LeanExe.Native.violation`), and the prototype's translation calls it only for the globals, the memory, and `lx_init` of the module without functions.  The translated C calls `lxi_<i>` with the argument words and receives the reply word, and the bridge, compiled with `LX_NATIVE`, defines `lxi_<i>`.

## Contract of a binding

The contract has three parts.  The reply's meaning is a Lean function on the domain for a function contract, `Fn.meaning`, and a relation of the host for an effectful call, which the program's proofs constrain by assumptions about the host, as the WASI demos constrain `Host.read`.  The part of the store that the call may change is nothing for a function contract: `Fn.Meets` requires the host function to return the store it received, every byte, global, page count, and host state included.  For an effectful call the binding may declare windows of `Bytes` arguments that the C function writes, and the contract then states that the call changes memory only there and that the reply holds the window's bytes, as `Verified.Wasi.sysContract` does with `GuestFrame` and `ShownAt` of [the host assumptions](../Verified/Wasi/HostSpec.lean), and as `FillResult` gives the program its buffer back.  `Fn.Meets` states the function contract of a Talos host function, and `Fn.Holds fn i env` states it of the host environment's import `i`:

```lean
def Fn.Meets (fn : Fn α β) (h : HostFn Unit) : Prop :=
  ∀ (store : Store Unit) (x : α), fn.domain x →
    h.invoke store (Scalar.values x) = .Return (Scalar.values (fn.meaning x)).reverse store
```

The compiler's theorem carries the contract as a premise.  `Verified.Foreign.ImplementsPureIn Hosts aborts m k pre f` is `LeanExe.Pipeline.ImplementsPureA` for the host environments that `Hosts` admits and the arguments that `pre` admits: the run of function `k` returns the words of `f x` and leaves the store unchanged, or traps at `unreachable` when `aborts` holds.  The theorem of the example reads:

```lean
compiled.classify.implements :
  ImplementsPureIn (upper.Holds 0) false compiled.module 5 upper.domain classify
```

The command proves it from `Verified.Foreign.entry_implements`, a theorem about every entry of every linked module, the contract, and `compiled.pure.classifyReply.pure`, the generated `ImplementsPureA` of the callee, which the relocation carries to the linked module.  A caller's proof uses the reply through the meaning: `classify_lower` and `classify_eof` of the example derive from the theorem that the export returns 65 on 97 and 99 on -1 in every host environment whose import meets the contract.  `upperModel_meets` proves the contract of `upperModel`, a host function that models the bridge, so the premise is satisfiable and the theorem is not vacuous.  For programs with heap values the same premise goes into `LeanExe.Pipeline.ImplementsA`: its quantifier over every `HostEnv Unit` becomes one over the environments that the contracts admit.  What the contract assumes lies outside the proofs: (a) the C function returns the meaning on the domain, here `toupper` as C11 7.4.2.2 states it in the "C" locale, which holds only while nothing in the process calls `setlocale`; (b) the bridge's conversions and its call implement `Fn.Meets`; and (c) `CType.Holds`, on which `args_fit` and `result_fits` rest, restates the bridge's range checks.

## Word ABI

Every argument and result travels as one `i64` word, and the bridge converts words to C values and back with the functions of `hosts/foreign/word_abi.h`.  A conversion from a word to a C type checks the type's range and returns 0 outside it, and the bridge then rejects the call without calling the C function.  The rejection ends the call in both targets: the Wasmtime host's callback returns a trap, which Wasmtime reports to the host as an error, and the native bridge stores `lx_foreign_rejected`, 4, in `lx_status`, after which the translated code returns at once, as after a trap.  The contract's `args_fit` proves that the domain lies within the ranges, so no argument that a theorem covers is rejected.

| C type | Lean type | Word to C | C to word |
|---|---|---|---|
| `int` | `Int64` | Two's-complement value in `[-2^31, 2^31)`, otherwise rejected | Sign extension |
| `unsigned int` | `UInt64` | Below `2^32`, otherwise rejected | Zero extension |
| `long`, `long long` | `Int64` | Every word, as two's complement | Two's complement |
| `unsigned long`, `unsigned long long` | `UInt64` | Every word | The value |

The header states its platform assumptions as `_Static_assert`s, so a platform that violates one fails to compile the bridge: 8-bit bytes, a 64-bit `unsigned long long`, a 64-bit `long` (LP64, which excludes LLP64 Windows and 32-bit targets), a 64-bit `long long`, and a 32-bit `int`.  No conversion relies on behavior that C11 leaves to the implementation: a word above the signed maximum is decoded by arithmetic, and a signed value becomes a word by the conversion to an unsigned type, which C11 6.3.1.3 defines modulo `2^64`.  The design passes `double` and `float` as their bit patterns, with `memcpy` between the word and the value, as the proof of concept did, and states their contracts on Talos's `IEEE64` and `IEEE32` bit patterns.  The prototype has no floating-point type yet.  Pointers outside the declared windows of `Bytes` arguments, structures passed by value, variadic functions, callbacks into the program, and `errno` are out of scope.  A C function that reports through `errno` needs an adapter, written in C and bound in place of the function, that returns the status in its reply.

## Native translation and its proof

The translation declares import `i` as the Clight function `externalDef i n`, `.External (.EF_external "lxi_<i>" ⟨[.Xlong, …], .Xlong, cc_default⟩) [tulong, …] tulong cc_default`, and the printer of Clight prints no external function, so `Verified.Foreign.programText` writes the C prototypes before the translation's text.  In the Lean copy of Clight, `LClight.external_call` of [the events](../LeanExe/Native/Clight/Events.lean) gives an `EF_external` call the semantics `X.external_functions_sem name sg`, for a parameter `X : LClight.ExtSem`, as CompCert does.  The native theorems of today hold for every `X`, since no translated program makes an external call: `LeanExe.Native.ImplementsA.native` of [the native theorems](../LeanExe/Native/Proof/Native.lean) proves `NativeA A X …` for every `X`.

With imports the native theorem takes a premise on `X`, the contract's image: for every argument `x` of the domain, every symbol map, and every memory `m`, `X.external_functions_sem "lxi_<i>" sg symb [Vlong w] m t v m'` holds exactly when `w` is the word of `x`, `v` is `Vlong` of the word of the meaning, `m' = m`, and `t` is the empty trace.  A rejected word, outside its C type's range, changes only `lx_status`.  The simulation to prove for a call site extends `LeanExe.Native.RunSimFun` of [the call proofs](../LeanExe/Native/Proof/Calls.lean) to an import index: from `ArgsTyped`, which gives the call's `i64` arguments, `StoreRel A E st m`, and `StatusRel A E m 0`, the host function's return under `Fn.Meets` and the external call under the premise give `eval_funcall_external` with the same reply, the same memory, `StoreRel` unchanged, and `ResultRel` of the reply.  The translator's `LeanExe.Native.trapCode` must then map the bridge's trap message to 4, so that `RunOutcome` relates a rejected call in Talos to `StatusRel A E m' 4`.  CompCert's compiler theorem holds for every external semantics that satisfies its `extcall_properties` (`common/Events.v`), so the step from Clight to assembly needs the contract's image to satisfy them.  A function contract with an unchanged memory and the empty trace is deterministic and touches no memory, as CompCert's built-in arithmetic functions are, but this note has not proved the properties for it.  The Rocq evaluator of [the composition](../rocq/README.md) has no rule for an external call other than the built-in functions, `EF_vload`, and `EF_vstore`, so it cannot run a program with imports to the termination that `clight2_bigstep_to_asm` assumes.  This round did not prove the native simulation, which is the next step.

## Trust base

| Layer | What it trusts |
|---|---|
| Lean statement | Lean's kernel with `propext`, `Classical.choice`, and `Quot.sound`.  Talos's semantics, whose `Wasm.run` passes an import's arguments to `HostFn.invoke` and takes its result.  The definitions `Fn`, `Fn.Meets`, `Fn.Holds`, `CType.Holds`, and `ImplementsPureIn`, and the contract that the program states. |
| C function | It meets the contract on the domain, here C11 7.4.2.2 in the "C" locale, and nothing in the process changes the locale. |
| Bridge | The conversions of `word_abi.h` and the generated `lxb_<i>`, which the proofs restate as `CType.Holds` and `upperModel` without relating them to the C text.  The C compiler for the bridge, whose rejection of a function pointer of the wrong type checks the binding against the header. |
| Wasmtime | Wasmtime passes `i64` words unchanged to and from a host function.  The Wasmtime host's loader of `--foreign`, `dlopen` of the bridge and its table, and its callback, which copy the words with `memcpy`. |
| Native executable | The translation of the linked module to C, which no theorem covers this round.  The C compiler for the program's C text, the linking of `lxi_<i>` to the bridge, and the protocol of `lx_status`. |
| Files | `tools/Emit.lean`, which writes the module's bytes after a round trip through the decoder, as for every module of the repository.  No file theorem covers the linked module yet. |

## Alternatives

| Alternative | Reason for the choice |
|---|---|
| The proof of concept's language `LeanExe.Foreign`, which builds WebAssembly in a state monad | Its programs have no Lean meaning, and its proofs unfold `Wasm.run` for one module.  The design compiles Lean definitions with the verified compiler. |
| Imports inside the pure compiler, by quantifying `ImplementsA`, `ImplementsP`, `FunSpec`, and `Calls` (`Verified/ExprSpec.lean`) over the host environments that the contracts admit | The place for `Expr.foreign`, but the quantifier over every `HostEnv Unit` occurs 618 times in 166 files of `Verified/` and `LeanExe/`.  The prototype leaves the pure compiler unchanged, and the change is the next step of the first level. |
| A module in which the compiled contract function's body becomes a call of the import, with a simulation of the whole module | Talos does not check the types of a function's arguments (`Wasm.Function.toLocals` keeps any values), and leanexe has no theorem of type soundness, so the compiled body and the import may differ on stacks that the compiler never produces, and the simulation fails there.  The entry's code, whose argument words the proof knows, avoids the question. |
| A new constructor of `Verified.Wasi.Command` in this round | The constructor reaches the 43 files of `Verified/Wasi/` that handle `Command.sys`.  It is the design for effectful calls and the next step of the second level. |
| A range check in the compiled WebAssembly code, as `LeanExe.Wasi.Call.reject` does for WASI | The bridge checks once for both targets, and the contract's domain proofs exclude the rejected words, so the theorems need no rejection in the module.  A program that needs a specified result outside a range can test the argument in Lean. |
| A Wasmtime host built for each program with its bridge linked in | `dlopen` of the bridge keeps one host for every program, and the bridge's table names the imports. |
| A second relocation proof beside the WASI one | `Verified/Foreign/Relocation.lean` restates the WASI induction for any shift rather than changing `Verified/Wasi/Relocation.lean`, which every WASI module depends on.  The WASI forms should become its instances. |

## Open questions

1. Where the first level lives.  Recommendation: add `Expr.foreign` to the pure compiler and quantify its specifications over the host environments that the contracts admit, so that a call may occur anywhere in a pure program.  The prototype's entry form serves one call on the entry's parameter.
2. How a call inside an expression meets its domain.  Recommendation: give each binding a total meaning when the domain is decidable in C, by a check in the bridge that returns a specified reply outside the domain without calling the C function, as WASI's rejection returns errno 61, so that no theorem needs a precondition about the arguments of inner calls.  A binding whose domain C cannot decide keeps the precondition, and the compiler states it as a premise about the program's calls.
3. How effectful calls enter the WASI frontend.  Recommendation: `Action.foreign` and `Command.foreign` as above, and make the stream imports of `verified_compile_wasi` optional, so that a program that calls only C functions imports only them.
4. How the Wasmtime host reports a rejected call.  In the test, Wasmtime 44's C API returned the trap that the callback creates with `wasmtime_trap_new` as a `wasmtime_error_t`, so the host exits with status 1, the status of an engine error, and the test checks the bridge's message.  Recommendation: have the bridge's callback record the rejection in the host's state and report it with the status of a trap, 2.
5. The native trap code of a rejection.  Recommendation: add the code 4 and the bridge's message to `LeanExe.Native.trapCode` with the native simulation of the next step, which needs it.
6. Windows of `Bytes` arguments.  Recommendation: reuse `GuestFrame` and `ShownAt` of the WASI host assumptions and the ownership of `FillResult`, a call that takes a buffer and returns it.
7. One relocation proof.  Recommendation: give `Verified.Wasi.Relocation` a shift parameter and derive both forms from one induction, in a change that rebuilds the WASI compiler once.
8. File theorems.  Recommendation: state `encode p.module = .ok bytes ∧ decode bytes = .ok p.module` for the linked module, as `p.bytes` does for a module without imports.
9. Locale and other process state that a contract assumes.  Recommendation: state it in the binding's documentation and in the trust base of each program, and test it in the native executable and the Wasmtime host, neither of which calls `setlocale`.

## Prototype

The prototype adds [the bindings](../Verified/Foreign/Binding.lean), [the relocation](../Verified/Foreign/Relocation.lean), [the linked module](../Verified/Foreign/Module.lean), [the native translation and the bridge](../Verified/Foreign/Native.lean), [the command](../Verified/Reflect/Foreign.lean), and [the example](../Verified/Examples/Foreign.lean), the option `--foreign PATH` of the Wasmtime host, `hosts/foreign/word_abi.h`, and `make foreign`.  The command adds `p.pure` and its declarations, `p.bindings`, `p.entries`, `p.module`, `p.pure_imports`, `p.profile`, which `Verified.Wasi.Relocation.checkProfile_sound` decides, `p.f.implements` for each entry, and `p.translation`.  It needs the callee's `ImplementsPureA`, which `verified_compile` states only for a scalar function whose code its rules prove independent of the store.

| Theorem | Statement |
|---|---|
| `Verified.Foreign.Relocation.run_transport` | A run of a relocated function equals the original run at every fuel. |
| `Verified.Foreign.entry_implements` | Every entry computes its callee on the reply of its C function, under the contract. |
| `compiled.classify.implements` | `ImplementsPureIn (upper.Holds 0) false compiled.module 5 upper.domain classify` |
| `upperModel_meets` | The model of the bridge meets the contract of `toupper`. |
| `classify_lower`, `classify_eof` | The export returns 65 on 97 and 99 on -1 in every host environment that meets the contract. |

Each of the example's theorems prints the axioms `propext`, `Classical.choice`, and `Quot.sound`.  `make foreign` writes the module with `tools/Emit.lean`, the translation's C text, the bridge, and the bridge of a binding whose result type is `long`, with `tests/foreign/Emit.lean`, which also runs the cases of `tests/foreign/cases.txt` in Talos with `upperModel`.  It compiles the native executable and the bridge's shared library, requires the C compiler to reject the wrong bridge, and runs each case as a native executable and under the Wasmtime host.  The cases cover lower-case and other letters, `EOF`, the ends of `unsigned char`, and two words outside `int`, which both targets reject.
