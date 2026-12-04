# LeanExe Wasm-to-C translator: design and plan

## Goal and end-to-end theorem

The translator converts the Talos module that `verified_compile` produces to a program in a small subset of CompCert's C, with a Lean proof that the C program computes what the module computes.  Composed with the existing `p.f.implements` theorems, every reflected Lean function gets a theorem about a C function, and CompCert compiles that C to x86-64 or AArch64.

The pipeline, with the status of each step:

1. Lean definition → typed source program: the reflector, with kernel-checked meaning equations (exists).
2. Typed program → Talos `Module`: the verified compiler, `Prog.correctWith` (exists).
3. Talos `Module` → C-subset program: this translator, with a new simulation proof.
4. C-subset program → C text: a printer, unverified, checked on every build by comparing the Clight that CompCert's `clightgen` produces from it with the program Lean generated.
5. C text → machine code: CompCert, proved in Rocq.

The target theorem, `p.f.native`, corresponds to `ImplementsA`.  From any C state that corresponds to a Talos store and arguments meeting `ImplementsA`'s premises, the translated C function terminates and either returns words that represent `f x`, in a heap that meets the allocator invariant and the postcondition, or returns with the code of a trap in `lx_status`, which is allowed only when `aborts` holds.  `NativeA`, the statement of `p.f.native`, includes the cap and region conclusions of `ImplementsA`: the memory caps are unchanged, and every nonempty region of the heap disjoint from the moved blocks keeps its bytes, remains a region of the final heap, and is disjoint from the result.  A host that calls a second function after the first can therefore build its input from regions that the first call left unchanged, as well as from the first call's result, later allocations, and scalars.  For the translation without the alignment test, the statement is `NativeAlignedA`, which adds the premise that the input is aligned (`AlignedInput`) and concludes, in addition to the conclusions of `NativeA`, the alignment of the final heap and of the blocks of the result.

What stays trusted afterwards:

- Lean's kernel, with `propext`, `Classical.choice` and `Quot.sound`.
- The Lean transcription of the C subset's semantics, checked against CompCert by testing (section 6).
- The printer and CompCert's unverified front end, checked per build with `clightgen`.
- CompCert's correctness theorem, its unverified assembler and linker, the C library and its start-up code, the OS, and the C host that places arguments and calls the function.
- The CPU.

What stops being trusted: Talos's fidelity to the Wasm specification, the Wasm encoder and decoder, and Wasmtime.  Talos becomes an intermediate language whose execution semantics only the proofs use.  Talos's definitions of the store and of memory remain in the statement of `p.f.native`, which relates the C memory to a Talos store.

Not in scope: Wasm features outside the subset, WGSL kernels, verified I/O, and performance work beyond what CompCert does.

## Input: the Wasm subset and the semantics to simulate

The verified compiler emits 76 instruction forms, one memory, four i64 globals, and no imports, tables, or exceptions.  The translator accepts exactly the modules that pass a decidable subset check (milestone M0), so the proof concerns no other module.  For the WASI modules of [the foreign imports](foreign-imports.md), the check also admits `load32` and `store32` and an empty table of function references with 32-bit indices and its exports, which no instruction of the subset reads.

**Module shape** (`compileWith` in `Verified/Compile.lean`):

- Functions: 0 is `alloc` and 1 is `release` (the runtime); the program's functions start at 2; then one entry per depth-taking function, which calls it with depth 0; then the wrappers, which push table addresses before calling their callee.
- Memory: one, `pagesMin` = max(16, pages the tables need), `pagesMax` = 65,535.  The data segments write the constant tables from the heap base, 4096.
- Globals: four mutable i64 values: the bump pointer (4096 or the end of the tables), the free-list head, and the allocation and free counters.
- Exports: `alloc`, `release`, each function by name, the wrappers, the memory and the two counters.
- Locals: parameters are i64, f64, or f32, and each function also has an i64, an f64, and an f32 local for every position it uses.

**Instruction forms**, from the code generators in `Verified/` (`Compile.lean` and the `Tree*` and `ListFold*` code files), `LeanExe/Runtime/` and the allocator programs in `LeanExe/ProofKit/`, against Talos `87e3aa5`, with the byte loads and stores of `Verified/Bytes/`:

| Group | Forms | Count |
| --- | --- | --- |
| i64 arithmetic and comparison | `constI64` `addI64` `subI64` `mulI64` `divUI64` `remUI64` `andI64` `orI64` `xorI64` `shlI64` `shrUI64` `shrSI64` `eqI64` `neI64` `ltUI64` `leUI64` `geUI64` `ltSI64` `leSI64` `eqzI64` | 20 |
| i32 | `const` `eq` `eqz` `and` `wrapI64` `extendUI32` | 6 |
| Variables | `localGet` `localSet` `localTee` `globalGet` `globalSet` | 5 |
| Memory | `load64` `store64` `load8U` `store8` `memorySize` `memoryGrow` | 6 |
| Control | `block` `loop` `iff` `br` `br_if` `call` `ret` `unreachable` | 8 |
| binary64 | `f64Const` `f64Add` `f64Sub` `f64Mul` `f64Div` `f64Eq` `f64Lt` `f64Le` `f64Sqrt` `f64Abs` `f64ConvertI64U` `f64ReinterpretI64` `i64ReinterpretF64` `i64TruncSatF64U` | 14 |
| binary32 | `f32Const` `f32Add` `f32Sub` `f32Mul` `f32Div` `f32Eq` `f32Lt` `f32Le` `f32Sqrt` `f32Abs` `f32Nearest` `f32ConvertI64U` `f32ConvertI32S` `f32ReinterpretI32` `i32ReinterpretF32` `i64TruncSatF32U` `i32TruncSatF32S` | 17 |

The count comes from a text search, and M0 replaces it with the decidable check.  These facts about how the forms are used determine the design:

- Branches leave more than one level: tail bodies branch to `exitLabel` and `nextLabel` through nested `iff`s, whose depth grows by one per level.
- Every `block`, `loop` and `iff` has at most one result, for example `.iff 0 1 … [.i64]`.
- Every memory access is 8 bytes wide, except the byte loads and stores of byte buffers (`Verified/Bytes/`).  `memory.size` and `memory.grow` appear only in the allocator's growth code.
- Division and remainder are guarded against a zero divisor by the emitted code.  The translator still handles zero, because its theorem covers every module in the subset.
- f64 negation is emitted as subtraction from −0, and `Float.ofBits` as a reinterpretation followed by adding −0, which canonicalizes NaN.

**The semantics to simulate** is Talos's big-step, fuel-indexed `run` in `Semantics.lean`:

- `run fuel m id st args` takes the top `numParams` arguments, reversed, as `Locals.params`, zeroes the declared locals, runs the body with `exec`, and returns the top `results.length` values.
- `execOne` returns a `Continuation`: `Fallthrough`, `Break k`, `Return`, `Trap store msg`, `Invalid`, or `OutOfFuel`.  `ReturnCall` and `Throwing` never arise in the subset.
- `block`, `loop`, and `iff` each consume one unit of fuel.  `Break 0` leaves a block or `iff` keeping its top `resultArity` values, `Break 0` to a loop re-runs it with one less fuel, and `Break (k+1)` becomes `Break k`.
- `call` runs the callee with one less fuel.
- `load64` and `store64` trap with `"out of bounds memory access"` when `a + off + 8 > pages × 65536`, and otherwise they read or write 8 little-endian bytes.  `load32` and `store32` trap when `a + off + 4 > pages × 65536`, and otherwise they read or write 4 little-endian bytes.  `load8U` and `store8` trap when `a + off + 1 > pages × 65536`, and otherwise `load8U` reads one byte as an unsigned i32, and `store8` writes the low byte of its i32 value.
- `memory.grow` succeeds when `pages + delta ≤ memoryCap`, the cap recorded in the store, and returns the old page count, and otherwise it returns −1.  `memory.size` returns the page count as an i32.
- Float operations are Talos's IEEE 754 functions on bit patterns.  Every NaN result is the positive canonical quiet NaN.  `abs` acts on the bits.
- `unreachable`, and division or remainder by zero, return `Trap`.

The existing theorems need only part of this.  `ImplementsA` is stated with `Runs aborts`: there is an `N` such that for every fuel ≥ `N`, `run` returns `Success` satisfying the postcondition or, when `aborts`, `Trap st "unreachable"`.  The translator's theorem therefore has to cover runs that end in `Success` or `Trap`, and never `Invalid` or `OutOfFuel`.

## Target: the C subset and its Lean semantics

The proofs target CompCert's Clight in the form `clightgen` produces: after `SimplExpr` and `SimplLocals`, with parameters and locals as temporaries.  VST verifies programs in this form, and CompCert proves both passes.  The Lean copy transcribes the big-step semantics of `ClightBigstep.v`, which CompCert relates to the small-step semantics by `bigstep_semantics_sound`.  The big-step semantics has no `goto`, so the translator never emits one.

**What the generated C uses** (prefix `lx_` throughout):

- Types: `unsigned int`, `int` (comparison results), `unsigned long long`, `float`, `double`, `unsigned char`, and pointers to these.
- Globals: `lx_mem`, an array of `unsigned long long` holding the linear memory, zero-initialized; `lx_pages`; `lx_g0` to `lx_g3`, the Wasm globals; `lx_r0_i`, `lx_r0_l`, `lx_r0_d`, `lx_r0_f`, `lx_r1_i`, …, the result globals of functions with several results, one `unsigned int`, one `unsigned long long`, one `double`, and one `float` per position; `lx_pun`, an array of one `unsigned long long`, the scratch cell for reinterpreting bits; `lx_status`, the code of a trap, 0 while none has occurred.
- Locals: one C local per Wasm local and per operand-stack slot, plus `brk` for multi-level branches.  None has its address taken, so `SimplLocals` converts them all to temporaries.
- Expressions: integer constants, temporaries, global variables, dereferences of `lx_mem` and `lx_pun`, each cast to a pointer to the type it is read or written at, with no address-of, the binary operators at the types above, and casts between the scalar types.  Float constants are printed as literals, and `clightgen` exports them as bit patterns, so the per-build check (section 6) compares them exactly.
- Statements: `Sset`, `Sassign`, `Scall`, `Ssequence`, `Sifthenelse`, `Sloop`, `Sbreak`, `Scontinue`, `Sreturn`, `Sskip`.
- Built-ins: two.  `__builtin_fsqrt` stays a call in `clightgen`'s output, an `Scall` of the external function `EF_builtin "__builtin_fsqrt"`, which the program declares, and its semantics is `Float.sqrt` (`Builtins0.v`).  `__builtin_fabs` becomes the unary operator `Oabsfloat` in CompCert's front end (`cfrontend/C2C.ml`, line 974), and its semantics is `sem_absfloat` (`cfrontend/Cop.v`, line 490), which is `Float.abs` (`lib/Floats.v`, line 279), `Babs` with `abs_nan` (line 215), which keeps a NaN's payload and clears its sign.  Both definitions in the Lean copy are part of the trusted base.
- No other external function.  A trap stores its code in `lx_status` and returns, as section 4 describes.

**Transcription plan.**  Each Lean definition names the CompCert 3.18 definition it copies.  The copy keeps CompCert's names so a reviewer can read the two side by side, and it keeps only the cases the translator can reach:

| Lean part | CompCert 3.18 source | What is kept |
| --- | --- | --- |
| Values and integers | `common/Values.v`, `lib/Integers.v` | `val`; the `Int` and `Int64` operations used, over Lean's fixed-width integers |
| Floats | `lib/Floats.v` | `add`, `sub`, `mul`, `div`, `sqrt`, `cmp`, `of_longu`, `to_longu`, `of_int`, `to_int`, single↔double, `of_bits`, `to_bits`; the NaN result is a parameter |
| Memory values | `common/Memdata.v` | `memval` (bytes and `Undef` only), `encode_val`, `decode_val`, `size_chunk`, `align_chunk` |
| Memory | `common/Memory.v` | blocks for globals, permissions, `load`, `store`, `valid_access` with its alignment test |
| Operators | `cfrontend/Cop.v` | `sem_cast`, `sem_binary_operation` and `sem_shift` for the emitted type pairs |
| Expressions | `cfrontend/Clight.v` | `eval_expr`, `eval_lvalue`, `deref_loc`, `assign_loc`, `function_entry2` |
| Statements and calls | `cfrontend/ClightBigstep.v` | `exec_stmt`, `eval_funcall`, `outcome_result_value` |
| Initial memory | `common/Globalenvs.v` | `init_mem` for `Init_int64`, `Init_space`, `Init_int32` |
| Externals | `common/Events.v`, `common/Builtins0.v` | `EF_external` has the parameter `external_functions_sem` as its semantics, and the translator calls no such function; the built-ins `__builtin_fsqrt` and `__builtin_sqrt` are `Float.sqrt`, and `__builtin_fabs` and `__builtin_fabsf` are `Float.abs` and `Float32.abs` |

These rules keep the copy faithful to CompCert:

- **Undefined stays undefined.**  Where CompCert returns `None` or `Vundef`, so does the copy: a shift by the type's width or more, division or remainder by zero, a float-to-integer conversion out of range, a misaligned or out-of-bounds access, and a read of `Undef`.  A stuck program has no outcome, so no theorem can depend on it.
- **NaN is a parameter.**  CompCert chooses NaN results per architecture: the default NaN is negative on x86-64 and positive on AArch64, and operand payloads may propagate.  The copy leaves the choice abstract, so every theorem holds under the NaN rules of each `Archi` instance.  A result that is a number or an infinity is the result of Talos's `Wasm.IEEE64` or `Wasm.IEEE32`, the functions that the translation simulates, which LeanExe's `F64*` and `F32*` lemmas relate to Lean's `Float` and `Float32`.  Talos computes the conversions between the two formats with Lean's native floats, so the copy defines `of_single` and `to_single` from Talos's exact rounding helpers.
- **Pointer width is a parameter.**  `Archi.ptr64` selects 64-bit pointers, as on x86-64 and AArch64, or 32-bit pointers, as on ARM, and the copy keeps CompCert's branches on it.  The translation's proofs hold at both widths, since every offset into `lx_mem` lies below 2^32: a memory has at most 65,535 pages.
- **No rule, no outcome.**  The AST type covers all of Clight, so the `clightgen` output always parses.  Constructs outside the subset have no evaluation rule.

An executable evaluator, `LClight.run` with fuel, is proved sound against the relation, and the conformance tests of section 6 run it.  The effort table below estimates the copy at 2,500 to 4,000 lines of Lean.  Its transcribed files in `LeanExe/Native/Clight/` hold about 2,800 lines, not counting the evaluator, its soundness proof, and the determinism proofs.

## Translation scheme

The translator is a Lean function `translate : Module → Option LClight.Program`.  It returns `none` when the subset check or the static stack analysis fails, and the theorem covers every `some`.  Each Wasm function becomes one C function.  Every value is stored in a C temporary named by its position, and a trap returns from the function at once, so no operation follows it.

**Functions left out.**  A module in the subset translates, but the translation leaves out functions with these forms, and `verified_compile` adds no `p.f.native` for them: a function that uses a form of a later milestone; a function with several results that branches to its own outermost label, which returns in Talos; and a function that calls one left out.  The second restriction excludes the result globals from the relation for branches.  Every function of the corpus translates.

**Static stack analysis.**  Locals and operand-stack slots become C locals named by index, height, and type: `l3`, `s5_l` (i64), `s5_i` (i32), `s5_d` (f64), `s5_f` (f32).  The analysis computes the type stack at every instruction, which is possible because every block type here has no parameters and at most one result.  A mismatch makes `translate` return `none`.  Declared Wasm locals are assigned 0 at entry, as `Function.toLocals` zeroes them, and stack slots are written before they are read.

**Functions and calls.**  A function with no result returns `void`, and one with one result returns that scalar.  With two or more results, it writes result `i` to the global `lx_r<i>_<t>` of its type, where `t` is `i`, `l`, `d`, or `f`, and returns `void`, and the caller copies the results into its stack slots immediately after the call, before its test of `lx_status`.  The program holds the result globals of as many positions as its function with the most results, and such a function returns only by `ret` or at the end of its body, as the restrictions above require.  Arguments are the top `n` slots, deepest first, which matches Talos's reversal of the top `numParams` values.  The call-depth parameter is an ordinary `unsigned long long`.  A function is `lxf_<name>` when the module exports it under a name that is a C identifier, and `lxf_<index>` otherwise: a bare export name can be a C keyword, as `double` is, or collide with a library function or with the `lx_` globals.  A call whose result is stored has the form that `clightgen` produces from `x = f(args);`, a call into a temporary of its own, one per call site, followed by a copy to the slot.

**Traps.**  A trap stores its code in `lx_status`, one of unreachable, out of bounds, and divide by zero, and returns from the function at once, with `return;` in a function without a result and `return 0;` at the result's type otherwise.  After a call to a function that can trap, directly or through its own calls, the caller tests `if (lx_status != 0) return …;` before it copies the results, so a trap leaves every C frame up to the exported function without running more of its code.  The translator tests after every call, at the cost of one load and one branch, and a static pass over the call graph could omit the test after a call to a function that cannot trap.  The host reads `lx_status` after the exported function returns: 0 means that the call returned its results, and any other value names the trap.  No external function is called, so the proof has no assumption that one never returns.

**Control flow.**  Every `block`, `loop` and `iff`, and the function body itself, becomes a loop the body leaves with `break`:

- `block`: `for (;;) { body; break; }`
- `loop`: the same shape, where a branch to the loop is `continue`
- `iff`: `for (;;) { if (cond != 0) { then } else { else } break; }`

A branch first copies the target's kept values (at most one) into the target's result slot, then:

- to depth 0, it is `break` for a block or `iff`, and `continue` for a loop;
- to depth `k` ≥ 1, it is `brk = k; break;`.

After every construct the translator emits a dispatch, which does nothing unless a branch left the construct by more than one level: `if (brk != 0) { brk = brk - 1; if (brk == 0) <break or continue, for the parent> else break; }`.  `br_if` wraps the same code in `if (cond != 0)`.  `ret` copies the results and returns.  The encoding needs no `goto`, so the big-step semantics covers it.

**Memory.**  `lx_mem` holds `LX_CAP` pages and `lx_pages` is the current page count.  `LX_CAP` is the argument `cap` of `translate`, which rejects a module whose initial pages exceed it and a cap above 65,535 pages, the most that the compiled modules declare.  `verified_compile` uses `nativeCap`, 4,096 pages or 256 MiB, unless its option `(cap := C)` gives the module `C` pages: a larger static `lx_mem` approaches the 2 GiB limit on static data under the small code model, and every translated case of the corpus fits, as does the slew planner's bound of 123,464 bytes.  The RCV tabulators take 11,520 pages, 720 MiB, which hold the call of their export on every file of up to 8,800,000 bytes and leave about 26 MiB free below `lx_in` in the 1 GiB of RAM of [the bare-metal machine](native-bare-metal.md#target-machine).  Each function keeps the memory's size in bytes in the temporary `lim`, `lim = (unsigned long long) lx_pages * 65536ULL;`, which it sets at entry, after each call of a function of the module that returns without a trap, and after each `memory.grow` that succeeds, the only statements after which `lx_pages` can differ.  A `load64` with offset `off` computes its address in the `i64` slot at the height of its address, here `s4`, and compares it with `lim`:

```c
s4_l = (unsigned long long) s4_i + 16ULL;           /* off = 16; 64-bit sum, no wrap */
if (s4_l + 8ULL > lim) { lx_status = 2U; return 0ULL; }
if ((s4_l & 7ULL) == 0ULL) s4_l = lx_mem[s4_l >> 3ULL];   /* aligned: one 8-byte load */
else s4_l = (unsigned long long) ((unsigned char *) lx_mem)[s4_l]
          | (unsigned long long) ((unsigned char *) lx_mem)[s4_l + 1ULL] << 8ULL
          | ...                                     /* eight byte loads, little-endian */
```

`store64` has the same form, with eight byte stores of `(unsigned char) (v >> 8 k)` on the unaligned path.  `load8U` and `store8` compute the address and test the bound in the same way for one byte, and then access one `unsigned char` of `lx_mem`: `s4_i = (unsigned int) ((unsigned char *) lx_mem)[s4_l]`, and `((unsigned char *) lx_mem)[s4_l] = (unsigned char) s5_i`, whose conversion to `unsigned char` reduces the value modulo 256, which is `store8`'s meaning.  `load32` and `store32` test the bound for four bytes and access four bytes at every address: `load32` converts the four byte loads that `loadBytes` combines to `unsigned int`, and `store32` copies its value to the `i64` slot above its address, `s5_l = (unsigned long long) s5_i`, and stores its four bytes as `store64` does on its unaligned path.  The byte-wise expressions are emitted inline rather than as helper functions, which would add calls and their `lx_status` tests, and the proof covers them once, for every address.  `memory.size` reads `lx_pages`.  `memory.grow` adds in 64-bit arithmetic, succeeds when the sum is at most `LX_CAP`, and otherwise yields `0xFFFFFFFF`, exactly Talos's rule with the store's cap set to `LX_CAP`.  Bytes past `lx_pages` hold the same values in both semantics, because every write is bounds-checked and neither semantics changes a byte on growth.

**Initialization.**  `lx_g0` to `lx_g3` and `lx_pages` have static initializers.  `lx_init()` writes the data segments into `lx_mem` with straight-line stores: a word store for each 8-byte-aligned word that a segment covers, and a byte store for each other byte.  A static initializer on `lx_mem` itself would put the whole array into the binary, and a copy loop from a constant table would need a loop invariant in the proof.  The stores' text grows with the data, as a table would.  `initStores`, which writes them, recurses structurally on the segment's bytes, so the kernel computes `lx_init` when a proof evaluates the translation, as the instances of [N](../clightn/README.md) do.  The host calls `lx_init()` once before anything else.

**Numeric operations.**  Integer operations map one-to-one, with the guards CompCert's semantics needs:

| Wasm form | C shape | Why |
| --- | --- | --- |
| `shlI64`, `shrUI64` | `a << (b & 63)`, `a >> (b & 63)` | Wasm masks the amount; CompCert leaves a shift by 64 or more undefined |
| `shrSI64` | `(unsigned long long) ((long long) a >> (b & 63))` | CompCert defines the conversions to and from `long long` as the wrap modulo 2^64 and the shift of a `long long` as the arithmetic shift, which C11 leaves to the implementation |
| `ltSI64`, `leSI64` | `(unsigned int) ((long long) a < (long long) b)` and `<=` | CompCert compares two `long long` operands signed |
| `divUI64`, `remUI64` | `if (b == 0) { lx_status = LX_DIV0; return 0; }`, then `a / b` | Talos traps; C leaves it undefined |
| comparisons, `eqz` | `(unsigned int)(a < b)` | C comparisons yield `int` |
| `wrapI64`, `extendUI32` | casts between `unsigned int` and `unsigned long long` | |
| f64 and f32 `add`, `sub`, `mul`, `div`, `sqrt` | C operator or `__builtin_fsqrt`, then `if (t != t) t = canonical NaN`, the NaN stored as an integer in `lx_pun` and loaded as a double or a float | CompCert's NaN choice differs by architecture; Talos always gives the positive canonical NaN |
| `eq`, `lt`, `le` on floats | C comparisons | IEEE 754 comparisons on both sides |
| `abs` | for a double, `__builtin_fabs`, the operator `Oabsfloat`; for a float, its bits through `lx_pun` with the mask `0x7FFFFFFF` | `Float.abs` keeps the payload and clears the sign, as Talos's `abs` does; CompCert's absolute value of a float goes through `double`, which quiets a signaling NaN |
| reinterpretations, NaN and infinite constants | through `lx_pun`: store as one type, load as the other | exact on the bits; `encode_val` and `decode_val` define it for numeric chunks |
| finite constants | exact hexadecimal literal, negated for a negative constant | `clightgen` reads a negative literal as `Oneg` of the positive one, which is exact |
| `f64ConvertI64U`, `f32ConvertI64U`, `f32ConvertI32S` | C casts | CompCert's `of_longu` and `of_int` round correctly |
| `trunc_sat` (three forms) | NaN → 0, below the range → the minimum, at or above 2^64 or 2^31 → the maximum, else the C cast | bare cast is undefined out of range |
| `f32Sqrt` | `(float) __builtin_fsqrt((double) a)` | correct because binary64 has at least 2 × 24 + 2 bits; `double_round` proves it on Talos's integer definitions |
| `f32Nearest` | integer code on the bit pattern: exponent test, then round half to even on the significand | CompCert has no builtin; integer reasoning avoids a floating-point proof |

The result is ordinary C99 that `ccomp` compiles with one option, `-fno-common`, which makes `lx_mem` and `lx_pun` definitions rather than common symbols so that `ccomp` addresses them without the global offset table.  `clightgen` reads the same text for the per-build check.

## Correctness theorem and proof architecture

One simulation theorem, `translate_correct`, relates every Talos `run` that ends in `Success` or `Trap` to a terminating C execution with matching results.  Its proof is an induction on Talos's fuel.  `p.f.native` then follows from `p.f.implements` in a few lines per function.

| Proof question | Source and connection |
|---|---|
| Which modules translate, and what program is produced? | [The subset check](../LeanExe/Native/Subset.lean) admits the module, and [the translator](../LeanExe/Native/Translate.lean) constructs its Clight program. |
| What does the target program mean? | [The Clight definitions](../LeanExe/Native/Clight/Clight.lean) and [big-step semantics](../LeanExe/Native/Clight/Bigstep.lean) define expressions, statements, and calls.  [Determinism](../LeanExe/Native/Clight/Determinism.lean) relates different derivations under its trace and external-function premises. |
| How does one call simulate Talos? | [Control proofs](../LeanExe/Native/Proof/Control.lean) and [call proofs](../LeanExe/Native/Proof/Calls.lean) prove the lemmas of [the simulation theorem](../LeanExe/Native/Proof/Correct.lean). |
| How does the compiled source theorem apply to C? | [Native composition](../LeanExe/Native/Proof/Native.lean) applies the simulation to an execution theorem.  [Initialization](../LeanExe/Native/Proof/Init.lean) establishes the relation for the store produced by `lx_init`. |
| How does a checked printed file relate to the proof? | [The Clight comparison](../LeanExe/Native/ClightCheck.lean) checks the parsed file against the translated program.  [The export proof](../LeanExe/Native/Proof/Export.lean) handles `clightgen`'s removal of `Sskip` sequences and its printed loop forms. |
| How does a call become a whole-program result? | [The generated-main proof](../LeanExe/Native/Proof/Main.lean) places a call in a complete Clight program.  [The Rocq composition](../rocq/README.md) transfers the corresponding CompCert termination to Asm under its compilation premises. |

**The relation.**  `Match σ (st, s) (le, m)` relates a Talos store and frame to a C temporary environment and memory at a point whose static type stack is `σ`:

- Locals: each `l_i` holds `s.get i`, as `Vint`, `Vlong`, `Vsingle` or `Vfloat` of the same bits.
- Stack: `s.values` has length `|σ|`, and slot `k` holds the value at depth `|σ| − 1 − k`.
- Globals: the blocks of `lx_g0` to `lx_g3` hold the encoding of `st.globals`.
- Memory: every byte of `lx_mem` below `LX_CAP × 65536` equals `st.mem.bytes` at that address and can be written; `lx_pages = st.mem.pages ≤ LX_CAP`; and the store's first memory cap, `st.memoryCaps[0]`, is `LX_CAP`.
- `brk` and `lx_status` are 0, and `lim` holds `st.mem.pages × 65536`.  The result globals can be written.  `lx_pun`, the values of the result globals, and slots above the stack are unconstrained.

**Outcomes.**  Each Talos continuation corresponds to one C outcome:

| Talos | C |
| --- | --- |
| `Fallthrough st' s'` | normal completion, with `Match` at the next point |
| `Break k st' s'` | `break` or `continue` with `brk` set as section 4 encodes it, and the kept value already in the target's result slot |
| `Return st' vs` | `return`, with the result or with the result globals holding `vs.take results.length` |
| `Trap st' msg` | `return` from every frame up to the exported function, with `lx_status` holding the code for `msg` (unreachable, out of bounds, or divide by zero) and the globals and memory matching `st'` |

**Proof layers**, bottom up, with rough sizes:

1. **Lean Clight lemmas** (1,000–2,000 lines): load after store; punning round trips for the four scalar types; agreement of little-endian `decode_val` with Talos's `Mem.read64` and `write64`; evaluation of each expression shape the translator emits; determinism of the big-step relation relative to the trace, in [the determinism proofs](../LeanExe/Native/Clight/Determinism.lean).
2. **Instruction lemmas** (3,000–5,000 lines): one per form.  If `execOne` gives `Fallthrough` or `Trap` from a matched state, the instruction's C statement completes normally with `Match`, or returns with the right code in `lx_status`.  Most are 20–60 lines, and the float forms cite layer 4.
3. **Control and calls** (3,000–5,000 lines): a mutual induction on fuel over `execOne`, `exec`, and `run`, following Talos's own mutual definition.  It covers sequences, the loop wrappers and the `brk` dispatch, `br`, `br_if`, `ret`, function entry through `function_entry2`, and calls with the test of `lx_status` after them.  A loop that re-runs itself and a call each use the hypothesis at fuel − 1, where Talos spends fuel.
4. **Float lemmas** (1,000–3,000 lines): canonicalization equals Talos's NaN result for every NaN choice CompCert might make; the `trunc_sat` guards; f32 square root through binary64 (the double-rounding lemma); `f32Nearest` by integer arithmetic; the conversions agree with Talos's IEEE 754 functions.  LeanExe's existing `F32*` and `F64*` lemmas in `LeanExe/ProofKit` cover part of this.
5. **Module theorem.**  `translate_correct`: if `translate LX_CAP m = some p` and `run fuel m id st args` returns `Success vs st'` or `Trap st' msg`, then from any C state matching `st` and the arguments, `eval_funcall` of the C function terminates with results matching `vs` and a state matching `st'`, or terminates with the code for `msg` in `lx_status` and globals and memory matching `st'`.
6. **Initialization.**  `lx_init_correct`: running `lx_init` from CompCert's initial memory gives a state matching Talos's `Module.initialStore`, with the cap set to `LX_CAP`.  The allocator invariant and the tables of `compileWith_initialStore` do not depend on the cap, so they hold of that store for the first call.
7. **Composition.**  `ImplementsA.native` takes `p.f.implements` and `translate_correct`.  It picks a fuel at least the `N` from `Runs` and concludes, for a C memory related to the store, that the call terminates in a memory related to a final store that meets the postcondition of `p.f.implements`.  The bytes are equal, so every heap reading of that postcondition applies unchanged.

**The statement of `p.f.native`.**  `NativeA`, which `p.f.native` states for the function's translation, assumes `ImplementsA`'s premises on the store, the heap, and the arguments, and the following of the C side.  For the translation without the alignment test, `NativeAlignedA` adds the premise `AlignedInput`: the heap is aligned (`Heap.Aligned`: `top` and the root and capacity of every free block are multiples of 8), every object the call consumes has a pointer and a capacity that are multiples of 8, and every region it reads starts at a multiple of 8.  After a return it concludes, in addition to the conclusions of `NativeA`, `heap'.Aligned` and `AlignedOutput`: every block that the result owns starts and ends at a multiple of 8.  A host can then meet `AlignedInput` at its next call for an argument built from the result, from regions that the first call left unchanged, and from later allocations.  The environment `E` finds `lx_status`, the C globals `lx_g<i>`, `lx_pages`, `lx_mem`, the scratch cell `lx_pun`, the external function `__builtin_fsqrt`, the result globals of `unsigned int`, `unsigned long long`, `double`, and `float` for each position below `E.nres`, at least the translation's number of positions, and every function of the translation, in distinct blocks (`EnvOk`).  The memory relates the C globals and `lx_mem` to the store, keeps `lx_pages`, the result globals, and `lx_pun` writable with their contents otherwise unconstrained (`StoreRel`), and holds 0 in `lx_status` (`StatusRel`).  `start` proves every premise on the environment for the program's own global environment and the memory that `lx_init` leaves.

**What `verified_compile` adds.**  For a module in the subset, the command evaluates the parts of `translate nativeCap p.module`, with `nativeCap` 4,096 pages or the cap of the option `(cap := C)`: from one translation of each function, the functions that each one's C function calls (`callInfos`), and from these the list of the functions that the translation contains (`funcsOfParts`, in [the per-function parts](../LeanExe/Native/Proof/Parts.lean)).  The kernel checks one theorem, `p.translation_funcs`, that the translation exists and that its list of functions is that list.  `p.translation` is that translation, made irreducible after its equation `p.translation_eq`, so that later proofs use the equation rather than unfold the translation.  For every definition `f` whose function the translation contains, `p.f.native` follows from `p.f.implements`, the equation, and the function's membership, as `NativeImpl` states, or `NativeTablesImpl` for a wrapper.  The C text comes from the executable `native-verified`, which runs the same translator.  Its native build, `native-verified build`, writes the `.c` file, has `clightgen` read that file, compares the Clight that `clightgen` gives with the translation, and compiles the same file with `ccomp` only when they match.  The per-build comparison therefore covers the printer and the write of the file together, and no file theorem is needed for either.

**Why the result transfers to the binary.**  The C execution terminates, after a trap as well as after a return of results.  `NativeA` states that a terminating execution of the Lean copy exists.  The copy's big-step relation is deterministic relative to the trace for every semantics of external functions that meets `ExtSem.Determ`, which CompCert's `ec_determ` implies: two executions of a call from one memory whose traces agree up to the length of the shorter have the same trace, final memory, and result (`eval_funcall_determ_prefix` in [the determinism proofs](../LeanExe/Native/Clight/Determinism.lean)).  `NativeA.unique` in [the uniqueness corollary](../LeanExe/Native/Proof/Unique.lean) concludes that every execution of the call whose trace agrees in this way with the trace of the execution that `NativeA` asserts meets the conclusions of `NativeA`.  The result of `LClight.run` that the differential test compares with `ccomp -interp` is therefore the result of every derivation from the same state with the same trace, including derivations through rules that `run` does not follow.  A rule that gives an outcome to a state from which `run` finds none would still pass the tests and could still be used in a proof, and only review checks for it, except in the programs of [the table of instances of N](../clightn/README.md#the-programs), whose executions proofs through N carry to CompCert's Clight.  CompCert's `bigstep_semantics_sound` is about a whole program: its judgment `bigstep_program_terminates` requires a `main` of type `int(void)`, called with no arguments from the memory of `init_mem`, whose result is an `int`.  The translator's theorems conclude `eval_funcall` of one function, so one more step gives a theorem about a program.  The Lean copy has the program-level judgment `bigstep_program_terminates`, and for arguments fixed in advance, `bare_program` (`LeanExe/Native/Proof/Main.lean`) proves it for a generated `main` that calls the function on them and writes the result, as [the bare-metal design](native-bare-metal.md#the-program-level-theorem) describes.  `clight2_bigstep_asm_unique` of [the Rocq composition](../rocq/Clight2Asm.v) then derives, from CompCert's forward simulations and the determinacy of CompCert's Asm, that such a termination with a trace without inputs is the only behaviour of the machine code, a step that uses no determinism of the Lean copy.  A host that reads arguments at run time is a separate C file that no Lean proof covers, and for it the argument depends on `separate_transf_c_program_correct` and on the host's assumptions listed below.  The steps through CompCert are in Rocq, and section 6 gives the trust argument for combining the results of the two provers.

**When `translate_correct` concerns CompCert.**  The theorem concludes `eval_funcall` of the Lean copy for every `Archi`, `ExtSem`, global environment, and memory that meet its hypotheses.  Its conclusion is a CompCert `eval_funcall` under five conditions.  `A` and `X` are CompCert's values: the `Archi` instance of the target and the image of CompCert's `external_functions_sem`.  `E.ge` is the image of `Genv.globalenv` of the whole linked program that `ccomp` compiles, CompCert's built-in declarations included.  The memory is extensionally the image of CompCert's memory at the call.  Every identifier is positive, which the translator ensures by emitting none below 1.  The copy's rules correspond one to one to CompCert's, which the reviews and the differential tests support.  No proof covers this condition for the call of one function.  For the whole programs of [the table of instances of N](../clightn/README.md#the-programs) on AArch64, proofs through N carry the copy's program judgment to CompCert's in place of the condition, as [the trust argument](#trust-argument-and-validation) describes.  `bare_program` takes the step from such a call to a whole program through a generated `main`, and a host program in a separate C file has no such theorem.

**The translation without the alignment test.**  The option `alignedAccess` of `translate`, `false` by default, makes every `load64` and `store64` read or write the one word `lx_mem[t >> 3]` after the bound check, without the test `(t & 7) == 0` and the eight byte accesses that the test selects otherwise.  The word is the access of the Talos run only when the address is a multiple of 8, so the simulation needs that fact about the run.  `AlignedOne`, `AlignedExec`, and `AlignedRun` in [the aligned run definitions](../LeanExe/ProofKit/AlignedDefs.lean) state it for an instruction, a list of instructions, and a call, and take every intermediate state from Talos's own functions.  `InstrSimL` and `ProgSim` in [the control proofs](../LeanExe/Native/Proof/Control.lean) and `RunSimFun` in [the call proofs](../LeanExe/Native/Proof/Calls.lean) take the fact as a premise when the option holds, and `translate_correct` holds for `translate cap m al` at both values of `al`.  At `false` the premises are vacuous, so `Runs.native`, `NativeA`, and `ImplementsA.native` keep their statements for `translate cap m`.

`RunsA.native` and `ImplementsAligned.native` in [the aligned native step](../LeanExe/Native/Proof/AlignedNative.lean) take the fact from the verified compiler's `ImplementsAligned` in [the aligned statement](../LeanExe/Pipeline/ImplementsAligned.lean): `ImplementsA` from an input that meets `AlignedInput`, with every run of the entry making only aligned 64-bit accesses inside memory from some fuel on, and with an aligned final heap and a result whose blocks meet `AlignedOutput`.  They conclude `NativeAlignedA`, which is `NativeA` with the premise `AlignedInput` after `Separate` and, after a return, the conclusions `heap'.Aligned` and `AlignedOutput`, so that a host can meet `AlignedInput` again at its next call for an argument built from the result, from regions that the first call left unchanged, and from later allocations.  `ImplementsTablesAligned.native` in [the aligned wrappers](../Verified/AlignedNative.lean) gives `NativeTablesAlignedA` for a wrapper in the same way.  `NativeAlignedImpl h` and `NativeTablesAlignedImpl h` take the theorem `h` of `ImplementsA` or `ImplementsTables`, as `NativeImpl h` and `NativeTablesImpl h` do, and `ImplementsAligned.nativeImpl` and `ImplementsTablesAligned.nativeImpl` prove them from `h` and the aligned theorem at the same arguments.  `alloc_nativeA` and `release_nativeA` are `alloc_native` and `release_native` for the translation without the test, from an aligned heap and, for `release`, an aligned pointer, so that a host can allocate and release between calls.  A release keeps the heap aligned when the released block's capacity is a multiple of 8 (`Heap.Aligned.release`), as every block has that `alloc` returns from an aligned heap or that a result owns under `AlignedOutput`.  `native-verified build --aligned` compiles a module with the option only when its theorems cover that translation: the constant must be `p.module` of a program compiled with `verified_compile.alignedNative`, without byte literals, whose `p.translationAligned_eq` states the translation, and every exported function apart from the runtime's `alloc` and `release` needs a theorem `p.f.nativeAligned`.  Otherwise it names each missing theorem and exits with status 4.  `make native-aligned-verified` builds the registered modules with `tests/native/verified.sh --aligned`, which skips those that `native-verified` refuses, and runs the cases of the others, and `make native-aligned` tests the rejection with `tests/native/aligned.sh`.

The option stays off by default.  The compiler states `ImplementsAligned` for functions and entries and `ImplementsTablesAligned` for wrappers, and no aligned form for modules with literals, whose theorems are `ImplementsStatic`.  One translation covers a whole module, so the native build may use the option only for a module every one of whose `p.f.native` theorems has an aligned form, and a module with a theorem whose form has no aligned variant keeps the test in every function.  The corpus entries `sha256` and `crc` state theorems for wrappers.

## Trust argument and validation

These steps relate the Lean theorem to the binary:

1. The Lean copy of Clight must mean what CompCert's Clight means, which review and differential testing check, and which proofs through a reference semantics establish for the programs of the translator's forms, with their accesses to memory and their volatile inputs and outputs, given equations between the two provers' floating-point operations that the tests support.
2. The C text must parse to the program the proofs are about, which `clightgen` checks on every build.
3. CompCert must compile that program correctly, which CompCert's Rocq proof covers.

**Fidelity of the Lean copy.**  This step relates the results of the two provers, so it gets the most checks:

- **Side-by-side review.**  Every Lean definition cites its CompCert 3.18 file and name.  The project pins 3.18 and reviews the copy again before moving to a newer version.
- **Random programs.**  Generate C-subset programs from the Lean AST, biased toward edge values: shift amounts at 63 and 64, NaN payloads, ±0, subnormals, and conversion boundaries such as 2^64 and −1.  Run each with `ccomp -interp`, CompCert's reference interpreter for its own C semantics, and with `LClight.run`, then compare return values and final globals.  `-interp` runs the program before `SimplExpr` and `SimplLocals`, but CompCert proves both passes preserve behaviour.
- **The real corpus.**  Translate every module the `tests/verified` drivers build.  Run each one compiled by `ccomp`, under `ccomp -interp` and under `LClight.run`, and compare with the Wasmtime and native-Lean results.
- **Floats.**  Test binary32 unary operations exhaustively over all 2^32 inputs where the run time allows, and sample the rest.
- **Interpreter soundness.**  `LClight.run` is proved sound against the relation, so each test exercises the relation itself.

**Proof through the reference semantics N.**  [The reference semantics N](../clightn/README.md) states the meaning of the forms that the translator emits as relations over words, integers, floating-point numbers, and Clight's syntax, written once and rendered mechanically into Rocq and Lean, and `clightn/check.py` confirms from the elaborated terms that both renderings and all proofs establish what the specification states.  For each leaf form, Rocq proves from CompCert 3.18's `sem_binary_operation`, `sem_unary_operation`, `sem_cast`, `bool_val`, and `eval_expr`, and Lean from the copy's definitions at `Archi.aarch64`, that the definition gives exactly the result of N's leaf relation.  At an integer form the copy and CompCert therefore agree on AArch64 for every operand, where the tests sample operands.  A floating-point form gives its result through an operation of `Floats.v` in Rocq and of the copy's `Floats.lean` in Lean, and N's [floating-point equations](../clightn/README.md#the-floating-point-equations) assume that the two agree on every operand: the forms are proved, and the operations rest on the tests below.  N's relations of expressions, statements, calls, and programs run over temporaries, the scalar globals, and the bytes of the arrays `lx_mem` and `lx_pun`, and Rocq proves that each derivation of N's program judgment is a derivation of `Clight2.bigstep_program_terminates` (`nprog_sound`) and each derivation of N's judgment of a `main` that runs forever one of `loop_reacts` (`nreacts_sound`), while Lean proves that each execution of the copy of a program that `progOk` accepts is a derivation of N (`program_to_n` and `reacts_to_n`).  An access to an array is valid in N when its bytes lie within the array at the offset that CompCert's pointer arithmetic computes, and the Lean proof derives that bound from the access's permissions, since `init_mem` gives each array permissions within its bytes only and stores keep them.  The check plants errors of each kind in copies of the renderings and the proofs on every run and requires the comparison to report each of them.

| Group | Forms |
| --- | --- |
| Operators on `unsigned long` | `+`, `-`, `*`, `/`, `%`, `&`, `\|`, `^`, `<<`, `>>`, `==`, `!=`, `<`, `<=`, `>`, and `>=` |
| Operators on `long` | `<`, `<=`, and `>>` by an `unsigned long` amount |
| Operators on `unsigned int` | `+`, `-`, `&`, `<<`, `>>`, `==`, `!=`, `<`, `>`, and `>=` |
| Casts | `int` to and from `unsigned int`; `unsigned long` to and from `unsigned int` and `long`; `unsigned char` to `unsigned long` and `unsigned int`; `unsigned long` and `unsigned int` to `unsigned char`; `volatile unsigned char` and `volatile unsigned int` to `unsigned long`; `unsigned int` to `volatile unsigned int`; and the identity casts of assignments, arguments, and returns at `unsigned long`, `unsigned int`, `unsigned char`, and `int` |
| Conditions | An `int` or `unsigned int` value as the condition of `if` |
| Operators on `double` and on `float` | `+`, `-`, `*`, `/`, `==`, `!=`, `<`, `<=`, and `>=`, through the equations of the arithmetic and of the comparison of each width |
| Unary operators | `-` and `fabs` at `double` and `-` at `float`, through the equations of negation and absolute value |
| Casts of floating-point numbers | `unsigned long long` to and from `double` and `float`; `int` and `unsigned int` to `float`; `float` to `int`; `double` to and from `float`; and the identity casts at `double` and `float`, through the equations of the conversions |
| Expressions | Integer and floating-point constants at every type, temporaries, reads of `unsigned int`, `unsigned long long`, `double`, and `float` globals, and the leaf operators, unary operators, and casts over them |
| Memory | The word of an array of `unsigned long long` at an index, `*(x + i)`, as `wordAt` and the stores of `lx_init` form it; the byte at an index, `((unsigned char *) x)[i]`, as `byteAt` forms it; and the cell `*(ty *) x` of `lx_pun` at `unsigned long long`, `unsigned int`, `double`, and `float`; each read and written |
| Statements | `Sskip`, `Sset`, stores to the scalar globals and to the words, bytes, and cells of the arrays, `Ssequence`, `Sifthenelse`, `Sloop`, `Sbreak`, `Scontinue`, `Sreturn`, calls of the program's internal functions with and without a result, and the call of `__builtin_fsqrt`, through the equation of the square root |
| Volatile accesses | The store to `lx_out`, the loads of `unsigned char` from `lx_in` and of `unsigned int` from `lx_reg` at an index, and the store of `unsigned int` to `lx_reg` at an index, each with its event |
| Programs | Distinct identifiers, the initialization data of the translator's variables, a `main` of type `int (void)` that terminates or that runs a loop forever through an invariant, as `LoopReacts` states, and the reads of a trace |

For the whole programs in [the table of instances](../clightn/README.md#the-programs), compiled for AArch64, the chain is carried by proof except for the check between the provers, the floating-point equations, and the Rocq premises on `clightgen`'s exporter: bare-metal programs that terminate, the Euler solver among them, a program with input, and programs whose `main` runs forever, the energy controller's gateway among them.  Lean proves N's judgment of the definitions that `clightgen` prints from each program's theorem in the copy, with the kernel checking that the printed definitions are the translation's whole program renamed, and the generic theorems of `LeanExe/Native/ClightN/Instance.lean` make each instance's proof a few lines.  A bare-metal program's judgment holds with the trace of its output bytes and the result 0, or, when its entry may abort, either so or with no event and the code of `unreachable`.  The judgment of the program with input holds for every sequence of the values that its volatile loads read, with a trace whose loads read them in order, and that of a program whose `main` runs forever holds for every such sequence with windows whose loads read those values in order.  Rocq proves through the theorems of `clightn/rocq/NInst.v` that these judgments give the Asm programs' behaviors: through `nprog_sound`, the Rocq counterpart `export_terminates` of the step from the printed program to the program inside `clightgen`, and `clight2_bigstep_to_asm` a termination; through `clight2_bigstep_asm_reads_ptr64` the terminations of the program with input, with no other behavior; and through `nreacts_sound`, `export_reacts`, and `clight2_loop_to_asm_ptr64` the reaction with the infinite trace of the windows for every sequence, with every behavior bisimilar to one of these.  The statements leave out what N has no definition of: the output of the program with input, the SHA-256 digest of its message, and the stored bytes, states, and requests of a `main` that runs forever.  The definitions of the recursion's program include two functions on `double`, which its `main` does not call.  `progOk` checks the functions that `main` reaches, and N's call rule runs only those, so the judgment describes the program with all of its definitions.

The floating-point operations of the copy and of CompCert rest on N's equations and the tests above, which compare the two on random programs with NaN payloads and edge values, and the rest of the copy remains under review and those tests for the programs that `progOk` rejects.  The theorems of the other native programs conclude executions of the copy, which `program_to_n` and `reacts_to_n` carry to N only when `progOk` accepts the program.  The statements of N describe AArch64, where a cast between two `long` types passes a pointer unchanged: the Rocq proofs fail against the ARMv7-M tree, and the x86-64 path has no CompCert tree with built proofs.  The check trusts integer arithmetic and order in both provers, the identification of words by their values, the twin files' choice of the definitions under test, the floating-point equations, the readers, and the symbol table, as [the trusted base](trusted-base.md#c-c-files-and-native-executables) lists.

**The per-build front-end check.**  `clightgen`, built with `./configure -clightgen` from the same 3.18 tree as `ccomp`, runs the same parser and elaborator, then `SimplExpr` and `SimplLocals`.  It prints the resulting Clight as Rocq terms, with float constants as bit patterns.  A small parser reads that output into the Lean AST, and the build compares it with the program of `p.translation` up to a renaming of call temporaries.  Any difference fails the build.  What remains trusted is that `ccomp` and `clightgen` from one tree run the same front end on the same text, and the `clightgen` README calls the tool experimental.

`clightgen`'s exporter changes some statements as it prints them: it prints `Ssequence Sskip s` and `Ssequence s Sskip` as `s`, and two forms of loop as `Swhile` (`export/ExportClight.ml`, lines 104 to 115).  The program that the check reads is therefore `exportProgram` of the program inside `clightgen`.  `bigstep_program_terminates_export` (`LeanExe/Native/Proof/Export.lean`) proves the step: a run of the printed program is a run of the program inside `clightgen`, with the same trace and result.

**CompCert's side.**  The Rocq theorems used are `transf_c_program_correct`, or `separate_transf_c_program_correct` when the host is a separate C file, together with `bigstep_semantics_sound` for semantics2.  The `SimplExpr` and `SimplLocals` proofs are part of the compiler theorem.  CompCert's own unverified parts are its parser and elaborator (covered by the `clightgen` check), its assembler and linker (AbsInt sells a validator for these), and the OCaml extraction of CompCert itself, which every CompCert user shares.

**Assumptions about the host and environment.**  The generated header states these:

- The host is compiled with `ccomp`.  It calls `lx_init()` once, places arguments in `lx_mem` through the exported `alloc` so that they meet the `Represent` premises, and reads results through the same representation.
- The host reads `lx_status` after each call, and treats a nonzero value as a trap of that call.
- The stack does not overflow, which CompCert's theorem assumes.  The 1,000-call depth guard bounds the number of frames, so the thread's stack must hold the deepest stack use under `ccomp`.
- `LX_CAP` pages fit in memory and in the toolchain's addressing limits, which [the risks](#risks-open-decisions-and-effort) describe.

**Still trusted at the end:** the components of the next section.

## Trusted base of the native path

[The trusted-base document](trusted-base.md#c-c-files-and-native-executables) includes this table together with the components of the other artifacts and the source of each item.  `p.f.native` is a Lean theorem about the Clight program `p.translation`.  A machine-code function computes `f` only if every component below does what the table says, and none of them is proved in Lean.  The table lists each component, what it must do, and how the project checks it.  The printer and the written file appear in it although they are not trusted, because the per-build comparison is what removes them.

| Component | What is trusted | How it is checked |
| --- | --- | --- |
| Lean | Kernel, with `propext`, `Classical.choice`, and `Quot.sound`; toolchain pinned in `lean-toolchain` | `#print axioms` of the native theorems; no `sorry`, `native_decide`, or `bv_decide` |
| Lean copy of Clight | `LeanExe/Native/Clight/` means what CompCert 3.18's Clight means for the programs the translator produces: `Clight.v`, `ClightBigstep.v`, `Cop.v`, `Memory.v`, `Values.v`, `Floats.v`, and the parts of `Globalenvs.v` and `Events.v` that they use, with the pointer width and the NaN choices of `Archi` left as parameters | For the leaf forms on AArch64, the statements of [N](../clightn/README.md) proved in Rocq and in Lean and compared by `clightn/check.py`, the floating-point operations through N's equations; for programs that `progOk` accepts, such as the programs of [the table of instances](../clightn/README.md#the-programs), the energy controller's gateway and the Euler solver among them, Lean's proof that the copy's executions are N's and Rocq's proof that N's are CompCert's.  Otherwise side-by-side review against the cited definitions; the differential test `tests/native/clight.sh` against `ccomp -interp` on 921 programs, under `Archi.x86_64`, `Archi.aarch64`, and `Archi.arm`, each against a CompCert tree configured for that target; and the corpus run natively |
| CompCert's proof | Theorems `bigstep_semantics_sound` (`ClightBigstep.v`), which derives a behaviour of Clight's small-step semantics from a terminating big-step execution, and `transf_c_program_correct`, or `separate_transf_c_program_correct` when the host is a separate file (both in `Compiler.v`), which transfer the behaviour to assembly; `SimplExpr` and `SimplLocals` are part of the compiler theorem.  These depend on Coq's kernel; on the axioms of CompCert's `lib/Axioms.v`, functional extensionality and proof irrelevance, and the classical logic that `Behaviors.v` imports; and on its hypotheses about the target: the `Archi.v` parameters, which the Lean copy's `Archi` instances copy, the assembly semantics, and the semantics of the run-time helper functions | CompCert's development, checked by Coq when it is built from the release archive whose SHA-256 and SHA-512 [`LeanExe/Native/NOTICE`](../LeanExe/Native/NOTICE) records |
| CompCert's unverified parts | Parser and elaborator that convert the C text to CompCert C; extraction of the compiler to OCaml; expansion of pseudo-instructions; printer of assembly; and assembler and linker it calls.  The AArch64 `ccomp` is built from a 3.18 tree whose `aarch64/Asmexpand.ml` differs from the release in the expansion of `Pallocframe`, the function prologue: when the part of the frame above the back link exceeds 512 bytes, the first stack adjustment is that part rounded up to a multiple of 16, and the store of X15 and X30 takes the difference as its offset.  The release subtracts the part unrounded, so SP is misaligned by 8 at the store when the outgoing arguments fill an odd number of 8-byte slots, and Linux raises SIGBUS, since it checks SP alignment at EL0.  CompCert's Asm semantics does not model SP alignment, and `Asmexpand.ml` is outside its proofs.  The translation is compiled with `-fno-common`, which makes the printer emit `lx_mem` and `lx_pun`, globals without initializers, as `.bss` definitions rather than `.comm` symbols, and makes the AArch64 and x86-64 back ends address them directly rather than through the global offset table.  The option changes no Clight program, and the compiler's proof holds for either addressing | The `clightgen` comparison below checks the front end.  The native corpus checks the changed prologue, which the released compiler emits with a misaligned SP for the conjunction module's message functions.  The rest is shared by every CompCert user |
| Printer | `LeanExe/Native/Print.lean` and `CText.lean` write C text whose parse is `p.translation` | Not trusted: `native-verified build` has `clightgen` read the text back, and `ClightCheck.lean` compares the result with the translation before `ccomp` runs |
| Written file | C file that `ccomp` compiles is the file whose parse matched the translation | Not trusted: `native-verified build` compiles the very file that `clightgen` read, after the comparison passes, so the comparison covers the write |
| `clightgen` as a check | `ccomp` and `clightgen`, built from one 3.18 tree, run the same front end on the same text, through `SimplExpr` and `SimplLocals`; `ClightCheck.lean` reads `clightgen`'s Coq file correctly and compares it with the translation, renaming only call temporaries | `clightgen` is CompCert's own code; the reader and the comparison are unverified Lean code, and a file they cannot read fails the check |
| Host calling code | `hosts/native-host.c`, the calling code that `native-verified` writes for each module, and the host programs of `tests/native/run.sh` call `lx_init` once, place the arguments so that they meet the premises of `p.f.native` (`StoreRel`, `Represent`, `ArgsTyped`), and, under the translation without the alignment test, so that they meet `AlignedInput` as well, since a host that violates it reads or writes a wrong word without a trap, read `lx_status` after each call, and read the results through the same representation | Unverified C; the corpus and end-to-end runs compare every result with Wasmtime and with Talos.  An application's own host has the same obligations |
| Run-time library | CompCert's `libcompcert.a`, hand-written assembly that implements the helper functions whose semantics CompCert assumes.  On x86-64 the translations of the corpus call `__compcert_i64_utod`, `__compcert_i64_utof`, and `__compcert_i64_dtou` for conversions between unsigned 64-bit integers and floats.  The translated code calls no other library function; `alloc` and `release` are functions of the module, so their translations are proved | The conversions are exercised at their boundaries by `fops`, `f32ops`, and the corpus |
| Call depth and the stack | CompCert's theorem assumes that the stack does not overflow.  A function that takes the call depth traps at `unreachable` when the depth reaches `depthLimit`, 1,000, so a call nests at most 1,000 frames of the module's functions, and the thread's stack must hold the deepest of them as `ccomp` lays them out | M2's test of the recursive GCD called it at depths 997 to 1,000 and checked the trap; the stack that 1,000 frames need is not measured |
| Toolchain and platform | `ccomp` and `clightgen` 3.18, with the change to `Asmexpand.ml` that the row on CompCert's unverified parts states, built with Coq 8.18.0, OCaml 4.14.1, and Menhir 20231231 from Ubuntu's packages, configured for `aarch64-linux` and for `x86_64-linux`; the GNU assembler and linker of the target, the cross toolchain `gcc-x86-64-linux-gnu` 13.3.0 for x86-64; glibc and its start-up code; the operating system; and the CPU.  The x86-64 tests run under `qemu-x86_64`, which only the tests need | Shared by every program that the toolchain builds |

## Benchmark method

`uv run tests/native/bench.py` times native code from `ccomp` and WebAssembly under Wasmtime, in pairs on one pinned core of an idle machine, and reports the median and interquartile range of the time per call.  The placement of the code adds an error that these statistics do not show.  CompCert aligns an AArch64 function to 4 bytes by default, so the offsets of a function's loops depend on the size of every function before it in the object, and a change of a few instructions anywhere earlier moves them.  On AArch64, moving the code of `sort` by 4 to 60 bytes changes its cycles per call between about 66 M and 99 M with the alignment test, more than most changes under study.

A comparison of two builds therefore averages over placements or fixes placement by an option.  Averaging links each build's object after a padding object of K bytes, for K = 4, 8, ..., 60, which moves the program's code by K bytes, takes the unpadded program as K = 0, and compares the means over the sixteen binaries.  Fixing compiles both builds with `-falign-functions 64`, which starts every function at a multiple of 64 bytes and removes the variation across the sweep, although the placement it fixes is one of those the sweep covers and can be a slow one.  The option acts in the assembly printer (`backend/PrintAsm.ml`), which the trusted base already contains, and it changes no Clight or Asm program.  CompCert 3.18's `-falign-branch-targets` and `-falign-cond-branches` act only in its PowerPC printer and change nothing on AArch64.  `bench.py --placements` averages in this way, runs each of the sixteen binaries `BENCH_ROUNDS` times, 2 by default, and reports the mean, the fastest placement, and the slowest placement together with the median of the pairs, and the script has no option that fixes placement.

## Milestones and exit criteria

M0 and M1 can run in parallel.  From M2 on, each milestone adds instruction forms to the translator and its proof, and ends with native code whose theorem `verified_compile` generates and the kernel checks.

| Milestone | Work | Exit criterion |
| --- | --- | --- |
| M0 · Subset check and corpus | Decidable `InSubset`, emitted as `p.inSubset` | every `tests/verified` module passes |
| M1 · Lean copy of Clight | Semantics, evaluator, soundness, random tests | no mismatch with `ccomp -interp` |
| M2 · Integer core, end to end (needs M0, M1) | Locals, globals, control flow with `brk`, calls, traps, printer, `clightgen` check | GCD runs natively, with its theorem and a matching `clightgen` AST |
| M3 · Memory and runtime | `load64`, `store64`, `memory.size` and `grow`, `lx_init`, the `alloc` and `release` runtime | array, list, hashing and sorting examples native with theorems |
| M4 · Generated theorems | `verified_compile` emits `p.f.native` for every function; host compiled with `ccomp` | integer cases of the `tests/verified` corpus pass natively |
| M5 · binary64 | Arithmetic with NaN canonicalization, comparisons, conversions, `sqrt`, `trunc_sat` | Euler solvers native with theorems |
| M6 · binary32 | `nearest` by integer code, `sqrt` through binary64, `trunc_sat`, conversions; `f64PromoteF32` and `f32DemoteF64` stay outside the subset, with the subset check's warning, since no corpus module uses them and Talos computes them with Lean's native floats | binary32 GPT-2 native with theorems |
| M7 · Hardening | Benchmarks against Wasmtime, optional alignment proof, the per-build comparison in the native build, every check in CI | release with its trusted base written down |

M2 has the most design risk, because it proves the `brk` control-flow encoding, and nothing after it changes that encoding.  M5 and M6 have the most schedule risk, because of the float lemmas.

## Risks, open decisions, and effort

The largest risk is a difference between the Lean copy and CompCert's Clight in some case the translator reaches.  The `brk` encoding of M2 and the binary32 lemmas of M6 are proved.  The cost of the emitted checks is the subject of M7's benchmark against Wasmtime.

| Risk | Effect | Mitigation |
| --- | --- | --- |
| Lean copy differs from CompCert in a reachable case | Theorem is about a different program | Keep the subset small; cite every definition; run differential tests; review again on each CompCert upgrade |
| `clightgen` and `ccomp` front ends differ | Per-build check proves nothing | Build both from one 3.18 tree.  `native-verified build` compares `clightgen`'s Clight for the C file with the translation and then has `ccomp` compile the same file.  No check compares the Clight of `ccomp` itself: `ccomp -dclight` prints Clight between `SimplExpr` and `SimplLocals`, and `clightgen -dclight` prints it after `SimplLocals`, so the two dumps differ in every function's locals |
| `lx_mem` exceeds the static-array limit | Large demos cannot be built | CompCert's x86-64 code addresses globals through 32-bit PC-relative offsets, and a static array past 2 GiB risks relocation overflow, so `LX_CAP` should stay below about 32,767 pages unless tests show more works; beyond that, switch to an allocated region zeroed on growth, which adds `malloc` to the Lean copy |
| Emitted checks cost too much time | Native code is slower than expected | Measure against Wasmtime from M2; later prove 8-byte alignment to drop the byte-wise path, and canonicalize NaN only where bits become observable |
| Stack use under `ccomp` is unknown | 1,000-call guard may not fit the default stack | Measure the deepest frame chain and set the thread stack size from it |
| CompCert licensing | Commercial use needs a license | Free for research; buy an AbsInt license before commercial use |

**Open decisions:**

- A region allocated at run time, for a module that needs more pages than a static `lx_mem` holds.
- Whether to prove 8-byte alignment of every address in the verified compiler's invariants, which removes the byte-wise path.

**Effort**, in lines of Lean:

| Component | Estimate |
| --- | --- |
| Subset check | 300–600 |
| Lean copy of the Clight subset and its evaluator | 2,500–4,000 |
| Translator and printer | 1,500–2,500 |
| Proof layers 1–3 | 7,000–12,000 |
| Float lemmas | 1,000–3,000 |
| Initialization, composition and `verified_compile` changes | 1,000–2,000 |
| **Total** | **about 13,000–24,000** |

Tooling outside Lean is additional: the `clightgen` reader, the test harness, and CI.  For calibration, the verified compiler has about 43,000 lines, and the translator is a third to a half of that.  These figures are estimates.

## Sources

- jsmorph/leanexe: `Verified/Compile.lean`, `Verified/README.md`, `LeanExe/Pipeline/Implements.lean`, `LeanExe/Pipeline/Aborts.lean`, `LeanExe/Runtime/Defs.lean`
- jsmorph/talos at `87e3aa5`: `interpreter/Interpreter/Wasm/Semantics.lean`, `Syntax.lean`, `Locals.lean`, `Continuation.lean`
- AbsInt/CompCert 3.18: `cfrontend/Clight.v`, `cfrontend/ClightBigstep.v`, `common/Memdata.v`, `common/Memory.v`, `common/Builtins0.v`, `x86_64/Archi.v`, `aarch64/Archi.v`, `arm/Archi.v`, `driver/Compiler.v`, `driver/Driver.ml`, `export/README.md` (`clightgen`)
