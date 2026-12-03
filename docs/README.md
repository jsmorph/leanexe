# Documentation

These documents describe leanexe's design, its verified compiler and back ends, and what each artifact's theorem trusts.  [The repository's README](../README.md) gives the overview, and [the algorithm index](../index.md) lists the library's functions with their forms and theorems.

## Design

| Document | Content |
|---|---|
| [Design](design.md) | The package's layout (`Verified`, `LeanExe`, `Library`, `Demos`, `Examples`), the components, what is proved and what is tested, the design decisions, floating point, GPU kernels, the scope of the theorems, open work, and the commands |
| [Trusted base](trusted-base.md) | For each kind of artifact (WebAssembly modules, emitted files, WASI modules, C, bare-metal images, AArch64 Images and Linux executables, Cortex-M7 images, WGSL and PTX kernels), what its theorem depends on without proof, how each item is checked, and where it is stated |

## Compiler

| Document | Content |
|---|---|
| [Verified Compiler Manual](verified-manual.md) | The compiler's one theorem for every program, the `implements` and `trapFree` theorems, the pure dialect, `verified_compile` and its generated theorems, allocation and depth bounds, the Wasmtime and WebGPU hosts, testing, examples, and builds |
| [Verified WASI Manual](wasi.md) | `verified_compile_wasi`: Lean actions compiled to WebAssembly modules that import WASI Preview 1, with proofs that relate the exports' runs to the actions and their ordered I/O effects |
| [Verified compiler: WASI Preview 1 design](verified-wasi-design.md) | The design behind the WASI manual: the pinned WASI specification, the Lean API, packed memory and the ABI, the observable semantics and host assumptions, and the module construction and its proofs |
| [Foreign imports in the verified compiler](foreign-imports.md) | Calls from a WASI program to C functions as flat calls through a generated bridge, with contracts that the compiler's theorems take as premises, the ABI, the native executable, the trust base, and the example that calls `toupper`, `strnlen`, and `memset` |

## Native and bare-metal code

| Document | Content |
|---|---|
| [LeanExe Wasm-to-C translator: design and plan](native-translator.md) | The translation of a verified module to a subset of CompCert's C, with a proof that the C program computes what the module computes, so that CompCert compiles it to x86-64 or AArch64 |
| [LeanExe native code on bare metal: design and plan](native-bare-metal.md) | The translated C program run without an operating system: a startup routine, a generated `main`, outputs through the UART, and the program-level theorem |
| [The AArch64 bare-metal path](a64-bare-metal.md) | Lean functions compiled to AArch64 machine code that runs on QEMU's `virt` machine under emulation and KVM, with theorems from the boot machine's model to the bytes written to the UART, and the Linux target |
| [The Cortex-M7 back end](m7-bare-metal.md) | Step functions compiled to Thumb-2 for the STM32F767ZI on a NUCLEO-F767ZI board, with no C compiler, assembler, or linker, and theorems from reset through the reactive loop |

## Figures

| File | Content |
|---|---|
| [Toolchain summary](toolchain-summary.png) ([source](toolchain-summary.mmd)) | The source dialect, the two compile commands, the back ends with their theorems, and the platforms; the repository's README shows it at the top |
| [Toolchain](toolchain.png) ([source](toolchain.mmd)) | The same toolchain in detail, with the dialect's types and constructs; the README's section "Overview" shows it |
