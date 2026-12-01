# The RV32IM back end

The RV32IM back end will compile a step function, the Lean function of a program with requests, to machine code for a 32-bit RISC-V core with the base integer instructions and the M extension, aimed at the ESP32-C3 microcontroller, as [the Cortex-M7 back end](m7-bare-metal.md) does for the STM32F767ZI.  This document covers its first part: a Lean model of the RV32IM instructions that an integer back end needs, an encoder and decoder with the theorem `decode_encode`, a comparison of the encoder with the GNU assembler, Isla's traces of each form in the RISC-V Sail model, against which Lean proofs are to check the model, and co-simulation of the model against QEMU.  The Lean proofs against the traces, the code generator, the simulation theorem, and the board's boot, devices, and image format are not yet written.

| Link | What it states | Established by | Status |
|---|---|---|---|
| Encoding | The model's decoder reads every encoded instruction back as itself | `decode_encode`, and a comparison with the GNU assembler | Proved, and tested |
| Model to specification | Each form's decode and execution in the model agree with the RISC-V Sail model for every value of its fields and registers | Lean proofs against Isla's traces of `sail-riscv` | Traces written; theorems not yet written |
| Model to processor | QEMU executes each form as the model does | Co-simulation on QEMU's `virt` machine | Tested |

## The machine model

`LeanExe/RV32/Machine.lean` models 34 forms of RV32IM, executed in sequence by one hart, after the RISC-V unprivileged specification, The RISC-V Instruction Set Manual, Volume I, version 20260120.  Its state holds x1 to x31, the program counter, memory as a map from 32-bit addresses to bytes, the list of device accesses, and the number of device reads so far, as the Cortex-M7 model's does.  A step fetches the word at the program counter from a fixed map of code words, decodes it, and executes it, and it stops the model when the fetch, the decoding, or the execution fails.  `step` takes the sequence `σ : Nat → UInt32` of the values that device reads return, so the run from a state is a function of `σ`.  The model has no CSRs, privilege modes, interrupts, or exceptions, and the decoder accepts no compressed (C extension) encoding: every form is 32 bits wide.

| Group | Forms | Uses |
|---|---|---|
| Register arithmetic and logic | `ADD`, `SUB`, `AND`, `OR`, `XOR`, `SLL`, `SRL`, `SRA`, `SLT`, and `SLTU` | words, comparisons, and shifts |
| Immediate arithmetic and logic | `ADDI`, `ANDI`, `ORI`, `XORI`, `SLTI`, `SLTIU`, `SLLI`, `SRLI`, `SRAI`, and `LUI` | constants, addresses, and shifts |
| Multiply and divide | `MUL`, `MULHU`, `DIVU`, and `REMU` | products and quotients of words |
| Memory | `LW` and `SW` at a register plus a 12-bit offset | slots, device accesses, and the return address |
| Control | `BEQ`, `BNE`, `BLT`, `BGE`, `BLTU`, `BGEU`, `JAL`, and `JALR` | constructs, calls, and returns |

The forms are those of the task's list: the register forms of the base set and their immediate forms where RV32I has them, `LUI`, the word load and store, the six conditional branches, `JAL`, `JALR`, and four forms of the M extension.  RV32I has no immediate form of `SUB`, and `SLLI`, `SRLI`, and `SRAI` are the immediate forms of the three shifts.  No form was added beyond the list.

A register field of type `Fin 8` names x0 to x7: x0, the zero register, x1 and x2, which the calling convention uses as the return address and the stack pointer, and x3 to x7.  The restriction keeps Isla's traces small, as the Cortex-M7 model's restriction to r0 to r7 does, and [the Isla check](#the-isla-check) gives the measurements.  x0 reads as 0, and a write to it has no effect.  Where an encoding splits an immediate, the constructor carries the parts, such as `b12`, `imm6`, `imm4`, and `b11` of the branches and `b20`, `imm10`, `b11`, and `imm8` of `JAL`, and `exec` joins them.

The semantics follows the specification's RV32I chapter and its M chapter.  A shift by a register shifts by the low 5 bits of the register, and a shift by an immediate by its 5-bit field.  `SLT`, `SLTI`, `BLT`, and `BGE` compare two's complement numbers, and `SLTIU` compares the register with the sign-extended immediate as unsigned numbers.  `MUL` gives the low word of the product and `MULHU` the high word of the unsigned product.  `DIVU` by 0 gives 2^32 − 1 and `REMU` by 0 gives the dividend, with no trap, as the M chapter's section on division operations specifies.  A conditional branch adds an offset of −4096 to 4094 to its own address, the specification's ±4 KiB, and `JAL` one of −2^20 to 2^20 − 2, its ±1 MiB.  `JAL` and `JALR` write the address of the next instruction to rd, and `JALR` reads rs1 before it writes rd and clears bit 0 of its target.  These are the facts that a code generator will depend on.

A word load or store needs an address that is a multiple of 4.  A platform names the bytes of Normal memory and the addresses of device words: at a device address a load appends `read a (σ k)` to the trace, where `k` counts the reads so far, and a store appends `write a v`, and in Normal memory a load or store reads or writes four bytes, the lowest first.  Every other access stops the model, among them a misaligned access, whose behavior the specification leaves to the execution environment: it may complete, trap as address-misaligned, or trap as an access fault.  A taken branch, `JAL`, or `JALR` whose target is not a multiple of 4 also stops the model.  Without the C extension the specification raises an instruction-address-misaligned exception on the jump, and with it the hart continues at the target, so the result depends on the hart.

Wherever the specification permits several behaviors, or the result depends on state that the model does not track, the model stops, as [the Cortex-M7 model](m7-bare-metal.md#the-machine-model) and [the AArch64 model](a64-bare-metal.md#the-machine-model) do.  A theorem about a run that never stops excludes every such state, so the processor's behavior in those states has no bearing on the theorem, and tests of the model need to cover only the states in which it runs.  The model fetches from a fixed map of code words that a later theorem will derive from the image, so a store never changes what the model fetches.

## Encoding

The code is a list of words, each stored with its low byte first.  `encodeNat` gives each form's word as its fixed bits plus its fields at their positions, from the specification's instruction listings, and `decode` reads the fields of every form from a word and returns the candidate whose encoding equals the word.  The decoder therefore accepts exactly the words that the encoder writes: a compressed encoding, a register above x7, and every instruction outside the 34 forms decode to nothing.  The decoder belongs to the model, since it gives the words their meaning in the theorems.

```lean
theorem decode_encode (i : Instr) : decode (encode i) = some i
```

`decode_encode` states that the decoder reads every encoded instruction back as itself, for every form and every value of its fields.  `decode_sound` states that a decoded instruction's encoding is the word that the decoder read, and `encodeNat_injective` that no two instructions share an encoding.  The proofs split on the forms and decide every field with `omega`, and `LeanExe/RV32/Encode.lean` elaborates in 51 seconds.  `make rv32-encode` compares the encoder with the GNU assembler: 560 samples of the 34 forms, with every register field at x0 and at x7 and two mixtures, each 12-bit immediate at −2048, −1, 0, 1, 2047, and two values between, the shift amounts 0, 1, and 31, five values of `LUI`, and the branch offsets at −4096 and 4094 and the `JAL` offsets at −2^20 and 2^20 − 2, assemble with `riscv64-unknown-elf-as -march=rv32im` of GNU binutils 2.44 to the encoder's words, and the decoder reads each sample back from the assembler's words.  With one bit of the assembled bytes changed, the comparison reports that sample.

## Validating the model against the processor

### The Isla check

The check will compare each form of the model with Isla's trace of the form in the RISC-V Sail model, `sail-riscv`, as [the Cortex-M7 check](m7-bare-metal.md#the-isla-check) does with Arm's A-profile model, and its traces and their tools exist; the Lean theorems do not yet.  `tests/isla/rv32-traces.sh` writes the trace of each form to `tests/isla/rv32` from the IR that Isla's Sail plugin, `isla-sail` of Isla e9b5d945, builds with Sail 0.20.3 from `sail-riscv` bf5e69dd.  The current `sail-riscv`, which reads memory through version 2 of Sail's concurrency interface since 4f8ce828, yields an IR on which Isla stops at every load with a type error, since the IR assigns a 64-bit integer to a 128-bit integer field without a conversion, and bf5e69dd is the revision before that change.  `tests/isla/sail-riscv-rv32.diff` adds the harness `isla_footprint_rv32`, which sets `nextPC` to `PC + 4`, decodes and executes one 32-bit opcode, writes `nextPC` to `PC` when the execution retires, and fails an assertion otherwise, so a committed trace holds no path on which the instruction traps.  `sail-riscv`'s own Isla entry points discard the result of the execution and write neither `nextPC` nor `PC`.

`tests/isla/rv32-config.diff` makes the build's configuration from the RV32 configuration that `sail-riscv`'s CMake build generates: an RV32IMC hart in Machine mode, with the extensions M, Zca, Zicsr, and Zifencei and no other, no Supervisor or User mode, no PMP entry, and the generated memory regions.  `sail_riscv_sim --validate-config` of the same revision accepts it.  Under the generated configuration, which enables some 90 extensions, the hints that share the encodings of the model's forms with rd = x0, such as Zicbop's prefetches, which are `ORI` with rd = x0, add paths that an RV32IMC hart lacks, and the trace of `ORI` did not finish in 220 seconds and 5.5 GB.  The traces run in Machine mode with `misa` at its reset value `0x40001104`, and a register field ranges over x0 to x7.  `-L rX` replaces the Sail model's read of a register, a match on its number, by Isla's linearized version, which reads x1 to x31 and selects with an `ite` chain, and `--test-linearize` makes Isla prove the rewrite equal to the original before each trace.  The loads and stores take a reset constraint that keeps the address word-aligned and in the configuration's RAM, from `0x80000000`, or in its MMIO region from `0x10000000` to `0x11ffffff`.

| Traces | Size | Forks |
|---|---|---|
| 36, one for each form and two for each memory form, in 144 seconds | 86 KB (`LUI`) to 524 KB (`SLT`), 11 MB in all | 6 to 111 `cases` nodes a trace |

The traces are an order of magnitude larger than the Cortex-M7's, which take 1.6 MB for 41 forms.  Each linearized read of a register adds 31 reads, 32 comparisons, and a chain of 32 conditions, and the decoder forks on the hint encodings that share a form's bits before the reads, so each read appears in up to seven copies of a trace.  The write of rd forks on its number, eight ways.  An elaboration of the walk of `ADD`'s trace through every path, without the comparison of the outcomes with `exec`, took 500 seconds and 4.3 GB with the Cortex-M7 check's method, and that of `LUI`, 86 KB, took 121 seconds.  The trace of a load or store also reads the register `pma_regions`, a list of structures, which the trace reader of `LeanExe/A64/Isla/Trace.lean` does not read.

### Co-simulation

`tests/baremetal/rv32-cosim.sh SEED PER_FORM` runs the model against QEMU's `virt` machine for 32-bit RISC-V, `qemu-system-riscv32` 10.0.13, from its reset in Machine mode with `-bios none`.  Lean writes an assembly harness of `PER_FORM` cases of each form from SplitMix64, without startup code: a case sets x1 to x7 to boundary values or random words and a window of 64 bytes to random bytes, and it runs one instruction with random fields.  A load or store gets a base register other than x0 whose value puts its word-aligned access inside the window, an R-type form or a branch the second source's value equal to the first's one time in four, a branch or `JAL` a target among the 16 words on each side of the instruction, and `JALR` a base register whose value plus the immediate is such a word, with bit 0 set at random.  Each of the 32 words around the instruction holds `JAL x30` to the case's landing code, which saves x1 to x7, x30, and the window, so a case observes the program counter after a branch as well as after any other instruction.  The harness keeps its own state in x25 to x31, which no form names, and after the cases it prints each case's state before and after its instruction on the NS16550A UART and ends QEMU through the SiFive test device.

The checker runs `exec` from each printed state, with the instruction's address as the program counter and the window as the only Normal memory, and compares x1 to x7, the program counter, and the window with QEMU's.  The seeded cases are followed by 68 fixed cases of the values that the specification singles out: `DIVU` and `REMU` by 0, shifts by a register of 31, 32, and `0xFFFFFFFF`, shifts by the immediates 0 and 31, each I-type form with the immediates −2048, −1, and 2047, `LUI` of `0xFFFFF`, x0 as destination and as source, each branch taken and not taken to the farthest pads in both directions, and `JAL` and `JALR` with x0 as destination and `JALR` with rd equal to rs1.  The check fails on a line that differs, on a line that cannot be read, and on an output with fewer lines than the harness has cases.

| Run | Cases | Result |
|---|---|---|
| Seed 1, 5 cases of each of the 34 forms and the 68 fixed cases | 238 | All agree |
| Seed 20261201, 1,000 cases of each form and the 68 fixed cases | 34,068 | All agree, in 60 seconds |

The runs test QEMU's emulation of RV32IM, not a processor, and only in the states in which the model runs, with branches within 16 words.  Longer branches rest on `decode_encode`, the GNU assembler's encodings, and the Isla check.

## Running the tests

| Command | What it checks | Needs |
|---|---|---|
| `make rv32-encode` | The encoder's words and the decoder against the GNU assembler on 560 samples | `riscv64-unknown-elf-as`, `riscv64-unknown-elf-objcopy`, and `riscv64-unknown-elf-readelf` |
| `make rv32-cosim SEED=S PER_FORM=N` | The model against QEMU's `virt` machine on every form | `riscv64-unknown-elf-as`, `riscv64-unknown-elf-ld`, and `qemu-system-riscv32` |
| `tests/isla/rv32-traces.sh` | Writes the traces of `tests/isla/rv32` | The patched Isla, the IR `~/isla-probe/ir/rv32imc.ir` that the script's header describes, Z3, and `uv` |

## References

- [The RISC-V Instruction Set Manual, Volume I: Unprivileged Architecture, version 20260120](https://docs.riscv.org/reference/isa/v20260120/unpriv/colophon.html)
- [The RV32I chapter of version 20260120](https://docs.riscv.org/reference/isa/v20260120/unpriv/rv32.html)
- [The M chapter of version 20260120](https://docs.riscv.org/reference/isa/v20260120/unpriv/m-st-ext.html)
- [The RISC-V Sail model, `sail-riscv`](https://github.com/riscv/sail-riscv)
- [Isla](https://github.com/rems-project/isla)
- [QEMU, the RISC-V `virt` board](https://www.qemu.org/docs/master/system/riscv/virt.html)
- [GNU assembler, RISC-V dependent features](https://sourceware.org/binutils/docs/as/RISC_002dV_002dDependent.html)
