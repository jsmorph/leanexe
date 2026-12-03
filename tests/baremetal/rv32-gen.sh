#!/usr/bin/env bash
# The test of the RV32IM generator's code for the operand forms and of udivmod64
# (tests/TestSupport/RV32/GenCheck.lean) on QEMU's virt machine and in the model.  rv32-gen gen
# writes the harness of the forms' cases from the seed SEED, with N drawn pairs for each binary
# form, in assembly with no startup code.  The GNU assembler and linker place the harness at
# 0x80000000, where QEMU's reset code jumps with -bios none, the generated pieces at 0x80800000,
# and the area at 0x80900000, and the program must end with status 0 through the SiFive test
# device.  rv32-gen check compares each result line of its UART output with Lean's operations and
# with the model and requires one line for each case.
# Usage: tests/baremetal/rv32-gen.sh SEED N.  Needs riscv64-unknown-elf-as and -ld and
# qemu-system-riscv32.
set -euo pipefail
out=build/baremetal/rv32-gen
mkdir -p $out
lake env .lake/build/bin/rv32-gen gen $1 $2 $out/gen.s
riscv64-unknown-elf-as -march=rv32im_zifencei -mabi=ilp32 -o $out/gen.o $out/gen.s
riscv64-unknown-elf-ld -m elf32lriscv -Ttext=0x80000000 --section-start=.genops=0x80800000 \
  --section-start=.genarea=0x80900000 -e _start -o $out/gen.elf $out/gen.o
timeout 600 qemu-system-riscv32 -M virt -bios none -display none -monitor none \
  -serial file:$out/gen.serial -kernel $out/gen.elf </dev/null
lake env .lake/build/bin/rv32-gen check $1 $2 $out/gen.serial
