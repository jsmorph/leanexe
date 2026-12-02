#!/usr/bin/env bash
# The co-simulation of the RV32IM model of LeanExe/RV32/Machine.lean against QEMU's virt machine
# (tests/TestSupport/RV32/Cosim.lean).  rv32-cosim gen writes a harness of PER_FORM cases of each of
# the model's forms and of the fixed cases from the seed SEED, in assembly with no startup code.
# The GNU assembler and linker for RISC-V place it at 0x80000000, where QEMU's reset code jumps
# with -bios none, and the program must end with status 0 through the SiFive test device.
# rv32-cosim check compares each case line of its UART output with the model and requires one line
# for each case.
# Usage: tests/baremetal/rv32-cosim.sh SEED PER_FORM.  Needs riscv64-unknown-elf-as and -ld and
# qemu-system-riscv32.
set -euo pipefail
out=build/baremetal/rv32-cosim
mkdir -p $out
msg=$(lake env .lake/build/bin/rv32-cosim gen $1 $2 $out/cases.s)
echo "$msg"
count=${msg#rv32-cosim: }
count=${count%% cases*}
riscv64-unknown-elf-as -march=rv32im_zifencei -mabi=ilp32 -o $out/cases.o $out/cases.s
riscv64-unknown-elf-ld -m elf32lriscv -Ttext=0x80000000 -e _start -o $out/cosim.elf $out/cases.o
timeout 600 qemu-system-riscv32 -M virt -bios none -display none -monitor none -serial file:$out/cosim.serial \
  -kernel $out/cosim.elf </dev/null
lake env .lake/build/bin/rv32-cosim check $out/cosim.serial $count
