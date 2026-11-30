#!/usr/bin/env bash
# The co-simulation of the Cortex-M7 model of LeanExe/M7/Machine.lean against QEMU's mps2-an500
# (tests/TestSupport/M7/Cosim.lean).  m7-cosim gen writes a harness of PER_FORM cases of each of the
# model's forms, of the calls of udivmod64 on the boundary operands and DIV random pairs, and of the
# fixed cases of the immediates, from the seed SEED.  baremetal/armv7m/build.sh links it with
# tests/baremetal/m7cosim.c and the startup code for mps2-an500, which enables the floating-point
# unit whose registers the harness uses to save the state after each case.  The program must end
# with status 0 through semihosting, and m7-cosim check compares each case line and division line
# of its UART output with the model.
# Usage: tests/baremetal/m7-cosim.sh SEED PER_FORM DIV.  Needs CCOMP and CCOMP_STDLIB of CompCert
# 3.18 configured armv7m-eabihf and qemu-system-arm.
set -euo pipefail
out=build/baremetal/m7-cosim
mkdir -p $out
lake env .lake/build/bin/m7-cosim gen $1 $2 $3 $out/cases.s
${CCOMP:-ccomp} ${CCOMP_STDLIB:+-stdlib $CCOMP_STDLIB} -c $out/cases.s -o $out/cases.o
BOARD=mps2-an500 baremetal/armv7m/build.sh $out/cosim.elf tests/baremetal/m7cosim.c $out/cases.o
timeout 120 qemu-system-arm -M mps2-an500 -display none -monitor none -serial file:$out/cosim.serial \
  -semihosting-config enable=on,target=native -kernel $out/cosim.elf </dev/null
lake env .lake/build/bin/m7-cosim check $out/cosim.serial
