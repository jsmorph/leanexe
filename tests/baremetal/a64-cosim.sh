#!/usr/bin/env bash
# The co-simulation of the AArch64 model of LeanExe/A64/Machine.lean against QEMU's virt machine
# (tests/TestSupport/A64/Cosim.lean).  a64-cosim gen writes a harness of PER_FORM cases of each of
# the model's forms from the seed SEED.  baremetal/build.sh links it with tests/baremetal/a64cosim.c
# and the startup code built with DEFAULT_NAN, which sets FPCR.DN as the back end's Images do.  The
# program must end with status 0 under QEMU, and a64-cosim check compares each case line of its UART
# output with the model.  ACCEL selects QEMU's accelerator, as tests/baremetal/qemu.sh describes.
# Usage: tests/baremetal/a64-cosim.sh SEED PER_FORM.  Needs CCOMP and CCOMP_STDLIB of CompCert 3.18
# for AArch64 and qemu-system-aarch64.
set -euo pipefail
out=build/baremetal/a64-cosim
mkdir -p $out
lake env .lake/build/bin/a64-cosim gen $1 $2 $out/cases.s
${CCOMP:-ccomp} -c $out/cases.s -o $out/cases.o
baremetal/build.sh $out/cosim.elf tests/baremetal/a64cosim.c $out/cases.o -- -DDEFAULT_NAN
tests/baremetal/qemu.sh virt -monitor none -serial file:$out/cosim.serial -kernel $out/cosim.elf </dev/null
tail -n 1 $out/cosim.serial | grep '^R:exit 0 '
lake env .lake/build/bin/a64-cosim check $out/cosim.serial
