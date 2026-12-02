#!/usr/bin/env bash
# The floating-point forms of LeanExe/A64/Machine.lean against QEMU or the processor
# (tests/TestSupport/A64/FpVectors.lean).  a64-fpvectors gen writes an arm64 Image of COUNT vectors
# of each of FADD, FSUB, FMUL, FDIV, FSQRT, UCVTF, FCMP, and FCVTZU from SEED, or of the forms FORM
# when given.  The Image must load where the theorems assume and end with status 0 under QEMU's
# virt machine, whose accelerator ACCEL selects as tests/baremetal/qemu.sh describes, and
# a64-fpvectors check compares each result word of its UART output with the model.  Under KVM,
# taskset chooses the processor.
# Usage: tests/baremetal/a64-fpvectors.sh SEED COUNT [FORM...].  Needs qemu-system-aarch64.
set -euo pipefail
out=build/baremetal/a64-fpvectors
mkdir -p $out
lake env .lake/build/bin/a64-fpvectors gen $1 $2 $out "${@:3}"
tests/baremetal/a64-loadcheck.sh $out/fp.img
TIMEOUT=3600 tests/baremetal/qemu.sh virt -monitor none -serial file:$out/fp.serial -kernel $out/fp.img </dev/null
lake env .lake/build/bin/a64-fpvectors check $out $out/fp.serial
