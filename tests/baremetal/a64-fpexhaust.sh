#!/usr/bin/env bash
# The exhaustive test of the single-precision forms of LeanExe/A64/Machine.lean against QEMU or the
# processor (tests/TestSupport/A64/FpExhaust.lean).  a64-fpexhaust gen writes an arm64 Image of the
# cases CASE, every case unless given, over SAMPLE chunks of 2^16 words of each case, or every
# chunk when SAMPLE is 0, and expect computes the digests of Talos's results in TASKS tasks.  With
# SAMPLE other than 0, the digests of the model's runs of the cases' code must equal Talos's.  The
# Image must load where the theorems assume and end with status 0 under QEMU's virt machine, whose
# accelerator ACCEL selects as tests/baremetal/qemu.sh describes, and a64-fpexhaust check compares
# each chunk's digest of the UART output with Talos's.  Talos's digests of every chunk take hours
# of a host's cores; the commands stripes and join of a64-fpexhaust split that work over hosts.
# Usage: tests/baremetal/a64-fpexhaust.sh SAMPLE TASKS [CASE...].  Needs qemu-system-aarch64.
set -euo pipefail
out=build/baremetal/a64-fpexhaust
x=.lake/build/bin/a64-fpexhaust
mkdir -p $out
cases=${*:3}
lake env $x gen $out $1 ${cases:-all}
lake env $x expect $out $2
if [ $1 != 0 ]; then
  lake env $x expect $out $2 model
  cmp $out/ex.expect $out/ex.model
fi
tests/baremetal/a64-loadcheck.sh $out/ex.img
TIMEOUT=7200 tests/baremetal/qemu.sh virt -monitor none -serial file:$out/ex.serial -kernel $out/ex.img </dev/null
lake env $x check $out $out/ex.serial
