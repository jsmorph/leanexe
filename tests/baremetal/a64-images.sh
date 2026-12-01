#!/usr/bin/env bash
# The AArch64 back end's programs as arm64 Images that Lean writes whole (LeanExe/A64/Startup.lean),
# under QEMU's virt machine.  a64-programs emit writes each program's Image, NAME.img, with the
# bytes that the UART must show and the status with which the program must end.  The kernel then
# checks, through the file modules ImageFiles*.lean below in the Images' directory, that each Image
# holds the bytes that genImage gives and that the run from boot reaches PSCI SYSTEM_OFF with the
# program's output.  Each Image must load where the theorems assume, and its run under QEMU must
# end with status 0 and show the expected bytes and then one byte, the status.  ACCEL selects
# QEMU's accelerator, as tests/baremetal/qemu.sh describes.
# Needs qemu-system-aarch64.
set -euo pipefail
out=build/baremetal/a64-images
rm -rf build/baremetal/a64-images
mkdir -p $out
lake env .lake/build/bin/a64-programs emit $out
for f in ImageFiles ImageFilesEuler ImageFilesGpt ImageFilesExp ImageFilesSin ImageFilesF32 \
    ImageFilesFloor ImageFilesConvert ImageFilesInt64Text; do
  tests/axioms.sh tests/TestSupport/A64/$f.lean $out
done
for img in $out/*.img; do
  t=${img%.img}
  tests/baremetal/a64-loadcheck.sh $img
  { cat $t.expected; printf "\\x$(printf %02x $(cat $t.status))"; } >$t.want
  tests/baremetal/qemu.sh virt -monitor none -serial file:$t.serial -kernel $img </dev/null
  cmp $t.want $t.serial
done
