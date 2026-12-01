#!/usr/bin/env bash
# The AArch64 Images that read their input from the UART, under QEMU's virt machine: GCD's loop of
# tests/TestSupport/A64/Uart.lean, the flip of bit 5 of each byte of Flip.lean, and the maximum
# segment sum of Mss.lean.  a64-uart emit writes gcduart.img, flip.img, and mss.img, and for each
# case the bytes that the UART delivers, NAME.in, and those that it must show, NAME.want.  The
# kernel checks the Images' file modules in their directory.  Each Image must load where the
# theorems assume.  Each case runs twice, with the UART on a file and with the UART on a pipe into
# which the input comes in pieces of 1, 3, 5, and 7 bytes with pauses, and QEMU must end with status
# 0 after showing NAME.want.  A break on the UART must give the status 65 alone.  ACCEL selects
# QEMU's accelerator, as tests/baremetal/qemu.sh describes.
# Needs qemu-system-aarch64.
set -euo pipefail
out=build/baremetal/a64-uart
rm -rf build/baremetal/a64-uart
mkdir -p $out
lake env .lake/build/bin/a64-uart emit $out
for f in ImageFilesUart ImageFilesFlip ImageFilesMss; do
  tests/axioms.sh tests/TestSupport/A64/$f.lean $out
done
for img in gcduart flip mss; do
  tests/baremetal/a64-loadcheck.sh $out/$img.img
  printf 'chardev-send-break u0\ncont\n' | tests/baremetal/qemu.sh virt -S -monitor stdio \
    -chardev file,id=u0,path=$out/$img.break,input-path=/dev/null -serial chardev:u0 \
    -kernel $out/$img.img >/dev/null
  printf '\101' | cmp - $out/$img.break
done
for in in $out/*.in; do
  t=${in%.in}
  case ${t##*/} in gcduart*) img=gcduart ;; flip*) img=flip ;; mss*) img=mss ;; esac
  tests/baremetal/qemu.sh virt -monitor none -chardev file,id=u0,path=$t.file,input-path=$in \
    -serial chardev:u0 -kernel $out/$img.img </dev/null
  cmp $t.want $t.file
  tests/pieces.sh $in | tests/baremetal/qemu.sh virt -monitor none -serial stdio -kernel $out/$img.img >$t.pipe
  cmp $t.want $t.pipe
done
