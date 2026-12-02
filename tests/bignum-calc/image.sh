#!/usr/bin/env bash
# The calculator's AArch64 Image under QEMU's virt machine against Node's BigInt.
# tests/bignum-calc/messages.mjs writes each message, the length in eight bytes and then the
# message, with the line that Node's BigInt gives; tests/bignum-calc/EmitImage.lean writes the
# Image, and the kernel checks Demos/BignumCalc/Image.lean in its directory: the file holds the
# generator's bytes and the Image's theorems.  The Image must load where the theorems assume.  With
# the UART on a file, each message must give its line and then the status 0, a message longer than
# 65,536 bytes the status 64 alone, the length 0 the line 4 and the status 0, and the length
# 2^64 - 1 the status 64.  One message must give the same with its bytes on a pipe in pieces, and a
# break on the UART must give the status 65 alone.  ACCEL selects QEMU's accelerator, as
# tests/baremetal/qemu.sh describes.
# Needs Node and qemu-system-aarch64.
set -euo pipefail
out=build/bignum-calc/image
img=$out/bignum-calc.img
rm -rf build/bignum-calc/image
mkdir -p $out/cases
node tests/bignum-calc/messages.mjs $out/messages
lake env lean -j1 --run tests/bignum-calc/EmitImage.lean $img
tests/axioms.sh Demos/BignumCalc/Image.lean $out
tests/baremetal/a64-loadcheck.sh $img
for in in $out/messages/*.in; do
  t=$out/cases/$(basename ${in%.in})
  cp $in $t.in
  if [ $(stat -c %s $in) -gt 65544 ]; then
    printf '\100' >$t.want
  else
    { cat ${in%.in}.line; printf '\0'; } >$t.want
  fi
done
printf '\0\0\0\0\0\0\0\0' >$out/cases/emptymsg.in
printf '4\0' >$out/cases/emptymsg.want
printf '\377\377\377\377\377\377\377\377' >$out/cases/largest.in
printf '\100' >$out/cases/largest.want
for in in $out/cases/*.in; do
  tests/baremetal/qemu.sh virt -monitor none -chardev file,id=u0,path=${in%.in}.file,input-path=$in \
    -serial chardev:u0 -kernel $img </dev/null
  cmp ${in%.in}.want ${in%.in}.file
done
set -- $out/messages/*.in
tests/pieces.sh $1 | tests/baremetal/qemu.sh virt -monitor none -serial stdio -kernel $img >$out/pipe
cmp $out/cases/$(basename ${1%.in}).want $out/pipe
printf 'chardev-send-break u0\ncont\n' | tests/baremetal/qemu.sh virt -S -monitor stdio \
  -chardev file,id=u0,path=$out/break,input-path=/dev/null -serial chardev:u0 -kernel $img >/dev/null
printf '\101' | cmp - $out/break
