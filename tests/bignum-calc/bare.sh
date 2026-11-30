#!/usr/bin/env bash
# The calculator's AArch64 bare-metal program under QEMU's virt machine against Node's BigInt.
# tests/bignum-calc/EmitNative.lean writes message.c, the translation of messageCompiled.module
# followed by lx_in, lx_out, and the main of inMain around calcWords; clightgen reads it back, and
# EmitNative.lean compares that reading with the program of calc_program.  The program, built with
# baremetal/build.sh, whose stack bound must hold, runs once for each message that
# tests/bignum-calc/messages.mjs writes, which QEMU's loader places at lx_in, 0x70000000: its UART
# output must be the message's line as Node's BigInt computes it and the report of status 0, with a
# stack high-water mark within the bound of main, and a length above inMax must give the status 64
# alone.
# Needs CCOMP, CCOMP_STDLIB, and CLIGHTGEN of an AArch64 CompCert 3.18 tree with the change to
# Pallocframe of docs/trusted-base.md, qemu-system-aarch64, and Node.
set -euo pipefail
out=build/bignum-calc/bare
mkdir -p $out
lake env lean -j1 --run tests/bignum-calc/EmitNative.lean emit $out
(cd $out && ${CLIGHTGEN:-clightgen} message.c)
lake env lean -j1 --run tests/bignum-calc/EmitNative.lean check $out
STACK_DEPTHS=$out/message.depth baremetal/build.sh $out/message.elf $out/message.c
rm -rf $out/messages
node tests/bignum-calc/messages.mjs $out/messages
printf '\371\377\377\000\000\000\000\000' >$out/messages/over.in
: >$out/messages/over.want
for in in $out/messages/*.in; do
  tests/baremetal/qemu.sh virt -monitor none -serial file:$in.serial \
    -device loader,file=$in,addr=0x70000000,force-raw=on -kernel $out/message.elf </dev/null || true
  n=$(stat -c %s ${in%.in}.want)
  head -c $n $in.serial | cmp - ${in%.in}.want >&2
  status=0
  [ $in != $out/messages/over.in ] || status=64
  echo "$in $status $(cut -d' ' -f1 $out/message.elf.bound) $(tail -c +$((n + 1)) $in.serial)"
done | awk '$4 != "R:exit" || $5 != $2 || $9 > $3' | diff /dev/null -
