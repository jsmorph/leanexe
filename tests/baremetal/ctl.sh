#!/usr/bin/env bash
# The controller programs under QEMU's virt machine for AArch64.  native-bare writes each program's
# C text, its translation followed by lx_in, lx_out, and a main that runs the step forever, with the
# eight bytes of lx_in and the bytes of the first windows that the step's Lean function gives;
# clightgen reads each text back, and native-bare check-ctl compares the whole program with the
# program of the theorem.  Each program, built with baremetal/build.sh, whose stack bound must hold,
# runs under QEMU with NAME.in at lx_in, 0x70000000, until its UART output has the size of
# NAME.expected, which it must equal.  The module NAME.wasm then runs the step in Wasmtime, a call
# of the export NAME.export for each window from the state NAME.state, and the states must be those
# of NAME.expected.
# Needs CCOMP, CCOMP_STDLIB, and CLIGHTGEN of CompCert 3.18 for AArch64, qemu-system-aarch64, and
# build/tools/leanexe-wasmtime-host.
set -euo pipefail
out=build/baremetal/ctl
rm -rf build/baremetal/ctl
lake env .lake/build/bin/native-bare emit-ctl $out
for c in $out/*.c; do
  (cd $out && ${CLIGHTGEN:-clightgen} ${c##*/})
done
lake env .lake/build/bin/native-bare check-ctl $out
for c in $out/*.c; do
  t=${c%.c}
  STACK_DEPTHS=$t.depth baremetal/build.sh $t.elf $c
  mkfifo $t.fifo
  tests/baremetal/qemu.sh virt -monitor none -serial stdio \
    -device loader,file=$t.in,addr=0x70000000,force-raw=on -kernel $t.elf </dev/null >$t.fifo &
  head -c $(stat -c %s $t.expected) $t.fifo >$t.serial
  kill $! || true
  cmp $t.serial $t.expected
  od -An -tu8 -v $t.expected | tr -s ' ' '\n' | grep . >$t.states
  s=$(cat $t.state)
  x=$(od -An -tu8 -N8 $t.in | tr -d ' ')
  while read -r _; do
    s=$(build/tools/leanexe-wasmtime-host call $t.wasm $(cat $t.export) i64 i64:$s i64:$x </dev/null)
    echo $s
  done <$t.states | diff $t.states -
done
