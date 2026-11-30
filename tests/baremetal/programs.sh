#!/usr/bin/env bash
# The programs with a generated main under QEMU's virt machine for AArch64 (docs/native-bare-metal.md,
# test 2).  native-bare writes each program's C text, its translation followed by lx_out and main,
# with the bytes that main must write and the status with which it must end; clightgen reads each
# text back, and native-bare check compares the whole program with the program of the theorem.
# Each program is built with baremetal/build.sh, whose stack bound must hold, and runs under QEMU:
# its UART output must be the expected bytes and then the startup code's report of the expected
# status, with a stack high-water mark within the bound of main.
# Needs CCOMP, CCOMP_STDLIB, and CLIGHTGEN of CompCert 3.18 for AArch64, and qemu-system-aarch64.
set -euo pipefail
out=build/baremetal/programs
rm -rf build/baremetal/programs
lake env .lake/build/bin/native-bare emit $out
for c in $out/*.c; do
  (cd $out && ${CLIGHTGEN:-clightgen} ${c##*/})
done
lake env .lake/build/bin/native-bare check $out
for c in $out/*.c; do
  t=${c%.c}
  STACK_DEPTHS=$t.depth baremetal/build.sh $t.elf $c
  TIMEOUT=600 tests/baremetal/qemu.sh virt -monitor none -serial file:$t.serial -kernel $t.elf </dev/null || true
  n=$(stat -c %s $t.expected)
  head -c $n $t.serial | cmp - $t.expected >&2
  echo "$t $(cat $t.status) $(cut -d' ' -f1 $t.elf.bound) $(tail -c +$((n + 1)) $t.serial)"
done | awk '$4 != "R:exit" || $5 != $2 || $9 > $3' | diff /dev/null -
