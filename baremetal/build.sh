#!/usr/bin/env bash
# Builds OUT, a program for QEMU's virt machine for AArch64 without libc, from the C files and
# objects INPUT, with the startup code, its reports, and the linker script of this directory
# (docs/native-bare-metal.md).  CompCert compiles each C file with -fno-common, so that a global
# without an initializer, such as lx_mem, is a definition in .bss addressed directly, and links the
# objects with -nostdlib; each object lies beside OUT, named OUT.BASE.o.  The defines after -- go to
# the startup code's preprocessor, and ACCEL=kvm adds -DPSCI_EXIT, so that the program ends with
# PSCI SYSTEM_OFF.  When STACK_DEPTHS names the list of the functions that take the call depth, as
# native-verified and native-bare write it, each input must be a C file, also compiled to assembly
# as OUT.BASE.s, and the build fails unless baremetal/stack-bound.sh bounds the stack of main within
# STACK_SIZE, 0x100000 unless set, writing the bound to OUT.bound, and unless
# baremetal/access-check.sh finds no instruction that requires an aligned access.
# Usage: baremetal/build.sh OUT INPUT... [-- -DNAME...].  Needs CCOMP and CCOMP_STDLIB, CompCert
# 3.18 for aarch64-linux.
set -euo pipefail
ccomp="${CCOMP:-ccomp} ${CCOMP_STDLIB:+-stdlib $CCOMP_STDLIB}"
out=$1
shift
inputs=()
while [ $# -gt 0 ] && [ "$1" != -- ]; do
  inputs+=("$1")
  shift
done
[ $# = 0 ] || shift
[ ${ACCEL:-tcg} = tcg ] || set -- "$@" -DPSCI_EXIT
stack=${STACK_SIZE:-0x100000}
$ccomp "$@" -c baremetal/start.S -o $out.start.o
$ccomp -c baremetal/report.c -o $out.report.o
objects=($out.start.o $out.report.o)
for input in "${inputs[@]}"; do
  case $input in
    *.c)
      objects+=($out.$(basename ${input%.c}).o)
      $ccomp -fno-common -c $input -o ${objects[-1]}
      [ -z "${STACK_DEPTHS:-}" ] || $ccomp -fno-common -S $input -o $out.$(basename ${input%.c}).s ;;
    *) objects+=($input) ;;
  esac
done
if [ -n "${STACK_DEPTHS:-}" ]; then
  baremetal/stack-bound.sh -r main -l $((stack)) $STACK_DEPTHS $out.*.s >$out.bound
  baremetal/access-check.sh $out.*.s
fi
$ccomp -nostdlib -static -T baremetal/link.ld -Wl,--build-id=none -Wl,--defsym,STACK_SIZE=$stack \
  "${objects[@]}" -o $out
