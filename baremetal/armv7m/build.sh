#!/usr/bin/env bash
# Builds OUT, a program for a Cortex-M7 board without libc, from the C files and objects INPUT,
# with the startup code start.S and its reports report.c of this directory and the board code
# board.S and linker script link.ld of the subdirectory BOARD: mps2-an500, QEMU's machine, unless
# set, or nucleo-f767zi.  CompCert compiles each C file with -fno-common, so that a global without
# an initializer, such as lx_mem, is a definition in .bss, and links the objects with -nostdlib and
# its run-time library, libcompcert.a, whose functions the code for 64-bit integers calls; each
# object lies beside OUT, named OUT.BASE.o.  The defines after -- go to the preprocessor of the
# startup and board code, and STACK_SIZE, when set, replaces the board's stack size.  OUT.library
# lists the symbols that libcompcert.a defines, and OUT.helpers the image's symbols among them.
# When STACK_DEPTHS names the list of the functions that take the call depth, as native-verified and
# native-bare write it, each input must be a C file, also compiled to assembly as OUT.BASE.s, and
# the build fails unless stack-bound.sh bounds the stack of main within the image's stack, writing
# the bound to OUT.bound, and unless access-check.sh shows each instruction of the disassembly
# OUT.dis that requires a word-aligned address safe.
# Usage: baremetal/armv7m/build.sh OUT INPUT... [-- -DNAME...].  Needs CCOMP and CCOMP_STDLIB,
# CompCert 3.18 configured armv7m-eabihf, and the arm-none-eabi binutils, which NM and OBJDUMP may
# name.
set -euo pipefail
ccomp="${CCOMP:-ccomp} ${CCOMP_STDLIB:+-stdlib $CCOMP_STDLIB}"
nm=${NM:-arm-none-eabi-nm}
board=baremetal/armv7m/${BOARD:-mps2-an500}
out=$1
shift
inputs=()
while [ $# -gt 0 ] && [ "$1" != -- ]; do
  inputs+=("$1")
  shift
done
[ $# = 0 ] || shift
$ccomp "$@" -c baremetal/armv7m/start.S -o $out.start.o
$ccomp "$@" -c $board/board.S -o $out.board.o
$ccomp -c baremetal/armv7m/report.c -o $out.report.o
objects=($out.start.o $out.board.o $out.report.o)
assembly=()
for input in "${inputs[@]}"; do
  case $input in
    *.c)
      objects+=($out.$(basename ${input%.c}).o)
      $ccomp -fno-common -c $input -o ${objects[-1]}
      assembly+=($out.$(basename ${input%.c}).s)
      [ -z "${STACK_DEPTHS:-}" ] || $ccomp -fno-common -S $input -o ${assembly[-1]} ;;
    *)
      [ -z "${STACK_DEPTHS:-}" ]
      objects+=($input) ;;
  esac
done
$ccomp -nostdlib -static -T $board/link.ld -Wl,--build-id=none ${STACK_SIZE:+-Wl,--defsym,STACK_SIZE=$STACK_SIZE} \
  "${objects[@]}" -o $out
lib=${CCOMP_STDLIB:-$(dirname $(command -v ${CCOMP:-ccomp}))/../lib/compcert}/libcompcert.a
$nm --defined-only $lib | awk 'NF == 3 && $2 ~ /^[A-Z]$/ { print $3 }' >$out.library
$nm $out | awk 'NR == FNR { helper[$0]; next } NF == 3 && $3 in helper' $out.library - | sort >$out.helpers
if [ -n "${STACK_DEPTHS:-}" ]; then
  ${OBJDUMP:-arm-none-eabi-objdump} -d --no-show-raw-insn $out >$out.dis
  stack=$($nm $out | awk '$3 == "__stack_top" { t = $1 } $3 == "__stack_bottom" { b = $1 } END { print "0x" t " - 0x" b }')
  baremetal/armv7m/stack-bound.sh -r main -l $((stack)) -d $out.dis $STACK_DEPTHS "${assembly[@]}" >$out.bound
  baremetal/armv7m/access-check.sh $out.dis
fi
