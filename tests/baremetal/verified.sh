#!/usr/bin/env bash
# The cases of the registered module NAME on bare metal under QEMU's virt machine for AArch64,
# without libc or an operating system (docs/native-bare-metal.md, milestone B1).  native-verified
# writes the module's C translation, its export tables, and its list of the functions that take the
# call depth; CompCert compiles the translation, and also to assembly, from which
# baremetal/stack-bound.sh bounds the stack of each function and in which baremetal/access-check.sh
# finds no instruction that requires an aligned access.  baremetal/build.sh links it with
# hosts/native-host.c, whose main becomes host_main, the C library of baremetal/libc, and export
# tables compiled with LX_STACK_MARK, which report the stack of each case's call.
# tests/baremetal/verified.py then runs the module's lines of build/verified/cases.txt, and for
# euler and sums those of build/module-cases.txt, whose exports the translation contains.  A module
# without a translation has no cases here.
# Usage: tests/baremetal/verified.sh NAME.  Needs CCOMP and CCOMP_STDLIB of CompCert 3.18 for
# AArch64, qemu-system-aarch64, and uv.
set -euo pipefail
name=$1
out=build/baremetal/verified/$name
ccomp="${CCOMP:-ccomp} ${CCOMP_STDLIB:+-stdlib $CCOMP_STDLIB}"
export STACK_SIZE=${STACK_SIZE:-0x400000}
mkdir -p $out
IFS=: read -r module constant _ < <(grep ":$name\$" tests/verified/modules.txt)
s=0; lake env .lake/build/bin/native-verified emit $module $constant $name $out || s=$?
[ $s != 3 ] || exit 0
[ $s = 0 ]
$ccomp -I baremetal/libc -I hosts -Dmain=host_main -Werror=implicit-function-declaration \
  -c hosts/native-host.c -o $out/host.o
$ccomp -I baremetal/libc -c baremetal/libc/libc.c -o $out/libc.o
$ccomp -fno-common -c $out/$name.c -o $out/module.o
$ccomp -fno-common -S $out/$name.c -o $out/module.s
baremetal/stack-bound.sh $out/$name.depth $out/module.s >$out/bounds.txt
baremetal/access-check.sh $out/module.s
$ccomp -I hosts -DLX_STACK_MARK -c $out/${name}_glue.c -o $out/glue.o
baremetal/build.sh $out/host.elf $out/host.o $out/libc.o $out/glue.o $out/module.o
awk -F'|' -v name=$name 'NR == FNR { e[$0]; next } $1 == name && $2 in e' $out/$name.exports \
  build/verified/cases.txt | uv run tests/baremetal/verified.py $out
case $name in
  euler) prefix=euler ;;
  sums) prefix=shapes ;;
  *) exit 0 ;;
esac
sed -n "s/^$prefix|//p" build/module-cases.txt | awk -F'|' 'NR == FNR { e[$0]; next } $1 in e' \
  $out/$name.exports - | uv run tests/baremetal/verified.py --calls $out
