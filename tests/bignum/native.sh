#!/usr/bin/env bash
# The C forms of the bignum library's three modules against their WebAssembly forms.  For each
# module, EmitNative.lean writes the C text of its translation, clightgen reads it back, and
# EmitNative.lean compares that reading with the program of the theorems; ccomp compiles the
# translation with the module's host program, which calls the exports on the cases that
# tests/bignum/run.sh wrote under build/bignum, and the output must equal the WebAssembly module's.
# On a machine other than AArch64 the programs run under qemu-aarch64 with the sysroot
# QEMU_LD_PREFIX, /usr/aarch64-linux-gnu unless set.  Run after tests/bignum/run.sh.  Needs CCOMP,
# CLIGHTGEN, and CCOMP_STDLIB of one AArch64 CompCert 3.18 tree with the change to Pallocframe of
# docs/trusted-base.md.
set -euo pipefail
ccomp=${CCOMP:-ccomp}
run=
[ $(uname -m) = aarch64 ] || run="qemu-aarch64 -L ${QEMU_LD_PREFIX:-/usr/aarch64-linux-gnu}"
while read -r dir name input want; do
  out=build/bignum/native/$name
  mkdir -p $out
  lake env lean -j1 --run $dir/EmitNative.lean emit $out
  (cd $out && ${CLIGHTGEN:-clightgen} $name.c)
  lake env lean -j1 --run $dir/EmitNative.lean check $out
  $ccomp -fno-common -c $out/$name.c -o $out/$name.o
  $ccomp -c $dir/$name.c -o $out/host.o
  $ccomp ${CCOMP_STDLIB:+-stdlib $CCOMP_STDLIB} $out/$name.o $out/host.o -o $out/$name
  $run $out/$name <$input | cmp - $want
done <<EOF2
tests/bignum bignum build/bignum/calls.txt build/bignum/module.txt
tests/bignum/second bignum2 build/bignum/second/cases.txt build/bignum/second/module.txt
tests/bignum/third bignum3 build/bignum/third/cases.txt build/bignum/third/module.txt
EOF2
