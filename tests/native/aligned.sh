#!/usr/bin/env bash
# native-verified build --aligned must build the CRC programs of
# tests/TestSupport/Native/AlignedCrc.lean, compiled with verified_compile.alignedNative, and must
# refuse, with status 4, a message, and no C file, Library.Arrays.Word.Compiled, compiled without
# that option, and Verified.Examples.Literals, which has byte literals.  Needs CCOMP and CLIGHTGEN
# as for tests/native/verified.sh.
set -eu
out=build/native/aligned
build="lake env .lake/build/bin/native-verified build --aligned"
mkdir -p $out
$build TestSupport.Native.AlignedCrc TestSupport.Native.AlignedCrc.compiled.module crcaligned $out
s=0; $build Library.Arrays.Word.Compiled Library.Arrays.Word.compiled.module word $out >$out/word.log 2>&1 || s=$?
[ $s = 4 ] && grep -q 'Library.Arrays.Word.compiled.translationAligned_eq is missing' $out/word.log &&
  [ ! -e $out/word.c ] || { cat $out/word.log; exit 1; }
s=0; $build Verified.Examples.Literals Verified.Examples.Literals.compiled.module literals $out >$out/literals.log 2>&1 || s=$?
[ $s = 4 ] && grep -q 'the program has byte literals' $out/literals.log &&
  [ ! -e $out/literals.c ] || { cat $out/literals.log; exit 1; }
