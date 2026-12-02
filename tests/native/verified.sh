#!/usr/bin/env bash
# Modules translated to C and compiled with CompCert.  For each line MODULE:CONSTANT:NAME of
# standard input, as in tests/verified/modules.txt, native-verified build writes into DIR the C text
# of the module's translation, has clightgen read it back, compares that Clight with the
# translation, and compiles the text with ccomp, which then links it with hosts/native-host.c into
# DIR/NAME.  A module outside the translator's subset has no translation (status 3), and with
# --aligned, which omits the alignment test of load64 and store64, a module without aligned theorems
# is refused (status 4).
# Usage: tests/native/verified.sh DIR [--aligned] <MODULES.  Needs CCOMP, CLIGHTGEN, and
# CCOMP_STDLIB, which name CompCert 3.18's ccomp, clightgen, and run-time library.
set -eu
dir=$1
mkdir -p $dir
while IFS=: read -r module constant name; do
  s=0; lake env .lake/build/bin/native-verified build ${2:-} $module $constant $name $dir </dev/null || s=$?
  case $s in
    0) ${CCOMP:-ccomp} ${CCOMP_STDLIB:+-stdlib $CCOMP_STDLIB} -I hosts -o $dir/$name $dir/$name.o \
         $dir/${name}_glue.c hosts/native-host.c ;;
    3 | 4) ;;
    *) exit $s ;;
  esac
done
