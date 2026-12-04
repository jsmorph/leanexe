#!/usr/bin/env bash
# The translator end to end on the modules of the native theorems of tests/TestSupport/Native.
# native-emit writes each module's C translation and a host program with the lines that Talos's run
# of its calls gives; clightgen reads each C file back and native-emit check compares the Clight
# with the translation; ccomp compiles each translation with its host, and the program must print
# those lines.  For a translation that declares C functions, ccomp also compiles the check of its
# declarations against their headers.  Needs CCOMP, CLIGHTGEN, and CCOMP_STDLIB as for
# tests/native/verified.sh, of a CompCert whose target is the host's.
set -eu
out=build/native/run
arch=$(uname -m)
.lake/build/bin/native-emit emit $out $arch
for name in $(.lake/build/bin/native-emit names); do
  (cd $out && ${CLIGHTGEN:-clightgen} $name.c)
done
.lake/build/bin/native-emit check $out $arch
for name in $(.lake/build/bin/native-emit decls); do
  ${CCOMP:-ccomp} -c -o $out/${name}_decls.o $out/${name}_decls.c
done
for name in $(.lake/build/bin/native-emit names); do
  ${CCOMP:-ccomp} ${CCOMP_STDLIB:+-stdlib $CCOMP_STDLIB} -fno-common -o $out/$name $out/$name.c $out/${name}_host.c
  $out/$name | diff $out/$name.expected -
done
