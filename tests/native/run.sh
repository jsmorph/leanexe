#!/usr/bin/env bash
# The translator end to end on the modules of the native theorems of tests/TestSupport/Native.
# native-emit writes each module's C translation and a host program with the lines that Talos's run
# of its calls gives; clightgen reads each C file back and native-emit check compares the Clight
# with the translation; ccomp compiles each translation with its host, and the program must print
# those lines.  Needs CCOMP, CLIGHTGEN, and CCOMP_STDLIB as for tests/native/verified.sh.
set -eu
out=build/native/run
.lake/build/bin/native-emit emit $out
for name in $(.lake/build/bin/native-emit names); do
  (cd $out && ${CLIGHTGEN:-clightgen} $name.c)
done
.lake/build/bin/native-emit check $out
for name in $(.lake/build/bin/native-emit names); do
  ${CCOMP:-ccomp} ${CCOMP_STDLIB:+-stdlib $CCOMP_STDLIB} -fno-common -o $out/$name $out/$name.c $out/${name}_host.c
  $out/$name | diff $out/$name.expected -
done
