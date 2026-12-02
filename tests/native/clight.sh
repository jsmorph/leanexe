#!/usr/bin/env bash
# The Lean copy of Clight's semantics against CompCert's reference interpreter.  clight-diff writes
# COUNT random programs from SEED, the fixed programs with NaNs, and COUNT trace and input programs,
# each with the output that the Lean copy gives under the instance of Archi that ARCHI names, and
# ccomp -interp runs each: the outputs must agree, and a program that the copy finds stuck must
# stop with "Undefined behavior".  A program that exhausts the copy's fuel is skipped.  The programs
# stay in build/native/clight/SEED for tests/native/clight-rocq.sh.
# Usage: tests/native/clight.sh SEED COUNT ARCHI.  Needs CCOMP, CompCert 3.18's ccomp for ARCHI.
set -euo pipefail
out=build/native/clight/$1
ccomp=${CCOMP:-ccomp}
.lake/build/bin/clight-diff $1 $2 $3 $out
for c in $out/*.c; do
  t=${c%.c}
  [ "$(cat $t.expected)" != FUEL ] || continue
  case ${t##*/} in
    t* | nan*)
      s=0; actual=$($ccomp -interp -quiet $c 2>/dev/null) || s=$?
      [ $s = 126 ] && grep -q 'Undefined behavior' <<<"$actual" && actual=UB
      [ $s = 0 ] || [ "$actual" = UB ] || actual="ccomp exited with status $s" ;;
    *)
      actual=$($ccomp -interp $c 2>/dev/null | awk '/^ / { sub(/^ +/, " "); line = line $0; next }
        { if (seen) print line; line = $0; seen = 1 } END { if (seen) print line }' |
        sed 's/^Time [0-9]*: //') || true
      grep -q 'Undefined behavior' <<<"$actual" && actual=UB ;;
  esac
  diff -u $t.expected - <<<"$actual"
done
