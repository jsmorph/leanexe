#!/usr/bin/env bash
# Elaborates the Lean file FILE in the directory DIR, the repository's root unless given, where the
# file's theorems read the files that they are about.  It fails when the elaboration fails, when
# the file prints no axiom report, or when a report of its #print axioms names an axiom other than
# propext, Classical.choice, and Quot.sound.
# Usage: tests/axioms.sh FILE [DIR]
set -euo pipefail
out=$(lake env sh -c 'cd "$1" && lean -j1 "$2"' sh ${2:-.} $(realpath $1)) || { echo "$out"; exit 1; }
echo "$out"
grep -q -E 'depends on axioms|does not depend on any axioms' <<<"$out"
! tr '\n' ' ' <<<"$out" | grep -o 'depends on axioms: \[[^]]*\]' |
  grep -v -E '\[((propext|Classical\.choice|Quot\.sound),? *)+\]'
