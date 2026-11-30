#!/usr/bin/env bash
# Elaborates the Lean file FILE in the directory DIR, the repository's root unless given, where the
# file's theorems read the files that they are about.  It fails when the elaboration fails or when
# an axiom report of its #print axioms names an axiom other than propext, Classical.choice, and
# Quot.sound.
# Usage: tests/axioms.sh FILE [DIR]
set -euo pipefail
out=$(lake env sh -c 'cd "$1" && lean -j1 "$2"' sh ${2:-.} $(realpath $1) | tee /dev/stderr)
! tr '\n' ' ' <<<"$out" | grep -o 'depends on axioms: \[[^]]*\]' |
  grep -v -E '\[((propext|Classical\.choice|Quot\.sound),? *)+\]'
