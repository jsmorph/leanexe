#!/usr/bin/env bash
# Byte cases.  Each line EXPORT KIND ARGS EXPECTED ALLOCATIONS RELEASES of standard input, separated
# by tabs, with _ for an empty field, calls EXPORT with the arguments ARGS through PROGRAM, which is
# the Wasmtime host with the module WASM or a C program of tests/native/verified.sh.  The result must
# be EXPECTED with the allocation and release counts ALLOCATIONS and RELEASES, or, for EXPECTED trap,
# the call must fail with a trap at unreachable.
# Usage: tests/wasi/bytecases.sh PROGRAM [WASM] <CASES
set -euo pipefail
cases=$(cat)
while IFS=$'\t' read -r export kind args expected _; do
  if [ "$expected" = trap ]; then
    s=0
    out=$("$1" call ${2:-} $export $kind ${args#_} 2>&1) || s=$?
    [ $s != 0 ] && grep -q unreachable <<<"$out" && echo "$export	$kind	$args	trap	_	_"
  else
    out=$("$1" call-stats ${2:-} $export $kind ${args#_})
    result=$(sed '$d' <<<"$out")
    echo "$export	$kind	$args	${result:-_}	$(tail -n 1 <<<"$out" | cut -d' ' -f2- | tr ' ' '\t')"
  fi
done <<<"$cases" | diff <(echo "$cases") -
