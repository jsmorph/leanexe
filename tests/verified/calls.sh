#!/usr/bin/env bash
# Calls of a module in the Wasmtime host against expected results.  Each line
# NAME|RESULT|ARGS|EXPECTED of standard input calls the export NAME of WASM with the arguments ARGS,
# and the result, as words separated by commas, must be EXPECTED.
# Usage: tests/verified/calls.sh WASM <CASES.  Needs build/tools/leanexe-wasmtime-host.
set -euo pipefail
cat >"$1.cases"
while IFS='|' read -r name result args _; do
  echo "$name|$result|$args|$(build/tools/leanexe-wasmtime-host call "$1" $name $result $args | tr -d '[] ' | paste -sd, -)"
done <"$1.cases" | diff "$1.cases" -
