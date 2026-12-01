#!/usr/bin/env bash
# Calls of a module against expected results.  Each line NAME|RESULT|ARGS|EXPECTED of standard input
# runs COMMAND NAME RESULT ARGS, which calls the export NAME with the arguments ARGS, and the
# result, as words separated by commas, must be EXPECTED.  COMMAND is the Wasmtime host's call with
# a module, as build/tools/leanexe-wasmtime-host call build/verified/drone.wasm, or a C program's.
# Usage: tests/verified/calls.sh COMMAND... <CASES
set -euo pipefail
cases=$(cat)
while IFS='|' read -r name result args _; do
  echo "$name|$result|$args|$("$@" $name $result $args | tr -d '[] ' | paste -sd, -)"
done <<<"$cases" | diff <(echo "$cases") -
