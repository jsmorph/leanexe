#!/usr/bin/env bash
# The drone module in Wasmtime against the reference implementation's results: each call of
# tests/drone/cases.txt, and compute on each terrain of tests/drone/corpus.txt.
# Needs build/tools/leanexe-wasmtime-host and build/verified/drone.wasm.
set -eu
host=build/tools/leanexe-wasmtime-host
wasm=build/verified/drone.wasm
while IFS='|' read -r module name result args _; do
  echo "$module|$name|$result|$args|$($host call $wasm $name $result $args | tr -d '[] ' | paste -sd, -)"
done <tests/drone/cases.txt | diff tests/drone/cases.txt -
while IFS='|' read -r terrain _; do
  echo "$terrain|$($host call $wasm compute array-u64 array-u64:$terrain | tr -d '[] ' | paste -sd, -)"
done <tests/drone/corpus.txt | diff tests/drone/corpus.txt -
