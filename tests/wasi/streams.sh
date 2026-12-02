#!/usr/bin/env bash
# A stream program as its native executable NATIVE and as its module WASM in the Wasmtime host.
# For each line NAME STATUS of DIR/cases.tsv, the input NAME.input must give the output
# NAME.expected, nothing on standard error, and the status STATUS.  A read from a directory must
# end the native program with an error with code 21 and the module with errno 31, and a write of
# the output for DIR/write.input to /dev/full with code 28 and errno 51.
# Usage: tests/wasi/streams.sh NATIVE WASM DIR.  Needs build/tools/leanexe-wasmtime-host.
set -euo pipefail
native=$1 wasm=$2 dir=$3
host=build/tools/leanexe-wasmtime-host
awk -F'\t' '{ print $1 " native " $2; print $1 " wasm " $2 " wasi-exit " $2 }' "$dir/cases.tsv" >"$dir/want"
printf '%s\n' 'read native 1 error code: 21' 'read wasm 31 wasi-exit 31' \
  'write native 1 error code: 28' 'write wasm 51 wasi-exit 51' >>"$dir/want"
{
  while IFS=$'\t' read -r name status; do
    s=0; "$native" <"$dir/$name.input" >"$dir/$name.out" 2>"$dir/$name.err" || s=$?
    cmp "$dir/$name.expected" "$dir/$name.out"
    cmp /dev/null "$dir/$name.err"
    echo "$name native $s"
    s=0; $host --stdin-file "$dir/$name.input" --stdout-file "$dir/$name.out" \
      --stderr-file "$dir/$name.err" --control-file "$dir/control" run "$wasm" || s=$?
    cmp "$dir/$name.expected" "$dir/$name.out"
    cmp /dev/null "$dir/$name.err"
    echo "$name wasm $s $(cat "$dir/control")"
  done <"$dir/cases.tsv"
  s=0; "$native" </ >/dev/null 2>"$dir/err" || s=$?
  echo "read native $s $(grep -o 'error code: [0-9]*' "$dir/err")"
  s=0; $host --stdin-file / --stdout-file /dev/null --control-file "$dir/control" run "$wasm" || s=$?
  echo "read wasm $s $(cat "$dir/control")"
  s=0; "$native" <"$dir/write.input" >/dev/full 2>"$dir/err" || s=$?
  echo "write native $s $(grep -o 'error code: [0-9]*' "$dir/err")"
  s=0; $host --stdin-file "$dir/write.input" --stdout-file /dev/full --control-file "$dir/control" \
    run "$wasm" || s=$?
  echo "write wasm $s $(cat "$dir/control")"
} | diff "$dir/want" -
