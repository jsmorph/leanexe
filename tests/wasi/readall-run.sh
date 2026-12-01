#!/usr/bin/env bash
# The readAll command of Verified/Examples/WasiReadAll.lean, which copies standard input to standard
# output and exits with status 1 once it has read more than 1,000,000 bytes, in the Wasmtime host,
# after tests/wasi/ReadAll.lean runs it in native Lean.  tools/Emit.lean writes its module, which
# wasm-tools validates.  On random inputs from a file and from a pipe, an input of at most 1,000,000
# bytes must give itself and the control record wasi-exit 0, and a longer one a prefix of more than
# 1,000,000 bytes, at most 4,096 more from a file and 1,024 more from a pipe, and wasi-exit 1.
# Standard input a directory gives 31 and nothing written, and standard output /dev/full 51.  The
# results must be those of tests/wasi/readall.expected.
# Needs wasm-tools and the Wasmtime host.
set -euo pipefail
out=build/wasi/readall
host=build/tools/leanexe-wasmtime-host
mkdir -p $out
lake env lean -j1 --run tests/wasi/ReadAll.lean
lake env lean -j1 --run tools/Emit.lean Verified.Examples.WasiReadAll Verified.Examples.WasiReadAll.command.module \
  $out/readall.wasm
wasm-tools validate $out/readall.wasm
{
  for size in 0 1 4095 4096 4097 65536 1000000 1000001 3000000; do
    in=$out/input-$size
    head -c $size /dev/urandom >$in
    $host --stdin-file $in --stdout-file $out/file-$size --control-file $out/file-$size.control run $out/readall.wasm ||
      true
    cat $in | $host --stdout-file $out/pipe-$size --control-file $out/pipe-$size.control run $out/readall.wasm || true
    for kind in file:4096 pipe:1024; do
      o=$out/${kind%:*}-$size
      n=$(stat -c %s $o)
      cmp -n $n $in $o >&2
      echo $size ${kind%:*} $(cat $o.control) $((size <= 1000000 ? n == size : n > 1000000 && n <= 1000000 + ${kind#*:}))
    done
  done
  s=0
  $host --stdin-file / --stdout-file $out/read-error --control-file $out/read-error.control run $out/readall.wasm || s=$?
  echo read-error $s $(cat $out/read-error.control) $(stat -c %s $out/read-error)
  s=0
  $host --stdin-file $out/input-4097 --stdout-file /dev/full --control-file $out/write-error.control \
    run $out/readall.wasm || s=$?
  echo write-error $s $(cat $out/write-error.control)
} | diff tests/wasi/readall.expected -
