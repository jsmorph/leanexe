#!/usr/bin/env bash
# The reflected WASI source and encoding of Verified/Wasi/ReflectCommandCases.lean in the Wasmtime
# host.  tools/Emit.lean writes the callable module and the command, which wasm-tools validates.
# Each case of tests/wasi/reflection runs in a directory of its own: calls.tsv the calls of the
# callable module and commands.tsv the command.  Each must end with the table's status and give the
# table's control record, standard output, and standard error, and the host must write nothing to
# its own standard output and standard error.
# Needs wasm-tools and the Wasmtime host.
set -euo pipefail
f=tests/wasi/reflection
out=build/wasi/reflection
host=build/tools/leanexe-wasmtime-host
mkdir -p $out
lake env lean -j1 --run tools/Emit.lean Verified.Wasi.ReflectCommandCases \
  Verified.Wasi.ReflectCommandCases.callable.module $out/callable.wasm
lake env lean -j1 --run tools/Emit.lean Verified.Wasi.ReflectCommandCases \
  Verified.Wasi.ReflectCommandCases.command.module $out/command.wasm
wasm-tools validate $out/callable.wasm
wasm-tools validate $out/command.wasm
{
  while IFS=$'\t' read -r name export argument input expected stdout stderr; do
    d=$out/$name
    mkdir -p $d
    s=0
    $host --wasi --stdin-file $f/$input --stdout-file $d/stdout --stderr-file $d/stderr --control-file $d/control \
      call $out/callable.wasm $export i64 $([ $argument = _ ] || echo i64:$argument) \
      </dev/null >$d/host.out 2>$d/host.err || s=$?
    for x in $expected:control $stdout:stdout $stderr:stderr empty.bin:host.out empty.bin:host.err; do
      cmp $f/${x%:*} $d/${x#*:} >&2
    done
    echo $name $s 0
  done <$f/calls.tsv
  while IFS=$'\t' read -r name input status expected stdout stderr; do
    d=$out/$name
    mkdir -p $d
    s=0
    $host --wasi --stdin-file $f/$input --stdout-file $d/stdout --stderr-file $d/stderr --control-file $d/control \
      run $out/command.wasm </dev/null >$d/host.out 2>$d/host.err || s=$?
    for x in $expected:control $stdout:stdout $stderr:stderr empty.bin:host.out empty.bin:host.err; do
      cmp $f/${x%:*} $d/${x#*:} >&2
    done
    echo $name $s $status
  done <$f/commands.tsv
} | awk '$2 != $3' | diff /dev/null -
