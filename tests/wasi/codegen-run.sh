#!/usr/bin/env bash
# The typed WASI code generation of Verified/Examples/WasiCodegen.lean in the Wasmtime host.
# tools/Emit.lean writes the callable module and two commands, which wasm-tools validates.  Each case
# of tests/wasi/codegen runs in a directory of its own: calls.tsv the calls of the callable module,
# exits.tsv the calls that exit, sessions.tsv sessions of calls, and commands.tsv the commands.  Each
# must end with the table's status and give the table's control record, standard output, and
# standard error, and the host must write nothing to its own standard output, and to its standard
# error a diagnostic exactly when the table says so.
# Needs wasm-tools and the Wasmtime host.
set -euo pipefail
f=tests/wasi/codegen
out=build/wasi/codegen
host=build/tools/leanexe-wasmtime-host
mkdir -p $out
lake env lean -j1 --run tools/Emit.lean Verified.Examples.WasiCodegen Verified.Examples.WasiCodegen.callable \
  $out/callable.wasm
lake env lean -j1 --run tools/Emit.lean Verified.Examples.WasiCodegen Verified.Examples.WasiCodegen.returnedCommand \
  $out/returned.wasm
lake env lean -j1 --run tools/Emit.lean Verified.Examples.WasiCodegen Verified.Examples.WasiCodegen.exitedCommand \
  $out/exited.wasm
for m in callable returned exited; do wasm-tools validate $out/$m.wasm; done
{
  while IFS=$'\t' read -r name export argument result allocations releases input stdout stderr; do
    d=$out/$name
    mkdir -p $d
    s=0
    $host --wasi --stdin-file $f/$input --stdout-file $d/stdout --stderr-file $d/stderr --control-file $d/control \
      call-stats $out/callable.wasm $export i64 $([ $argument = _ ] || echo i64:$argument) \
      </dev/null >$d/host.out 2>$d/host.err || s=$?
    printf '%s\nstats %s %s\n' $result $allocations $releases | cmp - $d/control >&2
    cmp $f/$stdout $d/stdout >&2
    cmp $f/$stderr $d/stderr >&2
    cmp /dev/null $d/host.out >&2
    echo $name $s 0 $(test -s $d/host.err && echo diagnostic || echo empty) empty
  done <$f/calls.tsv
  while IFS=$'\t' read -r name export argument status result diagnostic; do
    d=$out/$name
    mkdir -p $d
    s=0
    $host --wasi --stdin-file $f/empty.bin --stdout-file $d/stdout --stderr-file $d/stderr --control-file $d/control \
      call $out/callable.wasm $export i64 $([ $argument = _ ] || echo i64:$argument) \
      </dev/null >$d/host.out 2>$d/host.err || s=$?
    if [ $result = error ]; then echo error; else echo wasi-exit $result; fi | cmp - $d/control >&2
    cmp $f/x.bin $d/stdout >&2
    cmp $f/empty.bin $d/stderr >&2
    cmp /dev/null $d/host.out >&2
    echo $name $s $status $(test -s $d/host.err && echo diagnostic || echo empty) $diagnostic
  done <$f/exits.tsv
  while IFS=$'\t' read -r name input script expected stdout stderr status diagnostic; do
    d=$out/$name
    mkdir -p $d
    s=0
    $host --wasi --stdin-file $f/$input --stdout-file $d/stdout --stderr-file $d/stderr --control-file $d/control \
      session $out/callable.wasm <$f/$script >$d/host.out 2>$d/host.err || s=$?
    cmp $f/$expected $d/control >&2
    cmp $f/$stdout $d/stdout >&2
    cmp $f/$stderr $d/stderr >&2
    cmp /dev/null $d/host.out >&2
    echo $name $s $status $(test -s $d/host.err && echo diagnostic || echo empty) $diagnostic
  done <$f/sessions.tsv
  while IFS=$'\t' read -r name module status result stdout; do
    d=$out/$name
    mkdir -p $d
    s=0
    $host --wasi --stdin-file $f/empty.bin --stdout-file $d/stdout --stderr-file $d/stderr --control-file $d/control \
      run $out/$module.wasm </dev/null >$d/host.out 2>$d/host.err || s=$?
    echo wasi-exit $result | cmp - $d/control >&2
    cmp $f/$stdout $d/stdout >&2
    cmp $f/empty.bin $d/stderr >&2
    cmp /dev/null $d/host.out >&2
    echo $name $s $status $(test -s $d/host.err && echo diagnostic || echo empty) empty
  done <$f/commands.tsv
} | awk '$2 != $3 || $4 != $5' | diff /dev/null -
