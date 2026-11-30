#!/usr/bin/env bash
# The WASI examples of call depth and retained resources, Verified/Examples/WasiDepth.lean and
# WasiRetain.lean, in the Wasmtime host.  tools/Emit.lean writes their modules, which wasm-tools
# validates.  Each case of tests/wasi/acceptance/cases.tsv calls an export, with call-stats for a
# result, and must end with the table's status and give as its control record the result and the
# allocation counters, or error, or trap, and the table's standard output.  The host's standard
# error must hold a diagnostic of unreachable for a trap, a diagnostic for an error, and nothing
# otherwise.  The session of tests/wasi/return-session must give its control record and standard
# output.  The guest's standard error and the host's standard output must stay empty.
# Needs wasm-tools and the Wasmtime host.
set -euo pipefail
f=tests/wasi/acceptance
r=tests/wasi/return-session
out=build/wasi/acceptance
host=build/tools/leanexe-wasmtime-host
mkdir -p $out/session
lake env lean -j1 --run tools/Emit.lean Verified.Examples.WasiDepth Verified.Examples.WasiDepth.compiled.module \
  $out/depth.wasm
lake env lean -j1 --run tools/Emit.lean Verified.Examples.WasiRetain Verified.Examples.WasiRetain.compiled.module \
  $out/retain.wasm
wasm-tools validate $out/depth.wasm
wasm-tools validate $out/retain.wasm
{
  while IFS=$'\t' read -r name module export argument kind input result allocations releases stdout status; do
    d=$out/$name
    mkdir -p $d
    op=call-stats
    want=empty
    case $result in
      error) op=call; want=diagnostic; echo error >$d/expected ;;
      trap) op=call; want=unreachable; echo trap >$d/expected ;;
      *) printf '%s\nstats %s %s\n' "$([ $result = _ ] || echo $result)" $allocations $releases >$d/expected ;;
    esac
    s=0
    $host --wasi --stdin-file $f/$input --stdout-file $d/stdout --stderr-file $d/stderr --control-file $d/control \
      $op $out/$module.wasm $export $kind $([ $argument = _ ] || echo i64:$argument) \
      </dev/null >$d/host.out 2>$d/host.err || s=$?
    cmp $d/expected $d/control >&2
    cmp $f/$stdout $d/stdout >&2
    cmp /dev/null $d/stderr >&2
    cmp /dev/null $d/host.out >&2
    got=empty
    [ ! -s $d/host.err ] || got=diagnostic
    grep -q unreachable $d/host.err && got=unreachable
    echo $name $s $status $got $want
  done <$f/cases.tsv
  d=$out/session
  s=0
  $host --wasi --stdin-file $r/input.bin --stdout-file $d/stdout --stderr-file $d/stderr --control-file $d/control \
    session $out/retain.wasm <$r/session.txt >$d/host.out 2>$d/host.err || s=$?
  for x in control.txt:control stdout.bin:stdout empty.bin:stderr empty.bin:host.out empty.bin:host.err; do
    cmp $r/${x%:*} $d/${x#*:} >&2
  done
  echo session $s 0 empty empty
} | awk '$2 != $3 || $4 != $5' | diff /dev/null -
