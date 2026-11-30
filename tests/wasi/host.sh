#!/usr/bin/env bash
# The Wasmtime host's command line, build/tools/leanexe-wasmtime-host, on the modules of
# tests/wasi/host, written in WAT and validated by wasm-tools, and on build/wasi/bytes.wasm, which
# make wasi-bytes writes.  Each line NAME STATUS CONTROL STDOUT STDERR HOSTOUT DIAGNOSTIC INPUT ARGS
# of tests/wasi/host/cases.txt runs the host with ARGS, in which D/ names the case's directory and
# F/ the fixtures, and with INPUT, or nothing for -, on its standard input.  The host must end with
# STATUS, the control record and the guest's standard output and standard error must be the
# fixtures CONTROL, STDOUT, and STDERR, and the host's standard output HOSTOUT.  The host's standard
# error must be empty for DIAGNOSTIC empty, hold a diagnostic for diagnostic, name the path for
# D/PATH, and be the fixture otherwise.  A call with more arguments than the host takes, as
# argument-limits.tsv lists them, must end with 1 and the diagnostic of argument-limit.err.
# Needs wasm-tools.
set -euo pipefail
f=tests/wasi/host
out=build/wasi/host
host=build/tools/leanexe-wasmtime-host
mkdir -p $out
while read -r module; do
  wasm-tools parse $f/$module.wat -o $out/$module.wasm
  wasm-tools validate $out/$module.wasm
done <$f/modules.txt
{
  while read -r name status control stdout stderr hostout diag input args; do
    d=$out/$name
    mkdir -p $d
    : >$d/control
    : >$d/stdout
    : >$d/stderr
    args=${args//D\//$d/}
    args=${args//F\//$f/}
    diag=${diag/#D\//$d/}
    in=/dev/null
    [ $input = - ] || in=$f/$input
    s=0
    $host $args <$in >$d/host.out 2>$d/host.err || s=$?
    for x in $control:control $stdout:stdout $stderr:stderr $hostout:host.out; do
      cmp $f/${x%:*} $d/${x#*:} >&2
    done
    case $diag in
      empty | diagnostic) got=$([ -s $d/host.err ] && echo diagnostic || echo empty) ;;
      $d/*) got=$(grep -qF $diag $d/host.err && echo $diag || echo none) ;;
      *) cmp $f/$diag $d/host.err >&2; got=$diag ;;
    esac
    echo $name $s $status $got $diag
  done <$f/cases.txt
  while IFS=$'\t' read -r name count final; do
    d=$out/$name
    mkdir -p $d
    s=0
    $host call build/wasi/bytes.wasm identity bytes $(yes i64:0 | head -n $count) $([ $final = _ ] || echo $final) \
      </dev/null >$d/host.out 2>$d/host.err || s=$?
    cmp /dev/null $d/host.out >&2
    cmp $f/argument-limit.err $d/host.err >&2
    echo $name $s 1 limit limit
  done <$f/argument-limits.tsv
} | awk '$2 != $3 || $4 != $5' | diff /dev/null -
