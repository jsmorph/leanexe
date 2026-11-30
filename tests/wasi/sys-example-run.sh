#!/usr/bin/env bash
# The flat call examples of Verified/Examples/WasiSys*.lean in the Wasmtime host, after
# tests/wasi/SysWitness.lean, which applies the total theorem of WasiSys to a witness host, and the
# native runs of tests/wasi/SysExample.lean, SysRecords.lean, and SysNested.lean.  tools/Emit.lean
# writes each example's module, which wasm-tools validates.  The results must be those of
# tests/wasi/sys-example.expected.  WasiSys, with no argument, one, four, and one of 4,096 bytes,
# writes the arguments, each followed by a zero byte, their count and size, a realtime reading
# within a day of the clock, a monotonic reading below 10^17, and 16 random bytes, of which four
# runs give at least two values at each position.  WasiSysInputs, WasiSysRecords, WasiSysNested,
# and WasiSysPrestat run with a fresh preopened directory, which they leave empty.  WasiSysRecords
# writes 34 words, among them the prestat tag and name length, the directory's file type, the
# created file's file type, append flag, and size 2^32 + 5, and its filestat twice, through the
# descriptor and through the path, which must agree.  WasiSysEnviron writes the count and size of
# the environment and its variables, WasiSysNested what fd_pread and fd_read read and its two poll
# events, as Wasmtime 44 reports nbytes 1 for the read event of a file, and WasiSysPrestat the
# directory's name, which fd_prestat_dir_name gives as ".", after copying it through a file.
# Needs wasm-tools and the Wasmtime host.
set -euo pipefail
out=build/wasi/sys-example
host=build/tools/leanexe-wasmtime-host
rm -rf build/wasi/sys-example
mkdir -p $out/inputs $out/records $out/nested $out/prestat
lake env lean -j1 tests/wasi/SysWitness.lean
lake env lean -j1 --run tests/wasi/SysExample.lean
lake env lean -j1 --run tests/wasi/SysRecords.lean
lake env lean -j1 --run tests/wasi/SysNested.lean
for m in WasiSys:sys WasiSysInputs:inputs WasiSysRecords:records WasiSysEnviron:environ WasiSysNested:nested \
    WasiSysPrestat:prestat; do
  lake env lean -j1 --run tools/Emit.lean Verified.Examples.${m%:*} Verified.Examples.${m%:*}.command.module \
    $out/${m#*:}.wasm
  wasm-tools validate $out/${m#*:}.wasm
done
long=$(head -c 4096 /dev/zero | tr '\0' x)
now=$(date +%s)
$host --stdout-file $out/none.out --control-file $out/none.control run $out/sys.wasm </dev/null
for r in 1 2 3 4; do
  $host --arg prog --stdout-file $out/one-$r.out --control-file $out/one-$r.control run $out/sys.wasm </dev/null
done
$host --arg prog --arg a --arg "b c" --arg "" --stdout-file $out/four.out --control-file $out/four.control \
  run $out/sys.wasm </dev/null
$host --arg prog --arg $long --stdout-file $out/long.out --control-file $out/long.control run $out/sys.wasm </dev/null
printf '' >$out/none.args
printf 'prog\0' >$out/one.args
printf 'prog\0a\0b c\0\0' >$out/four.args
printf 'prog\0%s\0' $long >$out/long.args
for x in inputs records nested prestat; do
  $host --dir $out/$x --stdout-file $out/$x.out --control-file $out/$x.control run $out/$x.wasm </dev/null
done
$host --env A=1 --env "B=two words" --stdout-file $out/environ-two.out --control-file $out/environ-two.control \
  run $out/environ.wasm </dev/null
$host --stdout-file $out/environ-none.out --control-file $out/environ-none.control run $out/environ.wasm </dev/null
{
  for name in none one-1 one-2 one-3 one-4 four long; do
    n=$(stat -c %s $out/${name%-*}.args)
    head -c $n $out/$name.out | cmp - $out/${name%-*}.args >&2
    read -r count size wall mono < <(od -An -tu8 -w32 -j $n -N 32 $out/$name.out)
    echo $name $(cat $out/$name.control) $count $size $(($(stat -c %s $out/$name.out) - n)) \
      $((wall / 1000000000 - now < 86400 && now - wall / 1000000000 < 86400 && mono < 100000000000000000))
  done
  for r in 1 2 3 4; do od -An -tu1 -v -j 37 -N 16 $out/one-$r.out; done |
    awk '{ for (i = 1; i <= NF; i++) v[i] = v[i] " " $i }
      END { for (i = 1; i <= 16; i++) { split(v[i], a); if (a[1] == a[2] && a[2] == a[3] && a[3] == a[4]) print "random byte", i, "repeated" } }'
  for x in inputs records nested prestat; do
    echo $x $(cat $out/$x.control) $(ls -A $out/$x)
  done
  echo records $(stat -c %s $out/records.out) $(od -An -tu8 -v -w8 $out/records.out | sed -n '1p;2p;3p;9p;15p;16p;21p;23p')
  cmp <(tail -c +145 $out/records.out | head -c 64) <(tail -c +209 $out/records.out) >&2
  printf '\2\0\0\0\0\0\0\0\20\0\0\0\0\0\0\0A=1\0B=two words\0' | cmp - $out/environ-two.out >&2
  head -c 16 /dev/zero | cmp - $out/environ-none.out >&2
  echo environ $(cat $out/environ-two.control) $(cat $out/environ-none.control)
  { printf abcdefXYXY; for v in 1 1 0 0 0 0 1 1 0 1 1 0; do printf "\\$v\0\0\0\0\0\0\0"; done; } | cmp - $out/nested.out >&2
  printf . | cmp - $out/prestat.out >&2
} | diff tests/wasi/sys-example.expected -
