#!/usr/bin/env bash
# The flat WASI calls.  tools/wasi-calls.py checks the call descriptions of LeanExe/Wasi and
# Verified/Wasi and the frame tests of tests/wasi/sys against the witx of tests/wasi/witx, those of
# WebAssembly/WASI commit fae981bae14809d91f9bc2d63852d461f331d161, and tests/wasi/witx-lowering.py
# compares the call table with its own lowering of the witx.  Each seeded fault of the table below,
# an edit of a file in a copy of the tree, must make the check that it names fail.  In the Wasmtime
# host, the frame test must exit with 0 with no argument, one, four, and one of 4,096 bytes, and
# the frame test of every flat call with a fresh preopened directory.  Each frame test of
# wasi-calls.py --frame-faults must give the status that the generator predicts, with an alignment
# trap for 1.  Each module of the rejection sweep of the enum and flags parameters that
# wasi-calls.py --reject-sweep writes must end with a conversion trap or an exit as the sweep's list
# says, in a directory of its own, and the list must hold both outcomes.  tests/wasi/SysSweep.lean
# checks that list and must reject it with one expectation flipped.
# A clock outside the clock enum must end with 1 and Wasmtime's enum trap.
# Needs uv, wasm-tools, and the Wasmtime host.
set -euo pipefail
root=$PWD
out=build/wasi/sys
copy=$out/copy
host=build/tools/leanexe-wasmtime-host
frame="--arg prog --arg a --env LEANEXE_FRAME=1"
rm -rf build/wasi/sys
mkdir -p $copy/LeanExe $copy/Verified $copy/tests/wasi $out/dir $out/faults $out/sweep
uv run tools/wasi-calls.py
uv run tests/wasi/witx-lowering.py
cp -R LeanExe/Wasi $copy/LeanExe/
cp -R Verified/Wasi $copy/Verified/
cp -R tests/wasi/sys tests/wasi/witx $copy/tests/wasi/
(cd $copy && uv run $root/tools/wasi-calls.py)
while IFS='|' read -r check file edit; do
  sed -i "$edit" $copy/$file
  s=0
  case $check in
    generator) (cd $copy && uv run $root/tools/wasi-calls.py) ;;
    lowering) uv run tests/wasi/witx-lowering.py tests/wasi/witx $copy/$file ;;
  esac >$out/fault.log 2>&1 || s=$?
  cp $file $copy/$file
  echo "$s $check $file $edit"
done <<'EOF' | awk '$1 == 0' | diff /dev/null -
generator|LeanExe/Wasi/CallTable.lean|0,/\.enum32 4/s//.enum32 5/
generator|LeanExe/Wasi/SysCalls.lean|0,/reply\.field 0 16 8/s//reply.field 0 12 8/
generator|tests/wasi/sys/frame-all.wat|0,/(i32\.const 0xA5)/s//(i32.const 0xA4)/
generator|LeanExe/Wasi/Sys.lean|$a def strayClose : Call := { name := "fd_close", params := [.word64] }
lowering|LeanExe/Wasi/CallTable.lean|0,/(2, 2), (8, 8), (16, 8)/s//(2, 2), (8, 8), (12, 8)/
lowering|LeanExe/Wasi/CallTable.lean|s/reporter := some "args_sizes_get"/reporter := some "environ_sizes_get"/
lowering|LeanExe/Wasi/CallTable.lean|0,/\.iovec false, \.result32/s//.iovec true, .result32/
lowering|LeanExe/Wasi/CallTable.lean|0,/⟨16, 4, \.handle⟩/s//⟨16, 4, .word⟩/
EOF
for m in frame frame-all clock-invalid; do
  wasm-tools parse tests/wasi/sys/$m.wat -o $out/$m.wasm
  wasm-tools validate $out/$m.wasm
done
$host run $out/frame.wasm </dev/null
$host --arg prog run $out/frame.wasm </dev/null
$host --arg prog --arg a --arg "b c" --arg "" run $out/frame.wasm </dev/null
$host --arg prog --arg $(head -c 4096 /dev/zero | tr '\0' x) run $out/frame.wasm </dev/null
$host --dir $out/dir $frame run $out/frame-all.wasm </dev/null
uv run tools/wasi-calls.py --frame-faults $out/faults >$out/faults.txt
[ -s $out/faults.txt ]
uv run tools/wasi-calls.py --reject-sweep $out/sweep >$out/sweep.txt
awk '{ k[$2] } END { exit !("trap" in k && "errno" in k) }' $out/sweep.txt
mkdir $out/sweep-dir
lake env lean -j1 --run tests/wasi/SysSweep.lean $out/sweep.txt
sed '1s/ errno / trap /;t;1s/ trap / errno /' $out/sweep.txt >$out/sweep-flipped.txt
{
  lake env lean -j1 --run tests/wasi/SysSweep.lean $out/sweep-flipped.txt >$out/sweep-flipped.log 2>&1 &&
    echo "SysSweep.lean accepts the sweep with an expectation flipped"
  while read -r name expected; do
    wasm-tools parse $out/faults/$name.wat -o $out/faults/$name.wasm
    mkdir $out/faults/$name.dir
    s=0
    $host --dir $out/faults/$name.dir $frame run $out/faults/$name.wasm </dev/null 2>$out/faults/$name.err || s=$?
    [ $s = $expected ] || echo "frame fault $name: status $s where $expected is due"
    [ $expected != 1 ] || grep -q 'Pointer not aligned' $out/faults/$name.err || echo "frame fault $name: no alignment trap"
  done <$out/faults.txt
  while read -r name expected _; do
    wasm-tools parse $out/sweep/$name.wat -o $out/sweep/$name.wasm
    $host --dir $out/sweep-dir --stdout-file $out/sweep/$name.stdout --control-file $out/sweep/$name.control \
      run $out/sweep/$name.wasm </dev/null 2>$out/sweep/$name.err || true
    if [ $expected = trap ]; then
      grep -q 'at convert' $out/sweep/$name.err || echo "sweep $name: no conversion trap"
    else
      grep -q '^wasi-exit ' $out/sweep/$name.control || echo "sweep $name: no exit"
    fi
  done <$out/sweep.txt
  s=0
  $host run $out/clock-invalid.wasm </dev/null 2>$out/clock-invalid.err || s=$?
  [ $s = 1 ] || echo "invalid clock: status $s"
  grep -q 'Invalid enum value Clockid' $out/clock-invalid.err || echo "invalid clock: no enum trap"
} | diff /dev/null -
