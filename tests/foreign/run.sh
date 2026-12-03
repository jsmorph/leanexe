#!/usr/bin/env bash
# The programs of Verified/Examples/WasiForeign.lean, which call the C library's toupper, strnlen,
# and memset through the bridge that verified_compile_wasi writes.  The script writes the modules
# with tools/Emit.lean and the bridges and the inputs of main with tests/foreign/Emit.lean,
# compiles the bridge's shared library, requires the C compiler to reject the bridge of a binding
# whose result type disagrees with ctype.h, and runs each case of tests/foreign/classify-cases.txt
# and tests/foreign/main-cases.txt as a native executable (foreign-native, Lean's interpreter of
# actions with the bridge) and under the Wasmtime host.  Usage: tests/foreign/run.sh, from the
# repository root, after make build.
set -eu
dir=build/foreign
host=build/tools/leanexe-wasmtime-host
native=.lake/build/bin/foreign-native
cc=${CC:-cc}
mkdir -p $dir
lake env lean --run tools/Emit.lean Verified.Examples.WasiForeign \
  Verified.Examples.WasiForeign.callable.module $dir/callable.wasm
lake env lean --run tools/Emit.lean Verified.Examples.WasiForeign \
  Verified.Examples.WasiForeign.command.module $dir/command.wasm
lake env lean --run tests/foreign/Emit.lean tests/foreign/main-cases.txt $dir
lake build foreign-native
$cc -std=c11 -O2 -Wall -Wextra -Werror -fPIC -shared -Wl,-z,defs -Ihosts/foreign $dir/bridge.c \
  -o $dir/bridge.so
if $cc -std=c11 -Wall -Wextra -Werror -Ihosts/foreign -c $dir/bad-bridge.c -o $dir/bad-bridge.o \
    2>$dir/bad-bridge.log; then
  echo "fail: the C compiler accepted a binding of toupper with the result type long" >&2
  exit 1
fi
grep -q toupper $dir/bad-bridge.log
echo "bridge: the C compiler rejects a binding of toupper with the result type long"
count=0
while read -r arg expected; do
  case $arg in '' | '#'*) continue ;; esac
  got_native=$($native $dir/bridge.so classify $arg)
  got_wasm=$($host --wasi --foreign $dir/bridge.so --control-file $dir/control call \
    $dir/callable.wasm classify i64 \
    i64:$arg && cat $dir/control)
  if [ "$got_native" != "$expected" ] || [ "$got_wasm" != "$expected" ]; then
    echo "fail: classify $arg: expected $expected, native $got_native, Wasmtime $got_wasm" >&2
    exit 1
  fi
  count=$((count + 1))
done <tests/foreign/classify-cases.txt
k=0
while read -r input expected; do
  case $input in '' | '#'*) continue ;; esac
  $native $dir/bridge.so main <$dir/main-$k.in >$dir/main-$k.native
  $host --foreign $dir/bridge.so --stdin-file $dir/main-$k.in --stdout-file $dir/main-$k.wasm \
    run $dir/command.wasm
  cmp $dir/main-$k.expected $dir/main-$k.native
  cmp $dir/main-$k.expected $dir/main-$k.wasm
  k=$((k + 1))
  count=$((count + 1))
done <tests/foreign/main-cases.txt
echo "native and Wasmtime: $count cases"
