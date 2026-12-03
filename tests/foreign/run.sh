#!/usr/bin/env bash
# The program of Verified/Examples/Foreign.lean, which calls the C library's toupper through the
# bridge that verified_compile writes.  The script writes the module with tools/Emit.lean, the C
# text of its translation, its bridge, and a bridge of a wrong binding with tests/foreign/Emit.lean,
# which also checks the cases of tests/foreign/cases.txt in Talos.  It compiles the native
# executable and the bridge's shared library, requires the C compiler to reject the wrong bridge,
# and runs each case as a native executable and under the Wasmtime host.  A case of `trap` must end
# the native executable with status 2 and lx_status 4, and the Wasmtime host, which reports a trap
# of a host function as an error, with status 1 and the bridge's message.  Usage:
# tests/foreign/run.sh, from the repository root, after make build.
set -eu
dir=build/foreign
cases=tests/foreign/cases.txt
host=build/tools/leanexe-wasmtime-host
cc=${CC:-cc}
mkdir -p $dir
lake env lean --run tools/Emit.lean Verified.Examples.Foreign Verified.Examples.Foreign.compiled.module \
  $dir/classify.wasm
lake env lean --run tests/foreign/Emit.lean $cases $dir
$cc -std=c11 -O2 -fno-builtin -c $dir/program.c -o $dir/program.o
$cc -std=c11 -O2 -Wall -Wextra -Werror -DLX_NATIVE -Ihosts/foreign $dir/program.o $dir/bridge.c \
  tests/foreign/native.c -o $dir/native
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
  native_status=0
  native=$($dir/native $arg) || native_status=$?
  wasm_status=0
  wasm=$($host --foreign $dir/bridge.so call $dir/classify.wasm classify i64 i64:$arg \
    2>$dir/host.err) || wasm_status=$?
  if [ "$expected" = trap ]; then
    if [ $native_status != 2 ] || [ "$native" != "trap 4" ] || [ $wasm_status != 1 ] ||
        ! grep -q 'foreign call: an argument lies outside its C type' $dir/host.err; then
      echo "fail: classify $arg: expected a trap, native status $native_status ($native), Wasmtime status $wasm_status ($wasm)" >&2
      exit 1
    fi
  elif [ $native_status != 0 ] || [ $wasm_status != 0 ] || [ "$native" != "$expected" ] ||
      [ "$wasm" != "$expected" ]; then
    echo "fail: classify $arg: expected $expected, native $native (status $native_status), Wasmtime $wasm (status $wasm_status)" >&2
    exit 1
  fi
  count=$((count + 1))
done <$cases
echo "native and Wasmtime: $count cases"
