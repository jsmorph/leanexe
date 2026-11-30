#!/usr/bin/env bash
# Sessions of gpt.wasm in the Wasmtime host.  Each session of tests/gpt/sessions but growth.txt
# calls one function that takes arrays and releases the result and the inputs; growth.txt appends a
# block of 1,000 words to a cache 256 times.  Every session must free each block it allocates, and
# the growth session's memory must stay below eight times its final cache of 2,048,008 bytes plus
# 1 MiB.  Needs build/tools/leanexe-wasmtime-host and build/verified/gpt.wasm.
set -euo pipefail
for f in tests/gpt/sessions/*.txt; do
  build/tools/leanexe-wasmtime-host session build/verified/gpt.wasm <$f |
    awk -v f=$f '/^memory-size/ && $2 > 17432640 || /^stats/ && $2 != $3 { print f ": " $0 }'
done | diff /dev/null -
