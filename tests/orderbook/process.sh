#!/usr/bin/env bash
# The order book's WASI process.  orderbook-process runs it through a scripted host.  The native
# executable and the module in the Wasmtime host then run, through tests/wasi/streams.sh, the
# streams of tests/orderbook/run.sh and ends of input that stop after whole words or inside a
# word: each must write the event words that orderbook-compare computes and exit with status 0, or
# 28 when the input ends inside a word.  The events must equal the Python reference's, and each
# record's events must come before the next record is read.  Run after tests/orderbook/run.sh.
# Needs uv, wasm-tools, and build/tools/leanexe-wasmtime-host.
set -euo pipefail
c=build/orderbook-process
compare=.lake/build/bin/orderbook-compare
native=.lake/build/bin/orderbook-native
wasm=$c/process.wasm
sample=build/orderbook/lean/sample-01.bin
words=build/orderbook/lean/sample-02.bin
mkdir -p $c
lake env lean -j1 --run tools/Emit.lean Demos.OrderBook.ProcessModule Demos.OrderBook.Process.module $wasm
wasm-tools validate $wasm
.lake/build/bin/orderbook-process
: >$c/cases.tsv
while read -r dir file next; do
  name=$dir-${file%.bin}
  cp build/orderbook/$dir/$file $c/$name.input
  $compare events $c/$name.input $c/$name.expected
  printf '%s\t0\n' $name >>$c/cases.tsv
  if [ $next = 1 ]; then
    cp build/orderbook/results/$name.python $c/$name.python
  else
    uv run tests/orderbook/reference.py $c/$name.input >$c/$name.python
  fi
  uv run tests/orderbook/event_lines.py $c/$name.expected >$c/$name.events
  sed -n '/^event/p' $c/$name.python | cmp - $c/$name.events
done <build/orderbook/list.txt
: >$c/end.input
: >$c/end.expected
printf 'end\t0\n' >>$c/cases.tsv
for k in 1 2 3 4 5 6; do
  { cat $sample; head -c $((8 * k)) $words; } >$c/words-$k.input
  $compare events $c/words-$k.input $c/words-$k.expected
  printf 'words-%s\t0\n' $k >>$c/cases.tsv
done
for t in 1 2 3 4 5 6 7; do
  head -c $t $words >$c/bytes-$t.input
  : >$c/bytes-$t.expected
  { cat $sample; head -c $t $words; } >$c/sample-bytes-$t.input
  $compare events $sample $c/sample-bytes-$t.expected
  { cat $c/words-3.input; head -c $t $words; } >$c/words-bytes-$t.input
  cp $c/words-3.expected $c/words-bytes-$t.expected
  printf '%s\t28\n' bytes-$t sample-bytes-$t words-bytes-$t >>$c/cases.tsv
done
cp $sample $c/write.input
tests/wasi/streams.sh $native $wasm $c
uv run tests/orderbook/interactive.py $native build/tools/leanexe-wasmtime-host $wasm
