#!/usr/bin/env bash
# The order book's program on the sample, edge, and random command streams.  orderbook-compare
# runs each stream and fails where the program differs from Spec.run, and on each stream from an
# empty book its output must equal the Python reference's.  The streams and the results stay under
# build/orderbook for tests/orderbook/process.sh.  Needs uv and the executable orderbook-compare.
set -euo pipefail
out=build/orderbook
compare=.lake/build/bin/orderbook-compare
mkdir -p $out/random $out/results
$compare write $out/lean
uv run tests/orderbook/make_edges.py $out/edges
while read -r profile seed commands; do
  uv run tests/orderbook/streams.py --profile $profile --seed $seed --commands $commands \
    --out $out/random/$profile-$seed-$commands.bin
done <<EOF2
mixed 1 1000
mixed 2 1000
mixed 3 1000
mixed 4 10000
mixed 5 100000
edges 1 1000
edges 2 1000
edges 3 1000
edges 4 10000
edges 5 100000
truncated 1 1000
truncated 2 1000
truncated 3 1000
truncated 4 10000
truncated 5 100000
full 1 6000
full 2 6000
full 3 20000
full 4 100000
EOF2
{
  sed 's/^/lean /' $out/lean/manifest.txt
  ls $out/edges | sed 's/^/edges /; s/$/ 1/'
  ls $out/random | sed 's/^/random /; s/$/ 1/'
} >$out/list.txt
while read -r dir file next; do
  result=$out/results/$dir-${file%.bin}
  $compare stream $out/$dir/$file $next >$result.lean
  if [ $next = 1 ]; then
    uv run tests/orderbook/reference.py $out/$dir/$file >$result.python
    cmp $result.lean $result.python
  fi
done <$out/list.txt
