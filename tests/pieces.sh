#!/usr/bin/env bash
# Writes FILE to standard output in pieces of 1, 3, 5, and 7 bytes and then the rest, each after a
# pause of 0.2 seconds, so that a reader receives it in several reads.
# Usage: tests/pieces.sh FILE
set -eu
for piece in 0:1 1:3 4:5 9:7; do
  sleep 0.2
  dd if=$1 bs=1 skip=${piece%:*} count=${piece#*:} status=none
done
sleep 0.2
tail -c +17 $1
