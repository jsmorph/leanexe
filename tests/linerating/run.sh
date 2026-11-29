#!/usr/bin/env bash
# The checks of the line rating module that tests/verified/run.sh emits: its cases against the
# Python mirror, the commands of the demo's README, the README's figure drawn again and compared
# with the committed file, and the console's tests under Node.
# Usage: tests/linerating/run.sh [WORK]
# WORK receives the figure, build/linerating unless given.
set -euo pipefail
cd "$(dirname "$0")/../.."
work=${1:-build/linerating}
lr() { uv run "tests/linerating/$1" "${@:2}"; }

lr linerating.py cases --random 500
lr linerating.py rate --conductor 60 --ambient 35 40 --wind 0.61 --irradiance 1000
lr linerating.py short --conductor 60 --ambient 35 40 --wind 0.61 --irradiance 1000 --current 1300
lr linerating.py check --bus 300 600 --bus -500 -200 --bus -300 0 --rating 1307 --rating 1307 \
  --rating 778 --rating 778 --rating 778 --kv 230
lr linerating.py check --grid wscc --bus 360 380 --bus 265 285 --bus 0 0 --bus -336.6 -323.4 \
  --bus -244.8 -235.2 --bus 0 0 --bus -280.5 -269.5 --bus 0 0 --rating 833 --rating 833 \
  --rating 833 --rating 833 --rating 833 --rating 833 --kv 138 --limit 237.5 --limit 427.5 \
  --limit 308.75
lr linerating.py assess --conductor 20 --ambient 0 5 --wind 3 --irradiance 300 --bus 360 380 \
  --bus 265 285 --bus 0 0 --bus -336.6 -323.4 --bus -244.8 -235.2 --bus 0 0 \
  --bus -280.5 -269.5 --bus 0 0
lr ieee738.py example
lr ieee738.py table
lr ieee738.py network
lr ieee738.py test
lr ieee738.py rate 3 0 33315 30815 31315 61 1000 0 3600 4
lr ieee738.py short 3 0 33315 30815 31315 61 1000 0 3600 4 1300
lr ieee738.py check 1 300000 600000 -500000 -200000 -300000 0 279714 279714 279714 279714 279714

mkdir -p "$work"
lr figure.py "$work/rating.svg"
cmp "$work/rating.svg" Demos/LineRating/rating.svg
node --test --test-reporter=spec tests/linerating/console/*.test.mjs
