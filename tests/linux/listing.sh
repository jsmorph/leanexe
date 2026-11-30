#!/usr/bin/env bash
# Prints each entry of the directory DIR with its kind, size, link target, and mode, and the MD5 of
# each file, so that diff compares two directories.
# Usage: tests/linux/listing.sh DIR
set -euo pipefail
cd $1
find . -printf '%p %y %s %l %m\n' | LC_ALL=C sort
find . -type f -print0 | LC_ALL=C sort -z | xargs -0 -r md5sum
