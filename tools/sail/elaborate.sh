#!/bin/sh
# Usage: elaborate.sh REPO_COPY LEAN_SAIL PROJECT LIB [TARGET]
# Elaborates the Lean output of Sail's back end with the toolchain and packages of REPO_COPY, a
# scratch copy of this repository whose .lake/packages are built.  Copies lean-sail's sources
# (LEAN_SAIL) and the generated Lake project's sources (PROJECT, root module LIB) to
# REPO_COPY/tmp/sail, edits the latter with fix-output.py, appends a lean_lib for each to
# REPO_COPY's lakefile, and builds TARGET (default LIB).  The appended libraries change only the
# copy's lakefile.
set -eu
dest=$1/tmp/sail
mkdir -p $dest/lean-sail $dest/$4
cp -R $2/Sail.lean $2/Sail $dest/lean-sail/
cp -R $3/$4.lean $3/$4 $dest/$4/
uv run $(dirname $0)/fix-output.py $dest/$4 $4
grep -q '^lean_lib Sail where' $1/lakefile.lean ||
  printf '\nlean_lib Sail where\n  srcDir := "tmp/sail/lean-sail"\n' >>$1/lakefile.lean
grep -q "^lean_lib $4 where" $1/lakefile.lean ||
  printf '\nlean_lib %s where\n  srcDir := "tmp/sail/%s"\n  moreLeanArgs := #["--tstack=400000"]\n' $4 $4 >>$1/lakefile.lean
cd $1
lake build ${5:-$4}
