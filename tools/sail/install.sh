#!/bin/sh
# Installs Sail 0.20.3, with its Lean back end, in the opam switch sail-0.20.3 of the user's opam
# root, which opam init creates when it does not exist.
# Needs opam and the Debian packages build-essential, libgmp-dev, z3, and pkg-config.
set -eu
export OPAMYES=1
[ -d ${OPAMROOT:-~/.opam} ] || opam init --bare --no-setup
opam switch create sail-0.20.3 ocaml-base-compiler.5.4.1
opam install --switch sail-0.20.3 sail.0.20.3
