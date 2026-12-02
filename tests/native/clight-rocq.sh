#!/usr/bin/env bash
# The Rocq evaluator of rocq/ClightEval.v, sound for CompCert's big-step semantics of Clight,
# against the Lean copy of Clight on the programs that tests/native/clight.sh left in DIR.
# clightgen prints each program as Clight in Coq, and coqc checks by vm_compute, 25 programs a
# file, that rocq/ClightPrint.v prints the lines of each program's .expected file.  A program whose
# expected output is FUEL is skipped.  TREE is a CompCert 3.18 tree with built proofs, configured
# for the target of the programs.
# Usage: tests/native/clight-rocq.sh DIR TREE.  Needs coqc.
set -euo pipefail
dir=$1
tree=$(cd $2 && pwd)
work=build/native/clight-rocq
rm -rf build/native/clight-rocq
mkdir -p $work/src
flags=$(tr '\n' ' ' <$tree/_CoqProject | sed -E "s#-R ([^ ]+)#-R $tree/\1#g")
cp rocq/ClightEval.v rocq/ClightPrint.v $work/
(cd $work && coqc $flags -Q . "" ClightEval.v && coqc $flags -Q . "" ClightPrint.v)
n=0
for c in $dir/t*.c $dir/nan*.c $dir/v*.c $dir/w*.c; do
  name=$(basename $c .c)
  [ "$(cat $dir/$name.expected)" != FUEL ] || continue
  cp $c $work/src/
  (cd $work/src && $tree/clightgen $name.c)
  case $name in v* | w*) output=trace_output ;; *) output=test_output ;; esac
  batch=$work/batch$((n / 25)).v
  [ $((n % 25)) != 0 ] || printf '%s\n' 'From Coq Require Import String List ZArith.' \
    'From compcert Require Import Coqlib Integers Floats AST Ctypes Cop Clight Clightdefs.' \
    'Require ClightPrint.' >$batch
  {
    echo "Module $name."
    grep -v '^From \|^Require ' $work/src/$name.v
    echo "End $name."
    echo "Lemma ${name}_agrees : ClightPrint.$output $name.prog ="
    awk '{ gsub(/"/, "\"\""); printf "  \"%s\"%%string ::\n", $0 } END { print "  nil." }' $dir/$name.expected
    echo "Proof. vm_compute. reflexivity. Qed."
  } >>$batch
  n=$((n + 1))
done
for b in $work/batch*.v; do
  (cd $work && coqc $flags -Q . "" ${b##*/})
done
