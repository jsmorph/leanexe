#!/usr/bin/env bash
# The Rocq files of this directory against a CompCert 3.18 tree whose proofs are built
# (docs/native-bare-metal.md).  coqc compiles Clight2Asm.v and ClightEval.v with the load paths of
# the tree's _CoqProject, and Print Assumptions of their theorems may name only the axioms and
# parameters of CompCert's transf_c_program_correct and, for Clight2Asm.v,
# ClassicalEpsilon.constructive_indefinite_description, which forward_simulation_same_safe_behavior
# of common/Behaviors.v uses.  The comparison drops the qualifiers Compopts and Events, which
# Clight2Asm.v imports.
# Usage: rocq/check.sh COMPCERT_TREE.  Needs coqc.
set -euo pipefail
tree=$(cd $1 && pwd)
work=build/rocq
mkdir -p $work
flags=$(tr '\n' ' ' <$tree/_CoqProject | sed -E "s#-R ([^ ]+)#-R $tree/\1#g")
cp rocq/Clight2Asm.v rocq/ClightEval.v $work/
printf 'Require Import Compiler.\nPrint Assumptions transf_c_program_correct.\n' >$work/Reference.v
printf 'Require ClightEval.\nPrint Assumptions ClightEval.%s.\n' exec_call_sound run_sound run_program_sound >$work/Eval.v
cd $work
coqc $flags -Q . "" Clight2Asm.v >clight2asm.out
coqc $flags -Q . "" ClightEval.v
coqc $flags -Q . "" Eval.v >eval.out
coqc $flags -Q . "" Reference.v >reference.out
for f in clight2asm eval reference; do
  grep -oE '^[A-Za-z][A-Za-z0-9_.]*( :|$)' $f.out | sed 's/ :$//; s/^Compopts\.//; s/^Events\.//' | sort -u >$f.names
done
comm -23 clight2asm.names reference.names | diff <(echo ClassicalEpsilon.constructive_indefinite_description) -
comm -23 eval.names reference.names | diff /dev/null -
