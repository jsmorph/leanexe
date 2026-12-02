#!/usr/bin/env bash
# Regenerates Sail's Lean translation of the floating-point slice from pinned inputs and checks
# the proofs of F7/ against it.  SAIL_ARM is sail-arm at commit 7d0581642, LEAN_SAIL lean-sail at
# tag v6, REPO_COPY a scratch copy of this repository whose .lake/packages are built, and WORK a
# directory that must not exist.
#
# The script copies the model files that translate.sh reads and lean-sail's sources into WORK,
# applies lean-sail-v6.diff, translates the slice with the options of the real-number
# translation, and compares the SHA-256 hashes of the inputs, of the generated files, and of the
# files that fix-output.py edits with check.sha256; with --record it writes check.sha256 instead.
# It then elaborates the translation and F7/ in REPO_COPY (elaborate.sh appends the libraries to
# REPO_COPY's lakefile), first with undefined_real returning an opaque constant, which the kernel
# cannot unfold, and then as generated, and after each requires every theorem that Axioms.lean
# names to depend on propext, Classical.choice, and Quot.sound at most.
# Usage: tools/sail/check.sh [--record] SAIL_ARM LEAN_SAIL REPO_COPY WORK
# Needs Sail 0.20.3 in the opam switch sail-0.20.3, z3, which Sail calls, patch, and uv.
set -euo pipefail
record=
[ $1 != --record ] || { record=1; shift; }
here=$(realpath $(dirname $0))
repo=$(realpath $3) work=$(realpath -m $4)
model=$work/arm-v9.4-a
mkdir $work
mkdir -p $model/src $work/lean-sail
for f in prelude decode_start builtins v8_base stubs interrupts interface devices impdefs mem decode_end fetch \
    termination_measures; do
  cp $1/arm-v9.4-a/src/$f.sail $model/src/
done
cp -R $2/Sail.lean $2/Sail $work/lean-sail/
patch -s -d $work/lean-sail -p1 <$here/lean-sail-v6.diff
opam exec --switch sail-0.20.3 -- $here/translate.sh $model $work/out armv9fp $here/fp-slice.isail \
  --lean-real-numbers --lean-noncomputable --lean-single-file
$here/elaborate.sh $repo $work/lean-sail $work/out/armv9fp Armv9fp Sail
while read -r dir pattern label; do
  (cd $dir && find . -type f -name "$pattern" | LC_ALL=C sort | xargs sha256sum | sed "s#  \./#  $label/#")
done >$work/hashes.txt <<EOF
$model *.sail sail-arm
$work/lean-sail *.lean lean-sail
$work/out/armv9fp * generated
$repo/tmp/sail/Armv9fp *.lean fixed
EOF
if [ $record ]; then cp $work/hashes.txt $here/check.sha256; else diff $here/check.sha256 $work/hashes.txt; fi
mkdir -p $repo/tmp/sail/f7
cp -R $here/F7 $repo/tmp/sail/f7/
grep -q '^lean_lib F7 where' $repo/lakefile.lean || cat >>$repo/lakefile.lean <<'EOF'

lean_lib F7 where
  srcDir := "tmp/sail/f7"
  globs := #[.submodules `F7]
  moreLeanArgs := #["--tstack=400000"]
EOF
real=$repo/tmp/sail/Armv9fp/Armv9fp/Real.lean
cp $real $work/Real.lean
sed -i 's/^def undefined_real (_ : Unit) : SailM real := return default$/opaque opaqueReal : real\n\ndef undefined_real (_ : Unit) : SailM real := return opaqueReal/' $real
grep -qx 'opaque opaqueReal : real' $real
cd $repo
for kind in opaque generated; do
  lake build F7
  lake env lean --tstack=400000 $here/Axioms.lean >$work/axioms-$kind.txt
  grep -vE 'depends on axioms: \[((propext|Classical\.choice|Quot\.sound)(, )?)+\]$' $work/axioms-$kind.txt && exit 1
  cp $work/Real.lean $real
done
