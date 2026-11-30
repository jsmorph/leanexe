#!/usr/bin/env bash
# PTX kernels on an NVIDIA GPU through build/tools/leanexe-cuda-host.  tools/EmitPtx.lean writes
# the text of each kernel below to build/ptx/NAME.ptx, and ptxas compiles it with
# `-O3 --fmad=false` for the GPU's compute capability.  tests/ptx/Cases.lean writes each case,
# KERNEL|BLOCKS|OUTPUT|INPUTS|EXPECTED, with the output words that native Lean computes.  Each
# case's run must give those words from the cubin and from the PTX text, which the driver compiles.
# Needs ptxas of the CUDA toolkit in CUDA_HOME, /usr/local/cuda unless set.
set -euo pipefail
out=build/ptx
host=build/tools/leanexe-cuda-host
mkdir -p $out
arch=$($host info | sed -n 's/^compute capability \([0-9]*\)\.\([0-9]*\)$/sm_\1\2/p')
[ $arch ]
while read -r module constant name; do
  lake env lean -j1 --run tools/EmitPtx.lean $module $constant $out/$name.ptx </dev/null
  ${CUDA_HOME:-/usr/local/cuda}/bin/ptxas -arch=$arch -O3 --fmad=false $out/$name.ptx -o $out/$name.cubin
done <<'EOF'
LeanExe.PTX.AddOne LeanExe.PTX.addOne addOne
Verified.Examples.Ptx Verified.Examples.Ptx.verifiedScaleKernel verifiedScale
Verified.Examples.Ptx Verified.Examples.Ptx.verifiedBranchKernel verifiedBranch
Verified.Examples.Ptx Verified.Examples.Ptx.verifiedRootsKernel verifiedRoots
Verified.Examples.Ptx Verified.Examples.Ptx.verifiedFlagsKernel verifiedFlags
Verified.Examples.Ptx Verified.Examples.Ptx.verifiedWordsKernel verifiedWords
Examples.Binary32.CompiledPtx Examples.Binary32.ptxScale32Kernel verifiedScale32
Examples.Binary32.CompiledPtx Examples.Binary32.ptxAxpyArray32Kernel verifiedAxpyArray32
Examples.Binary32.CompiledPtx Examples.Binary32.ptxMatVec32Kernel verifiedMatVec32
Examples.Binary32.CompiledPtx Examples.Binary32.ptxCondMix32Kernel verifiedCondMix32
Demos.Gpt32.VerifiedPtx Demos.Gpt32.VerifiedPtx.expKernel exp
Demos.Gpt32.VerifiedPtx Demos.Gpt32.VerifiedPtx.embedKernel embed
Demos.Gpt32.VerifiedPtx Demos.Gpt32.VerifiedPtx.layerNormKernel layerNorm
Demos.Gpt32.VerifiedPtx Demos.Gpt32.VerifiedPtx.linearKernel linear
Demos.Gpt32.VerifiedPtx Demos.Gpt32.VerifiedPtx.appendKernel append
Demos.Gpt32.VerifiedPtx Demos.Gpt32.VerifiedPtx.scoresKernel scores
Demos.Gpt32.VerifiedPtx Demos.Gpt32.VerifiedPtx.headMaxKernel headMax
Demos.Gpt32.VerifiedPtx Demos.Gpt32.VerifiedPtx.headSumKernel headSum
Demos.Gpt32.VerifiedPtx Demos.Gpt32.VerifiedPtx.probsKernel probs
Demos.Gpt32.VerifiedPtx Demos.Gpt32.VerifiedPtx.mixKernel mix
Demos.Gpt32.VerifiedPtx Demos.Gpt32.VerifiedPtx.addKernel add
Demos.Gpt32.VerifiedPtx Demos.Gpt32.VerifiedPtx.geluKernel gelu
Demos.Gpt32.VerifiedPtx Demos.Gpt32.VerifiedPtx.logitsKernel logits
EOF
lake env lean -j1 --run tests/ptx/Cases.lean >$out/cases.txt 2>$out/cases.err </dev/null
for image in cubin ptx; do
  while IFS='|' read -r kernel blocks output inputs _; do
    got=$($host run $out/$kernel.$image main $blocks $output $inputs </dev/null)
    echo "$kernel|$blocks|$output|$inputs|$got"
  done <$out/cases.txt | diff $out/cases.txt -
done
