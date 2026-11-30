#!/usr/bin/env bash
# WGSL kernels on the Vulkan drivers of SwiftShader and llvmpipe, through
# build/tools/leanexe-webgpu-host.  tools/EmitWgsl.lean writes the text of each kernel below to
# build/wgsl/NAME.wgsl, where tests/web/serve.py also serves it to the browser pages.  The case
# programs below write each case, KERNEL|GROUPS|OUTPUT|INPUTS|EXPECTED, with the output words that
# native Lean computes, to build/wgsl/cases.txt.  On each driver, each case's run must give those
# words.
# Needs Chromium's SwiftShader and Mesa's lavapipe.
set -euo pipefail
out=build/wgsl
mkdir -p $out
while read -r module constant name; do
  lake env lean -j1 --run tools/EmitWgsl.lean $module $constant $out/$name.wgsl </dev/null
done <<'EOF'
Examples.Binary32.Compiled Examples.Binary32.verifiedScale32Kernel scale
Examples.Binary32.Compiled Examples.Binary32.verifiedAxpyArray32Kernel axpyArray
Examples.Binary32.Compiled Examples.Binary32.verifiedMatVec32Kernel matVec
Examples.Binary32.Compiled Examples.Binary32.verifiedCondMix32Kernel condMix
Examples.Binary32.Compiled Examples.Binary32.verifiedScale32Kernel verifiedScale32
Examples.Binary32.Compiled Examples.Binary32.verifiedAxpyArray32Kernel verifiedAxpyArray32
Examples.Binary32.Compiled Examples.Binary32.verifiedMatVec32Kernel verifiedMatVec32
Examples.Binary32.Compiled Examples.Binary32.verifiedCondMix32Kernel verifiedCondMix32
Verified.Examples.Wgsl Verified.Examples.Wgsl.verifiedScaleKernel verifiedScale
Verified.Examples.Wgsl Verified.Examples.Wgsl.verifiedBranchKernel verifiedBranch
Verified.Examples.Wgsl Verified.Examples.Wgsl.verifiedFlagsKernel verifiedFlags
Verified.Examples.Wgsl Verified.Examples.Wgsl.verifiedWordsKernel verifiedWords
Verified.Examples.Wgsl Verified.Examples.Wgsl.verifiedRootsKernel verifiedRoots
Demos.Gpt32.Verified Demos.Gpt32.Verified.expKernel exp
Demos.Gpt32.Verified Demos.Gpt32.Verified.embedKernel embed
Demos.Gpt32.Verified Demos.Gpt32.Verified.layerNormKernel layerNorm
Demos.Gpt32.Verified Demos.Gpt32.Verified.linearKernel linear
Demos.Gpt32.Verified Demos.Gpt32.Verified.appendKernel append
Demos.Gpt32.Verified Demos.Gpt32.Verified.scoresKernel scores
Demos.Gpt32.Verified Demos.Gpt32.Verified.headMaxKernel headMax
Demos.Gpt32.Verified Demos.Gpt32.Verified.headSumKernel headSum
Demos.Gpt32.Verified Demos.Gpt32.Verified.probsKernel probs
Demos.Gpt32.Verified Demos.Gpt32.Verified.mixKernel mix
Demos.Gpt32.Verified Demos.Gpt32.Verified.addKernel add
Demos.Gpt32.Verified Demos.Gpt32.Verified.geluKernel gelu
Demos.Gpt32.Verified Demos.Gpt32.Verified.logitsKernel logits
EOF
for c in tests/wgsl/Cases.lean Demos/Gpt32/VerifiedGpuCasesMain.lean Verified/Examples/WgslCasesMain.lean; do
  lake env lean -j1 --run $c </dev/null
done >$out/cases.txt 2>$out/cases.err
for driver in /usr/lib/chromium/vk_swiftshader_icd.json /usr/share/vulkan/icd.d/lvp_icd.json; do
  while IFS='|' read -r kernel groups output inputs _; do
    echo "$kernel|$groups|$output|$inputs|$(VK_ICD_FILENAMES=$driver build/tools/leanexe-webgpu-host run \
      $out/$kernel.wgsl main $groups $output $inputs </dev/null)"
  done <$out/cases.txt | diff $out/cases.txt -
done
