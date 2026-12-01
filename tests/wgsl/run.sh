#!/usr/bin/env bash
# The WGSL kernels that tests/wgsl/emit.sh writes, on the Vulkan drivers of SwiftShader and
# llvmpipe, through build/tools/leanexe-webgpu-host.  On each driver, each case of
# build/wgsl/cases.txt must give its words.
# Needs Chromium's SwiftShader and Mesa's lavapipe.
set -euo pipefail
out=build/wgsl
for driver in /usr/lib/chromium/vk_swiftshader_icd.json /usr/share/vulkan/icd.d/lvp_icd.json; do
  while IFS='|' read -r kernel groups output inputs _; do
    got=$(VK_ICD_FILENAMES=$driver build/tools/leanexe-webgpu-host run $out/$kernel.wgsl main $groups $output $inputs \
      </dev/null)
    echo "$kernel|$groups|$output|$inputs|$got"
  done <$out/cases.txt | diff $out/cases.txt -
done
