#!/usr/bin/env bash
# The AArch64 back end's WASI commands as Linux executables on an AArch64 Linux host.  a64-wasi emit
# writes readall.elf (Verified/Examples/WasiReadAll.lean), environ.elf (WasiSysEnviron.lean),
# args.elf (tests/TestSupport/A64/WasiArgs.lean), clockrandom.elf (WasiClockRandom.lean), sys.elf
# (WasiSys.lean), and the executables of tests/TestSupport/A64/WasiStringEdges.lean.
# tools/Emit.lean writes the commands' modules, from which a64-wasi wasm also writes histogram.elf,
# choice.elf, and manifest.elf, the commands of Demos/RandomHistogram, Demos/RandomChoice, and
# Demos/ManifestCheck, which the demos' tests run.  The kernel checks the file modules below in the
# files' directory: each file holds the bytes that its generator gives, and its theorems hold.
# tests/linux/a64-wasi.py then runs the executables, as it describes.
# Needs uv, qemu-aarch64, strace, and the Wasmtime host.
set -euo pipefail
out=build/linux/a64-wasi
rm -rf build/linux/a64-wasi
mkdir -p $out
lake env .lake/build/bin/a64-wasi emit $out
while read -r module constant name; do
  lake env lean -j1 --run tools/Emit.lean $module $constant $out/$name.wasm </dev/null
done <<'EOF'
Verified.Examples.WasiReadAll Verified.Examples.WasiReadAll.command.module readall
Verified.Examples.WasiSysEnviron Verified.Examples.WasiSysEnviron.command.module environ
TestSupport.A64.WasiArgs TestSupport.A64.WasiArgs.command.module args
Verified.Examples.WasiClockRandom Verified.Examples.WasiClockRandom.command.module clockrandom
Verified.Examples.WasiSys Verified.Examples.WasiSys.command.module sys
Demos.RandomHistogram.Command Demos.RandomHistogram.command.module histogram
Demos.RandomChoice.Command Demos.RandomChoice.command.module choice
Demos.ManifestCheck.Command Demos.ManifestCheck.command.module manifest
EOF
for name in histogram choice manifest; do
  lake env .lake/build/bin/a64-wasi wasm $out/$name.wasm $out/$name.elf
done
chmod +x $out/*.elf
for f in ImageFilesWasiElf ImageFilesWasiEnviron ImageFilesWasiClockElf ImageFilesWasiSys \
    ImageFilesRandomHistogram ImageFilesRandomChoice ImageFilesManifestCheck; do
  tests/axioms.sh tests/TestSupport/A64/$f.lean $out
done
uv run tests/linux/a64-wasi.py runs $out
