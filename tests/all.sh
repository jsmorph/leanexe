#!/usr/bin/env bash
# The full check on one Linux machine.  It builds every library and executable in one `lake build`,
# then runs the commands that `commands` lists, JOBS at a time, each in the repository's root, and
# fails if the build or any command fails.  Each command keeps one processor busy: a driver that
# can run several processes at once is listed with one, and the build gives each of its JOBS lean
# processes one thread.  JOBS therefore bounds the processes that compete for processors, which the
# group's CPU quota does not: a thread that the quota holds back still counts in the load.
# build/all/N.log holds the output of command N, and build/all/summary.txt has one line a command:
# pass or FAIL, its seconds, the peak resident memory of its largest process in KB, its processor
# use as a percentage of one processor, and its text.
#
# Every command runs in the systemd group lean.slice, as every command of tools/leanrun does, so
# the group's limits bound the total memory and CPU of the check.  The machine's owner sets them
# once, and the script refuses to run without a memory limit:
#   systemctl --user set-property lean.slice MemoryHigh=90G MemoryMax=100G CPUQuota=1600%
#
# Usage: tests/all.sh [--list] [JOBS]
# --list prints the commands and runs nothing.  JOBS is the processor count unless given.
# The commands read CCOMP, CLIGHTGEN, CCOMP_STDLIB, COMPCERT_TREE, and QEMU_USER as their drivers do.
set -u
cd "$(dirname "$0")/.."
out=build/all
work=$out/work

# The commands, one to a line.  A line chains the commands that read another's products.
commands() {
  cat <<EOF
tools/leanrun --timeout 1h lake env lean --run tests/verified/AllAxioms.lean
tests/verified/run.sh --no-cache && tests/drone/run.sh && uv run tests/modules/chunks.py && tests/linerating/run.sh $work/linerating
tests/native/verified.sh && tests/native/verified.sh --aligned
tests/native/aligned.sh
tests/native/run.sh
tests/native/bytes.sh
tests/native/clight.sh 7 300 aarch64 && JOBS=1 tests/native/clight-rocq.sh build/native/clight/7 "\$COMPCERT_TREE"
tests/wasi/run.sh
tests/wasi/sys-run.sh
RUNNERS='wasm native qemu' tests/random-histogram/run.sh
RUNNERS='wasm native qemu' tests/random-choice/run.sh
RUNNERS='wasm native qemu' tests/manifest-check/run.sh
tests/linux/sys-run.sh
tests/linux/a64-elf.sh
tests/linux/a64-wasi.sh
tests/linux/a64-wasi-clocks.sh
tests/linux/a64-wasi-preopen.sh
tests/linux/a64-wasi-files.sh
ACCEL=tcg tests/baremetal/run.sh
ACCEL=tcg tests/baremetal/programs.sh
ACCEL=tcg tests/baremetal/inputs.sh
ACCEL=tcg tests/baremetal/ctl.sh
ACCEL=tcg tests/baremetal/a64-images.sh
ACCEL=tcg tests/baremetal/a64-uart.sh
tests/baremetal/m7-board.sh check bms
tests/baremetal/m7-qemu.sh bms
tests/bignum/run.sh && tests/bignum/native.sh
ACCEL=tcg tests/bignum-calc/bare.sh
ACCEL=tcg tests/bignum-calc/image.sh --check
tools/leanrun --timeout 10m lake env lean --run VKB/Check.lean VKB/entries
rocq/check.sh "\$COMPCERT_TREE"
clightn/check.sh --mutations "\$COMPCERT_TREE"
rm -rf $work/wgsl-verified && tests/wgsl/run.sh --verified --emit-only $work/wgsl-verified && tests/wgsl/run.sh --verified --drivers-only $work/wgsl-verified
rm -rf $work/wgsl-default && tests/wgsl/run.sh --emit-only $work/wgsl-default && tests/wgsl/run.sh --drivers-only $work/wgsl-default
tests/gpt32/native.sh $work/gpt32
tests/ptx/run.sh $work/ptx
tests/talos/run.sh
tools/leanrun --timeout 2h .lake/build/bin/crc-vectors
tools/leanrun --timeout 2h .lake/build/bin/siphash-vectors
tools/leanrun --timeout 2h .lake/build/bin/xxhash64-vectors
tools/leanrun --timeout 2h lake env lean --run tests/TestSupport/Hashing/Sha2Vectors.lean
tools/leanrun --timeout 2h lake env lean --run tests/TestSupport/Hashing/HmacVectors.lean
tests/regex/run.sh
tests/orderbook/run.sh
tests/conjunction/run.sh
tests/sgp4/run.sh
tools/source-layout
node tools/check-doc-links.mjs
EOF
  for f in SHA3_224 SHA3_256 SHA3_384 SHA3_512 SHAKE128 SHAKE256; do
    echo "tools/leanrun --timeout 2h .lake/build/bin/sha3-vectors --only $f"
  done
  # The bare-metal cases of the registered modules, in sixteen slices, one QEMU process at a time each.
  for k in 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15; do
    echo "JOBS=1 tests/baremetal/verified.sh --out $work/baremetal-$k --slice $k/16"
  done
  # The Isla theorems, a module to a line.
  for f in tests/TestSupport/A64/Isla/*.lean; do
    echo "ISLA_CPUS=1 tests/isla/theorems.sh $(basename "$f" .lean)"
  done
  for f in tests/TestSupport/M7/Isla/*.lean; do
    echo "ISLA_CPUS=1 tests/isla/m7-theorems.sh $(basename "$f" .lean)"
  done
}

if [ "${1:-}" = --list ]; then
  commands
  exit 0
fi
jobs=${1:-$(getconf _NPROCESSORS_ONLN)}

limit=$(systemctl --user show lean.slice -p MemoryMax --value)
case "$limit" in
  ''|infinity)
    echo "tests/all.sh: lean.slice has no memory limit; set one as this script's header shows" >&2
    exit 2 ;;
esac

rm -rf "$out"
mkdir -p "$work" "$out/locks"
# A command's Lean processes take the group's limit as their own unless a driver names a smaller one.
export LEANRUN_MEMORY_HIGH="${LEANRUN_MEMORY_HIGH:-26G}" ISLA_MEMORY_HIGH="${ISLA_MEMORY_HIGH:-10G}"

# One build of what the commands read, so that no two of them build the same module at once: the
# libraries, every executable, the targets of tests/verified/run.sh, and the targets outside the
# libraries' roots that a driver builds.
exes=$(sed -n -E 's/^lean_exe «([^»]+)».*/\1/p; s/^lean_exe ([A-Za-z0-9_.-]+).*/\1/p' lakefile.lean)
extra="TestSupport.A64.IslaSvc TestSupport.Bignum.Cases Demos.BignumCalc.Bare Demos.BignumCalc.BytesBare
  Library.Numerics.Bignum.Call Library.Numerics.Bignum.Second.Call Library.Numerics.Bignum.Third.Call
  Library.Numerics.Bignum.NativeRuntime Library.Numerics.Bignum.Second.NativeRuntime
  Library.Numerics.Bignum.Third.NativeRuntime"
start=$SECONDS
if ! LEANRUN_LOCKDIR="$PWD/$out/locks/build" tools/leanrun --timeout 12h --threads "$jobs" \
    --cpus "$jobs" --memory-high "$((limit / 1073741824 - 2))G" \
    lake build -K leanThreads=1 LeanExe Examples Demos Verified Library TestSupport $exes \
    $(tests/verified/run.sh --targets) $extra >"$out/build.log" 2>&1; then
  echo "tests/all.sh: the build failed after $((SECONDS - start)) s: $out/build.log" >&2
  exit 1
fi
echo "build: $((SECONDS - start)) s"

n=0
while IFS= read -r cmd; do
  n=$((n + 1))
  (
    start=$SECONDS
    if LEANRUN_LOCKDIR="$PWD/$out/locks/$n" /usr/bin/time -o "$out/$n.kb" -f '%M KB %P' \
        systemd-run --user --scope --slice=lean.slice --quiet --collect \
        timeout 8h bash -c "$cmd" >"$out/$n.log" 2>&1; then
      status=pass
    else
      status=FAIL
    fi
    echo "$status $((SECONDS - start)) s $(tail -n 1 "$out/$n.kb"): $n: $cmd" >>"$out/summary.txt"
  ) &
  while [ "$(jobs -rp | wc -l)" -ge "$jobs" ]; do
    wait -n
  done
done < <(commands)
wait

sort -t: -k2,2n "$out/summary.txt"
failed=$(grep -c '^FAIL' "$out/summary.txt")
echo "tests/all.sh: $((n - failed)) of $n commands passed in $SECONDS s"
[ "$failed" -eq 0 ]
