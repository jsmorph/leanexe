# /// script
# requires-python = ">=3.12"
# ///
"""Times the workloads of WORKLOADS in two forms: translated to C by native-verified, with
hosts/native-bench.c, and compiled with CompCert, and run as WebAssembly, which tools/Emit.lean
writes, by Wasmtime through build/tools/leanexe-wasmtime-host.  tests/native/bench_inputs.py
writes the inputs.  With --aligned, the translation omits the alignment test of load64 and
store64, which needs every workload's module compiled with verified_compile.alignedNative.  Both
take `bench SECONDS MAX FUNC RESULT [ARG...]`, which warms up with one call, then repeats the
call until SECONDS have passed or MAX calls have run, timing only the calls.  Each measurement is
a pair, one run of each form, both pinned with taskset to the online core with the highest clock
rate, or BENCH_CORE.  The pairs alternate which form runs first.  A pair runs only when the
machine is idle, with no lean or lake process and a one-minute load average below 1: the program
waits for that, checking each minute, and discards a pair after which the machine is not idle.
Both forms must give the same results.

The native form's time also depends on where its code lies, since CompCert aligns a function to 4
bytes on AArch64.  With --placements, each native program also runs ROUNDS times at sixteen
placements, linked after K bytes of padding for K = 0, 4, ..., 60, between the same idle checks,
and the summary adds the mean time per call over the placements and the fastest and the slowest
placement (the section on the benchmark method in docs/native-translator.md).

BENCH_PAIRS (11) is the number of pairs per workload, BENCH_SECONDS (1) the timed period of a run,
and BENCH_ROUNDS (2) the runs per placement.  The run's directory under build/native/bench holds
the environment, each run's output, the results, and the summary of the median and quartiles of
the time per call.

Usage: uv run tests/native/bench.py [--placements] [--aligned]
Needs CCOMP, CLIGHTGEN, and CCOMP_STDLIB of CompCert 3.18.
"""
import glob
import os
import statistics
import subprocess
import sys
import time

OUT = "build/native/bench"
HOST = "build/tools/leanexe-wasmtime-host"
WORKLOADS = [
    ("sha256", "sha256", "sha256", "list:i64,i64,i64,i64", 100, f"file-u64:{OUT}/inputs/words-1m.bin i64:1048576"),
    ("sha3", "sha3", "sha3_256", "list:i64,i64,i64,i64", 100, f"file-u64:{OUT}/inputs/words-1m.bin i64:1048576"),
    ("crc32", "crc", "crc32", "i64", 100, f"file-u64:{OUT}/inputs/words-1m.bin i64:1048576"),
    ("sort", "libsort", "sortInsert", "array-u64", 100, f"file-u64:{OUT}/inputs/words-4k.bin"),
    ("euler", "euler", "solve", "array-u64", 100, "i64:32"),
    ("linear32", "gpt32", "linear32", "array-u64", 30, f"file-u64:{OUT}/inputs/x-768.bin "
     f"file-u64:{OUT}/inputs/w-768x768.bin file-u64:{OUT}/inputs/b-768.bin i64:768 i64:768"),
    ("layernorm32", "gpt32", "layerNorm32", "array-u64", 100, f"file-u64:{OUT}/inputs/x-768.bin "
     f"file-u64:{OUT}/inputs/g-768.bin file-u64:{OUT}/inputs/b-768.bin i64:768 f32:1145044992"),
]
pairs = int(os.environ.get("BENCH_PAIRS", 11))
seconds = os.environ.get("BENCH_SECONDS", "1")
rounds = int(os.environ.get("BENCH_ROUNDS", 2))
placements = "--placements" in sys.argv


def freq(core):
    return int(open(f"/sys/devices/system/cpu/cpu{core}/cpufreq/cpuinfo_max_freq").read())


def online(core):
    path = f"/sys/devices/system/cpu/cpu{core}/online"
    return not os.path.exists(path) or open(path).read().strip() == "1"


compcert = [os.environ.get("CCOMP", "ccomp"), *(["-stdlib", os.environ["CCOMP_STDLIB"]] if os.environ.get("CCOMP_STDLIB") else [])]
for d in ("inputs", "native/placements", "wasm"):
    os.makedirs(f"{OUT}/{d}", exist_ok=True)
subprocess.run(["make", "-s", HOST], check=True)
subprocess.run(["uv", "run", "tests/native/bench_inputs.py", f"{OUT}/inputs"], check=True)
subprocess.run([*compcert, "-I", "hosts", "-Dmain=host_main", "-c", "hosts/native-host.c", "-o", f"{OUT}/native/host.o"],
               check=True)
for k in range(4, 64, 4) if placements else []:
    open(f"{OUT}/native/placements/pad{k}.s", "w").write(f"\t.text\n\t.balign 4\n\t.space {k}\n")
    subprocess.run([*compcert, "-c", f"{OUT}/native/placements/pad{k}.s", "-o", f"{OUT}/native/placements/pad{k}.o"],
                   check=True)
modules = {line.split(":")[2].strip(): line.split(":")[:2] for line in open("tests/verified/modules.txt")}
for program in sorted({w[1] for w in WORKLOADS}):
    module, constant = modules[program]
    subprocess.run(["lake", "env", ".lake/build/bin/native-verified", "build",
                    *(["--aligned"] if "--aligned" in sys.argv else []), module, constant, program, f"{OUT}/native"],
                   check=True)
    objects = [f"{OUT}/native/{program}.o", f"{OUT}/native/{program}_glue.c", "hosts/native-bench.c", f"{OUT}/native/host.o"]
    subprocess.run([*compcert, "-I", "hosts", "-o", f"{OUT}/native/{program}", *objects], check=True)
    subprocess.run(["lake", "env", "lean", "-j1", "--run", "tools/Emit.lean", module, constant,
                    f"{OUT}/wasm/{program}.wasm"], check=True)
    for k in range(4, 64, 4) if placements else []:
        subprocess.run([*compcert, "-I", "hosts", "-o", f"{OUT}/native/placements/{program}-{k}",
                        f"{OUT}/native/placements/pad{k}.o", *objects], check=True)
cores = [int(d[27:]) for d in glob.glob("/sys/devices/system/cpu/cpu[0-9]*")]
core = os.environ.get("BENCH_CORE") or str(max((freq(c), c) for c in cores if online(c))[1])


def idle():
    names = subprocess.run(["ps", "-eo", "comm="], capture_output=True, text=True, check=True).stdout.split()
    return not {"lean", "lake"} & set(names) and float(open("/proc/loadavg").read().split()[0]) < 1


def bench(command, path):
    """Runs a bench command pinned to the core, with its output in PATH, and returns the results'
    lines and the time per call in nanoseconds."""
    with open(path, "w") as f:
        subprocess.run(["taskset", "-c", core, *command], stdout=f, check=True)
    lines = open(path).read().splitlines()
    _, calls, ns = next(line for line in lines if line.startswith("bench ")).split()
    return [line for line in lines if not line.startswith(("bench ", "init "))], int(ns) / int(calls)


def native(program, args):
    return [program, "bench", seconds, str(args[3]), args[1], args[2], *args[4].split()]


run = f"{OUT}/{time.strftime('%Y%m%dT%H%M%SZ', time.gmtime())}"
os.makedirs(run)
with open(f"{run}/environment.txt", "w") as f:
    f.write(f"architecture: {os.uname().machine}\n"
            f"core: {core}, maximum clock {freq(core) // 1000} MHz\n"
            f"frequency governor: {open(f'/sys/devices/system/cpu/cpu{core}/cpufreq/scaling_governor').read().strip()}\n"
            f"ccomp: {subprocess.run([compcert[0], '-version'], capture_output=True, text=True).stdout.splitlines()[0]}\n"
            f"translation: {'without' if '--aligned' in sys.argv else 'with'} the alignment test\n"
            f"wasmtime: {' '.join(sorted(os.listdir('build/tools/wasmtime')))}\n"
            f"pairs: {pairs}, timed period: {seconds} s\n")
times, reference, discarded = {}, {}, 0
for name, program, export, result, most, args in WORKLOADS:
    spec = (name, export, result, most, args)
    i = 1
    while i <= pairs:
        while not idle():
            time.sleep(60)
        out = {}
        for form in ("native", "wasm") if i % 2 else ("wasm", "native"):
            command = (native(f"{OUT}/native/{program}", spec) if form == "native" else
                       [HOST, "bench", f"{OUT}/wasm/{program}.wasm", *native("", spec)[2:]])
            out[form] = bench(command, f"{run}/{name}-{i}-{form}.out")
        if not idle():
            discarded += 1
            continue
        if out["native"][0] != out["wasm"][0]:
            sys.exit(f"{name}: the two forms give different results")
        reference.setdefault(name, out["native"][0])
        for form in out:
            times.setdefault((name, form), []).append(out[form][1])
        i += 1
sweep = {}
for name, program, export, result, most, args in WORKLOADS if placements else []:
    spec = (name, export, result, most, args)
    for r in range(rounds):
        shifts = list(range(0, 64, 4))
        for k in shifts if r % 2 == 0 else shifts[::-1]:
            binary = f"{OUT}/native/{program}" if k == 0 else f"{OUT}/native/placements/{program}-{k}"
            while True:
                while not idle():
                    time.sleep(60)
                lines, ns = bench(native(binary, spec), f"{run}/{name}-placement-{k}-{r}.out")
                if idle():
                    break
            if lines != reference[name]:
                sys.exit(f"{name}: the program moved by {k} bytes gives a different result")
            sweep.setdefault(name, {}).setdefault(k, []).append(ns)
with open(f"{run}/summary.txt", "w") as f:
    f.write("workload\tform\tmedian ns per call\tfirst quartile\tthird quartile\n")
    for (name, form), v in times.items():
        q = statistics.quantiles(v, n=4, method="inclusive") if len(v) > 1 else [v[0], v[0], v[0]]
        f.write(f"{name}\t{form}\t{statistics.median(v):.0f}\t{q[0]:.0f}\t{q[2]:.0f}\n")
    f.write("\nworkload\tWasmtime median / native median\n")
    for name, *_ in WORKLOADS:
        f.write(f"{name}\t{statistics.median(times[name, 'wasm']) / statistics.median(times[name, 'native']):.2f}\n")
    f.write(f"\ndiscarded pairs: {discarded}\n")
    if placements:
        f.write("\nworkload\tmean ns per call over placements\tfastest placement\tslowest placement\tmedian of pairs\n")
        for name, by in sweep.items():
            means = [statistics.mean(v) for v in by.values()]
            f.write(f"{name}\t{statistics.mean(means):.0f}\t{min(means):.0f}\t{max(means):.0f}\t"
                    f"{statistics.median(times[name, 'native']):.0f}\n")
print(open(f"{run}/environment.txt").read() + open(f"{run}/summary.txt").read(), end="")
