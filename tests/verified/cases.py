# /// script
# requires-python = ">=3.12"
# ///
"""The cases of the registered modules.  Each line of standard input,
NAME|EXPORT|RESULT|ARGS|EXPECTED|LIVE|MOST, calls EXPORT with ARGS: in the Wasmtime host on
build/verified/NAME.wasm, or with --native DIR in the C program DIR/NAME that
tests/native/verified.sh writes, unless DIR/NAME.exports does not list EXPORT.  EXPECTED is the
result's words separated by spaces, or trap for a trap at unreachable.  When LIVE is given, the
blocks allocated less those released must equal it, and when MOST is given, the allocations must
not exceed it.  With --complete, every module of tests/verified/modules.txt but those of
tests/verified/no-cases.txt must have cases.
Usage: CASES | uv run tests/verified/cases.py [--native DIR] [--complete].  Needs
build/tools/leanexe-wasmtime-host."""
import argparse
import os
import subprocess
import sys

parser = argparse.ArgumentParser()
parser.add_argument("--native")
parser.add_argument("--complete", action="store_true")
args = parser.parse_args()
cases = [(line.rstrip("\n").split("|") + ["", ""])[:7] for line in sys.stdin]
names = {c[0] for c in cases}
if args.native:
    exports = {n: set(open(f"{args.native}/{n}.exports").read().split())
               if os.path.exists(f"{args.native}/{n}.exports") else set() for n in names}
    cases = [c for c in cases if c[1] in exports[c[0]]]
failed = False
for name, export, result, arguments, expected, live, most in cases:
    mode = "call-stats" if live else "call"
    program = ([f"{args.native}/{name}", mode] if args.native else
               ["build/tools/leanexe-wasmtime-host", mode, f"build/verified/{name}.wasm"])
    run = subprocess.run(program + [export, result, *arguments.split()], capture_output=True, text=True)
    lines = run.stdout.splitlines()
    if expected == "trap":
        ok = run.returncode != 0 and "wasm `unreachable` instruction executed" in run.stderr
    else:
        allocs, frees = (int(w) for w in lines.pop().split()[1:]) if live else (0, 0)
        ok = (run.returncode == 0 and " ".join(lines) == expected
              and (not live or allocs - frees == int(live)) and (not most or allocs <= int(most)))
    if not ok:
        failed = True
        print(f"{name} {export} {arguments}: expected {expected}, live {live}, at most {most}: "
              f"{run.stdout!r} {run.stderr.strip()}")
if args.complete:
    registered = {line.split(":")[2].strip() for line in open("tests/verified/modules.txt")}
    exempt = {line.split()[0] for line in open("tests/verified/no-cases.txt")}
    missing, unknown = registered - exempt - names, names - registered
    if missing or unknown:
        failed = True
        print(f"without cases: {missing}; not registered: {unknown}")
sys.exit(failed)
