# /// script
# requires-python = ">=3.12"
# ///
"""The cases of the registered modules in the Wasmtime host.  Each line of standard input,
NAME|EXPORT|RESULT|ARGS|EXPECTED|LIVE|MOST, calls EXPORT of build/verified/NAME.wasm with ARGS.
EXPECTED is the result's words separated by spaces, or trap for a trap at unreachable.  When LIVE
is given, the blocks allocated less those released must equal it, and when MOST is given, the
allocations must not exceed it.  A line NAME|EXPORT|TARGET|TARGET_EXPORT of
tests/verified/library-cases.txt runs the cases of EXPORT of NAME also on TARGET_EXPORT of TARGET.
Without NAME, every module of tests/verified/modules.txt but those of tests/verified/no-cases.txt
must have cases; with NAME, only the cases of NAME run.
Usage: CASES | uv run tests/verified/cases.py [NAME].  Needs build/tools/leanexe-wasmtime-host."""
import subprocess
import sys

library = {}
for line in open("tests/verified/library-cases.txt"):
    name, export, target, target_export = line.rstrip("\n").split("|")
    library.setdefault((name, export), []).append((target, target_export))
cases = []
for line in sys.stdin:
    name, export, *rest = (line.rstrip("\n").split("|") + ["", ""])[:7]
    cases += [[name, export, *rest]] + [[t, e, *rest] for t, e in library.get((name, export), [])]
if len(sys.argv) > 1:
    cases = [c for c in cases if c[0] == sys.argv[1]]
failed = False
for name, export, result, args, expected, live, most in cases:
    run = subprocess.run(["build/tools/leanexe-wasmtime-host", "call-stats" if live else "call",
                          f"build/verified/{name}.wasm", export, result, *args.split()],
                         capture_output=True, text=True)
    lines = run.stdout.splitlines()
    if expected == "trap":
        ok = run.returncode != 0 and "wasm `unreachable` instruction executed" in run.stderr
    else:
        allocs, frees = (int(w) for w in lines.pop().split()[1:]) if live else (0, 0)
        ok = (run.returncode == 0 and " ".join(lines) == expected
              and (not live or allocs - frees == int(live)) and (not most or allocs <= int(most)))
    if not ok:
        failed = True
        print(f"{name} {export} {args}: expected {expected}, live {live}, at most {most}: "
              f"{run.stdout!r} {run.stderr.strip()}")
if len(sys.argv) == 1:
    names = {c[0] for c in cases}
    registered = {line.split(":")[2].strip() for line in open("tests/verified/modules.txt")}
    exempt = {line.split()[0] for line in open("tests/verified/no-cases.txt")}
    if registered - exempt != names:
        failed = True
        print(f"without cases: {registered - exempt - names}; not registered: {names - registered}")
sys.exit(failed)
