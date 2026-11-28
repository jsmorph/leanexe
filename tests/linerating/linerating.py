# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""The command-line demo of the line rating module.

    uv run tests/linerating/linerating.py rate --conductor C --ambient LOW HIGH --wind V \\
        --irradiance G [--time T]
    uv run tests/linerating/linerating.py short --conductor C --ambient LOW HIGH --wind V \\
        --irradiance G --current A [--time T]
    uv run tests/linerating/linerating.py check --bus LOW HIGH ... --limit MW ...
    uv run tests/linerating/linerating.py check --bus LOW HIGH ... --rating A ... --kv KV
    uv run tests/linerating/linerating.py cases [--random N] [--seed S]

Each command runs an export of the WebAssembly module that `verified_compile` wrote for
`Demos/LineRating/Verified.lean`, `build/verified/linerating.wasm` unless `--module` names another,
in the Wasmtime host `build/tools/leanexe-wasmtime-host` unless `--host` names another.  `rate`
and `short` take the sensor bounds in degrees Celsius, m/s, and W/m², and convert each to the
program's units in the direction that keeps the bound: the conductor's and the ambient upper bound
up, the ambient lower bound and the wind bound down, and the irradiance bound up.  `check` takes
injection intervals in MW, one `--bus` for each bus of the test grid besides the slack bus, and a
limit in MW for each line, or a rating in A for each line with a voltage in kV, which
`ieee738.limit_kw` converts.  `cases` runs the worked examples, inputs at the edges of each check,
and random inputs through the module, and compares every result with `ieee738.rate_words`,
`short_words`, and `check_words`.
"""
import argparse
import math
import random
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import ieee738

ROOT = Path(__file__).resolve().parents[2]
WORD = 2**64


def run(args, export, words, kinds):
    """The result words of an export called with one array argument."""
    command = [str(args.host), "call", str(args.module), export, "list:" + ",".join(kinds),
               "array-u64:" + ",".join(str(w) for w in words)]
    out = subprocess.run(command, capture_output=True, text=True)
    if out.returncode != 0:
        raise SystemExit(f"host failed ({out.returncode}): {' '.join(command)}\n{out.stderr}")
    return tuple(int(line) for line in out.stdout.split())


def rate_call(args, words):
    return run(args, "rate", words, ["i64", "i64", "i64"])


def short_call(args, words):
    return run(args, "short", words, ["i64", "i64", "i64"])


def check_call(args, words):
    return run(args, "check", words, ["i64", "i64"])


def ck(celsius, up):
    """Centikelvin of a temperature in degrees Celsius, rounded up or down."""
    value = (Fraction(celsius) + Fraction("273.15")) * 100
    return math.ceil(value) if up else math.floor(value)


def snapshot(args):
    return [1, args.time, ck(args.conductor, True), ck(args.ambient[0], False),
            ck(args.ambient[1], True), math.floor(Fraction(args.wind) * 100),
            math.ceil(Fraction(args.irradiance))]


def rate_command(args):
    words = snapshot(args)
    status, rating, expiry = rate_call(args, words)
    print(f"input words: {words}")
    print(f"status: {ieee738.RATE_STATUS[status]}")
    if status == 0:
        print(f"rating: {rating} A until t = {expiry} s")


def short_command(args):
    words = snapshot(args) + [args.current]
    status, duration, ends = short_call(args, words)
    print(f"input words: {words}")
    print(f"status: {ieee738.RATE_STATUS[status]}")
    if status == 0:
        print(f"{args.current} A allowed for {duration} s, until t = {ends} s")


def kw(mw, up):
    value = Fraction(mw) * 1000
    return math.ceil(value) if up else math.floor(value)


def check_command(args):
    grid = ieee738.grid_table()
    if len(args.bus) != grid[2]:
        raise SystemExit(f"the test grid has {grid[2]} buses besides the slack bus")
    if args.rating:
        if args.kv is None:
            raise SystemExit("--rating needs --kv")
        limits = [ieee738.limit_kw(r, args.kv) for r in args.rating]
    else:
        limits = [kw(m, False) for m in args.limit]
    if len(limits) != grid[1]:
        raise SystemExit(f"the test grid has {grid[1]} lines")
    words = [1]
    for low, high in args.bus:
        words += [kw(low, False) % WORD, kw(high, True) % WORD]
    words += limits
    status, line = check_call(args, words)
    print(f"input words: {words}")
    print(f"limits: {limits} kW")
    print(f"status: {ieee738.CHECK_STATUS[status]}")
    if status == 5:
        i, j = ieee738.LINES[line]
        print(f"least overloaded line: {line}, between buses {i} and {j}")


def rate_cases(rng, n):
    line = ieee738.profile()
    base = [1, 0, 33315, 30815, 31315, 61, 1000]
    cases = [base, [1, 1800000000, 33315, 30815, 31315, 61, 1000],
             [1, 0, 29315, 27315, 27815, 300, 300], [1, 0, 29315, 27315, 27815, 0, 0],
             [1, 0, 37415, 30815, 31315, 61, 1000], [1, 0, 33315, 30815, 32815, 61, 1000],
             base[:6], base + [0], [2] + base[1:], [1, 0, 37315, 32315, 32315, 0, 2048],
             [1, 0, 37315, 23315, 23315, 65536, 0]]
    bounds = [None, 2**40, 2**16 + 1, 2**16 + 1, 2**16 + 1, 2**16 + 1, 2**11 + 1]
    for i in range(1, 7):
        c = list(base)
        c[i] = bounds[i]
        cases.append(c)
        c = list(base)
        c[i] = bounds[i] - 1
        cases.append(c)
    cases += [[1, 0, 33315, 31315, 30815, 61, 1000], [1, 0, 33315, line[4] - 1, 31315, 61, 1000],
              [1, 0, 33315, line[4], 31315, 61, 1000], [1, 0, 33315, 30815, line[5], 61, 1000],
              [1, 0, 33315, 30815, line[5] + 1, 61, 1000], [1, 0, line[1], 30815, 31315, 61, 1000],
              [1, 0, line[1] + 1, 30815, 31315, 61, 1000]]
    for v in [0, 29, 30, 60, 61, 99, 100, 149, 150, 199, 200, 299, 300, 499, 500, 65536]:
        cases.append([1, 0, 33315, 30815, 31315, v, 1000])
    for _ in range(n):
        a, b = sorted(rng.randint(22000, 34000) for _ in range(2))
        cases.append([1, rng.randrange(2**40), rng.randint(22000, 38000), a, b,
                      rng.randint(0, 700), rng.randint(0, 2048)])
    return cases


def short_cases(rng, n):
    base = [1, 0, 33315, 30815, 31315, 61, 1000, 1300]
    cases = [base, [1, 0, 36315, 30815, 31315, 61, 1000, 1300],
             [1, 0, 37315, 30815, 31315, 61, 1000, 1300], [1, 0, 29315, 27315, 27815, 300, 0, 0],
             [1, 0, 33315, 30815, 31315, 61, 1000, 16384],
             [1, 0, 33315, 30815, 31315, 61, 1000, 16383], base[:7], base + [0]]
    for _ in range(n):
        a, b = sorted(rng.randint(22000, 34000) for _ in range(2))
        cases.append([1, rng.randrange(2**40), rng.randint(22000, 38000), a, b,
                      rng.randint(0, 700), rng.randint(0, 2048), rng.randint(0, 16383)])
    return cases


def check_cases(rng, n):
    w = lambda v: v % WORD
    box = [w(300000), w(600000), w(-500000), w(-200000), w(-300000), 0]
    cases = [[1] + box + [279714] * 5, [1] + box + [469906] * 5,
             [1] + box + [469906] * 2 + [279714] * 3, [1] + box + [469906] + [279714] * 4,
             [1, w(600000), w(300000)] + box[2:] + [469906] * 5, [1] + box + [469906] * 4,
             [1] + box + [2**24] * 5, [1] + box + [2**24 + 1] * 5,
             [1, w(-2**24), w(2**24)] + box[2:] + [2**24] * 5,
             [1, w(-2**24 - 1), w(2**24)] + box[2:] + [2**24] * 5,
             [1, w(-2**24), w(2**24 + 1)] + box[2:] + [2**24] * 5]
    for _ in range(n):
        words = [1]
        for _ in range(3):
            a, b = sorted(rng.randint(-700000, 700000) for _ in range(2))
            words += [w(a), w(b)]
        words += [rng.randint(0, 600000) for _ in range(5)]
        cases.append(words)
    return cases


def cases_command(args):
    rng = random.Random(args.seed)
    failures = 0
    for name, cases, call, mirror in [
            ("rate", rate_cases(rng, args.random), rate_call, ieee738.rate_words),
            ("short", short_cases(rng, args.random), short_call, ieee738.short_words),
            ("check", check_cases(rng, args.random), check_call, ieee738.check_words)]:
        counts = {}
        for words in cases:
            got, want = call(args, words), mirror(words)
            counts[got[0]] = counts.get(got[0], 0) + 1
            if got != want:
                failures += 1
                print(f"{name} {words}: module {got}, mirror {want}")
        names = ieee738.CHECK_STATUS if name == "check" else ieee738.RATE_STATUS
        summary = ", ".join(f"{names[k]} {v}" for k, v in sorted(counts.items()))
        print(f"{name}: {len(cases)} cases, {summary}")
    print(f"{failures} differences from the mirror")
    sys.exit(1 if failures else 0)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--module", type=Path, default=ROOT / "build/verified/linerating.wasm")
    parser.add_argument("--host", type=Path, default=ROOT / "build/tools/leanexe-wasmtime-host")
    sub = parser.add_subparsers(dest="command", required=True)
    for name in ["rate", "short"]:
        p = sub.add_parser(name)
        p.add_argument("--conductor", required=True, help="conductor temperature bound, C")
        p.add_argument("--ambient", nargs=2, required=True, metavar=("LOW", "HIGH"),
                       help="ambient temperature interval, C")
        p.add_argument("--wind", required=True, help="wind speed lower bound, m/s")
        p.add_argument("--irradiance", required=True, help="irradiance upper bound, W/m2")
        p.add_argument("--time", type=int, default=0, help="snapshot time, s")
        if name == "short":
            p.add_argument("--current", type=int, required=True, help="proposed current, A")
    p = sub.add_parser("check")
    p.add_argument("--bus", nargs=2, action="append", required=True, metavar=("LOW", "HIGH"),
                   help="injection interval of a bus, MW")
    p.add_argument("--limit", action="append", default=[], help="limit of a line, MW")
    p.add_argument("--rating", type=int, action="append", default=[], help="rating of a line, A")
    p.add_argument("--kv", type=float, help="line voltage for --rating, kV")
    p = sub.add_parser("cases")
    p.add_argument("--random", type=int, default=200, help="random inputs for each export")
    p.add_argument("--seed", type=int, default=738)
    args = parser.parse_args()
    {"rate": rate_command, "short": short_command, "check": check_command,
     "cases": cases_command}[args.command](args)


if __name__ == "__main__":
    main()
