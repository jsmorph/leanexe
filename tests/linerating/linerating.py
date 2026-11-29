# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""The command-line demo of the line rating module.

    uv run tests/linerating/linerating.py rate --conductor C --ambient LOW HIGH --wind V \\
        --irradiance G [--direction START WIDTH] [--line K] [--time T]
    uv run tests/linerating/linerating.py short --conductor C --ambient LOW HIGH --wind V \\
        --irradiance G [--direction START WIDTH] [--line K] --current A [--time T]
    uv run tests/linerating/linerating.py check [--grid test|wscc] --bus LOW HIGH ... \\
        [--rating A ... --kv KV] [--limit MW ...]
    uv run tests/linerating/linerating.py assess --conductor C --ambient LOW HIGH --wind V \\
        --irradiance G [--direction START WIDTH] [--time T] --bus LOW HIGH ...
    uv run tests/linerating/linerating.py cases [--random N] [--seed S]

Each command runs an export of the WebAssembly module that `verified_compile` wrote for
`Demos/LineRating/Verified.lean`, `build/verified/linerating.wasm` unless `--module` names another,
in the Wasmtime host `build/tools/leanexe-wasmtime-host` unless `--host` names another.  `rate`
and `short` take the sensor bounds in degrees Celsius, m/s, W/m², and degrees, and convert each to
the program's units in the direction that keeps the bound: the conductor's and the ambient upper
bound up, the ambient lower bound and the wind bound down, the irradiance bound up, and the wind
direction interval outward, its start down and its end up to tenths of a degree.  The direction
interval runs clockwise from START over WIDTH degrees, and its default, from 0 over 360, admits
every direction.  `--line` names the line, 0 to 5 for the lines 4-5, 4-6, 5-7, 6-9, 7-8, and 8-9
of the WSCC grid, whose critical spans' azimuths the profile table holds, and its default is 4,
7-8.  `check` takes a grid, the test grid or the WSCC 9-bus grid, injection intervals
in MW, one `--bus` for each bus of the grid besides the slack bus, and a limit for each line:
first the ratings in A, with a voltage in kV, which `ieee738.limit_kw` converts, and then the
limits in MW, for the lines in order.  For the WSCC grid it reduces each limit converted from a
rating by 68 kW, which exceeds the bound of about 67.11 kW that
`Demos.LineRating.Network.Wscc.wscc_margin_le` gives the rounding error of the table's PTDFs, so that `network_wscc_safe`'s premise on the
limits follows from the conversion.  `assess` gives all six lines the same sensor bounds, each
input naming its line, takes the eight injection intervals of the WSCC grid's buses in MW, and
prints each line's rating and limit and the check's result, which the module's rule converts and
checks in one call.  `cases` runs the worked examples, inputs at the edges of each
check, and random inputs through the module, and compares every result with `ieee738.rate_words`,
`short_words`, `check_words`, the last under the WSCC table for the WSCC grid's check, and
`assess_words`.  It
also compares the mirror's least attack angle, `ieee738.attack`, with the least attack angle over
the interval's directions, `ieee738.attack_scan`, for azimuths at 0, near 180 degrees, and between,
which the module's six azimuths do not cover.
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


def check_wscc_call(args, words):
    return run(args, "checkWscc", words, ["i64", "i64"])


def assess_call(args, words):
    return run(args, "assess", words, ["i64"] * 28)


def ck(celsius, up):
    """Centikelvin of a temperature in degrees Celsius, rounded up or down."""
    value = (Fraction(celsius) + Fraction("273.15")) * 100
    return math.ceil(value) if up else math.floor(value)


def direction(start, width):
    """The words of a direction interval in degrees: its start rounded down and its end rounded up
    to tenths of a degree, and a width of at most 3,600."""
    low = math.floor(Fraction(start) * 10)
    high = math.ceil((Fraction(start) + Fraction(width)) * 10)
    return [low % 3600, min(high - low, 3600)]


def snapshot(args):
    return [3, args.time, ck(args.conductor, True), ck(args.ambient[0], False),
            ck(args.ambient[1], True), math.floor(Fraction(args.wind) * 100),
            math.ceil(Fraction(args.irradiance))] + direction(*args.direction) + [args.line]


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


GRIDS = {"test": (ieee738.grid_table, check_call, [(i, j) for i, j in ieee738.LINES], 0),
         "wscc": (ieee738.wscc_table, check_wscc_call,
                  [(i, j) for i, j, _ in ieee738.WSCC_BRANCHES], ieee738.WSCC_MARGIN_KW)}


def check_command(args):
    table, call, lines, margin = GRIDS[args.grid]
    grid = table()
    if len(args.bus) != grid[2]:
        raise SystemExit(f"the {args.grid} grid has {grid[2]} buses besides the slack bus")
    if args.rating and args.kv is None:
        raise SystemExit("--rating needs --kv")
    limits = ([max(ieee738.limit_kw(r, args.kv) - margin, 0) for r in args.rating]
              + [kw(m, False) for m in args.limit])
    if len(limits) != grid[1]:
        raise SystemExit(f"the {args.grid} grid has {grid[1]} lines")
    words = [1]
    for low, high in args.bus:
        words += [kw(low, False) % WORD, kw(high, True) % WORD]
    words += limits
    status, line = call(args, words)
    print(f"input words: {words}")
    print(f"limits: {limits} kW")
    print(f"status: {ieee738.CHECK_STATUS[status]}")
    if status == 5:
        i, j = lines[line]
        print(f"first overloaded line: {line}, between buses {i} and {j}")


def intervals(azimuth):
    """Direction intervals at the edges of the least attack angle against `azimuth`: intervals
    that wrap through 0, of widths 0, near 1,800, and 3,600, and with ends on the axis, one tenth
    of a degree from it, or at the reverse of the azimuth."""
    out = [(0, 3600), (0, 0), (3599, 0), (3599, 2), (3500, 400), (3000, 1000), (3599, 3600),
           (0, 1799), (0, 1800), (0, 1801), (1800, 1799), (3599, 1799), (3599, 1800)]
    for axis in (azimuth, azimuth + 1800):
        for start in (axis - 100, axis - 1, axis, axis + 1):
            for width in (0, 98, 99, 100, 101, 1798, 1799, 1800):
                out.append((start % 3600, width))
    return out


def azimuths(line):
    """The azimuths of the profile table's lines."""
    return line[10 + 3 * line[8]:]


def rate_cases(rng, n):
    line = ieee738.profile()
    lines = line[9]
    base = [3, 0, 33315, 30815, 31315, 61, 1000, 0, 3600, 4]
    cases = [base, [3, 1800000000, 33315, 30815, 31315, 61, 1000, 0, 3600, 4],
             [3, 0, 29315, 27315, 27815, 300, 300, 0, 3600, 4],
             [3, 0, 29315, 27315, 27815, 0, 0, 0, 3600, 4],
             [3, 0, 37415, 30815, 31315, 61, 1000, 0, 3600, 4],
             [3, 0, 33315, 30815, 32815, 61, 1000, 0, 3600, 4],
             base[:9], base + [0], [2] + base[1:], [4] + base[1:],
             [3, 0, 37315, 32315, 32315, 0, 2048, 0, 3600, 4],
             [3, 0, 37315, 23315, 23315, 65536, 0, 0, 3600, 4]]
    for k in [0, 1, 2, 3, 4, 5, lines, lines + 1, 16, 2**63, 2**64 - 1]:
        for start, width in [(3110, 500), (2210, 500), (0, 3600)]:
            cases.append([3, 60300, 34315, 30875, 31055, 60, 709, start, width, k])
    cases.append([3, 0, 33315, 31315, 30815, 61, 1000, 0, 3600, lines])
    cases.append([3, 0, 33315, 30815, 31315, 61, 1000, 3600, 0, lines])
    bounds = [None, 2**40, 2**16 + 1, 2**16 + 1, 2**16 + 1, 2**16 + 1, 2**11 + 1, 3600, 3601]
    for i in range(1, 9):
        c = list(base)
        c[i] = bounds[i]
        cases.append(c)
        c = list(base)
        c[i] = bounds[i] - 1
        cases.append(c)
    cases += [[3, 0, 33315, 31315, 30815, 61, 1000, 0, 3600, 4],
              [3, 0, 33315, line[4] - 1, 31315, 61, 1000, 0, 3600, 4],
              [3, 0, 33315, line[4], 31315, 61, 1000, 0, 3600, 4],
              [3, 0, 33315, 30815, line[5], 61, 1000, 0, 3600, 4],
              [3, 0, 33315, 30815, line[5] + 1, 61, 1000, 0, 3600, 4],
              [3, 0, line[1], 30815, 31315, 61, 1000, 0, 3600, 4],
              [3, 0, line[1] + 1, 30815, 31315, 61, 1000, 0, 3600, 4]]
    for k, azimuth in enumerate(azimuths(line)):
        for v in [0, 29, 30, 49, 50, 59, 60, 61, 99, 100, 149, 150, 199, 200, 201, 299, 300, 499,
                  500, 65536]:
            for start, width in [(0, 3600), ((azimuth + 900) % 3600, 0),
                                 ((azimuth + 400) % 3600, 100)]:
                cases.append([3, 0, 33315, 30815, 31315, v, 1000, start, width, k])
        for start, width in intervals(azimuth):
            cases.append([3, 0, 33315, 30815, 31315, 300, 1000, start, width, k])
    for _ in range(n):
        a, b = sorted(rng.randint(22000, 34000) for _ in range(2))
        width = rng.choice([rng.randint(0, 3600), rng.randint(0, 300), rng.randint(1700, 1900)])
        k = rng.choice([rng.randrange(lines)] * 9 + [rng.randrange(2**64)])
        cases.append([3, rng.randrange(2**40), rng.randint(22000, 38000), a, b,
                      rng.randint(0, 700), rng.randint(0, 2048), rng.randrange(3600), width, k])
    return cases


def short_cases(rng, n):
    lines = ieee738.profile()[9]
    base = [3, 0, 33315, 30815, 31315, 61, 1000, 0, 3600, 4, 1300]
    cases = [base, [3, 0, 36315, 30815, 31315, 61, 1000, 0, 3600, 4, 1300],
             [3, 0, 37315, 30815, 31315, 61, 1000, 0, 3600, 4, 1300],
             [3, 0, 29315, 27315, 27815, 300, 0, 0, 3600, 4, 0],
             [3, 0, 33315, 30815, 31315, 61, 1000, 0, 3600, 4, 16384],
             [3, 0, 33315, 30815, 31315, 61, 1000, 0, 3600, 4, 16383],
             [3, 0, 33315, 30815, 31315, 61, 1000, 3600, 0, 4, 1300],
             [3, 0, 33315, 30815, 31315, 61, 1000, 3599, 3601, 4, 1300],
             [3, 0, 33315, 30815, 31315, 61, 1000, 3110, 500, 4, 1300], base[:10], base + [0],
             [2] + base[1:], [3, 0, 33315, 31315, 30815, 61, 1000, 0, 3600, lines, 1300],
             [3, 0, 33315, 30815, 31315, 61, 1000, 0, 3600, lines, 16384]]
    for k in [0, 1, 2, 3, 5, lines, 2**64 - 1]:
        cases.append([3, 0, 33315, 30815, 31315, 61, 1000, 0, 3600, k, 1300])
    for _ in range(n):
        a, b = sorted(rng.randint(22000, 34000) for _ in range(2))
        k = rng.choice([rng.randrange(lines)] * 9 + [rng.randrange(2**64)])
        cases.append([3, rng.randrange(2**40), rng.randint(22000, 38000), a, b,
                      rng.randint(0, 700), rng.randint(0, 2048), rng.randrange(3600),
                      rng.randint(0, 3600), k, rng.randint(0, 16383)])
    return cases


def attack_cases(rng, n):
    """Azimuths and intervals for the comparison of `ieee738.attack` with `attack_scan`."""
    cases = []
    for azimuth in [0, 1, 770, 899, 900, 1798, 1799]:
        cases += [(azimuth, start, width) for start, width in intervals(azimuth)]
    for _ in range(n):
        cases.append((rng.randrange(1800), rng.randrange(3600),
                      rng.choice([rng.randint(0, 3600), rng.randint(0, 300)])))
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


def wscc_cases(rng, n):
    w = lambda v: v % WORD
    box = [w(360000), w(380000), w(265000), w(285000), 0, 0, w(-336600), w(-323400),
           w(-244800), w(-235200), 0, 0, w(-280500), w(-269500), 0, 0]
    transformers = [237500, 427500, 308750]
    lines = lambda *ls: list(ls) + transformers
    cases = [[1] + box + lines(*[281875] * 6), [1] + box + lines(*[179625] * 6),
             [1] + box + lines(179625, 179625, 281875, 179625, 179625, 179625),
             [1] + box + lines(167760, 167760, 281875, 167760, 167760, 167760),
             [1] + box + [281875] * 6 + [236899, 427500, 308750],
             [1] + box + [281875] * 6 + [236900, 427500, 308750],
             [1] + box + lines(*[281875] * 5), [1] + box + lines(*[281875] * 7),
             [1] + box + lines(*[2**24] * 6), [1] + box + lines(*[2**24 + 1] * 6),
             [1, w(380000), w(360000)] + box[2:] + lines(*[281875] * 6),
             [2] + box + lines(*[281875] * 6)]
    for c in range(n):
        words = [1]
        for p in ieee738.CONSOLE_DISPATCH:
            if c % 2:
                a, b = sorted(rng.randint(-500000, 500000) for _ in range(2))
            else:
                a = p * 1000 + rng.randint(-30000, 20000)
                b = a + rng.randint(0, 20000)
            words += [w(a), w(b)]
        if c % 2:
            words += [rng.randint(0, 1500000) for _ in range(9)]
        else:
            words += [rng.randint(150000, 300000) for _ in range(6)]
            words += [rng.randint(250000, 500000) for _ in range(3)]
        cases.append(words)
    return cases


def assess_command(args):
    words = [1]
    for l in range(6):
        args.line = l
        words += snapshot(args)
    if len(args.bus) != 8:
        raise SystemExit("the WSCC grid has 8 buses besides the slack bus")
    for low, high in args.bus:
        words += [kw(low, False) % WORD, kw(high, True) % WORD]
    result = assess_call(args, words)
    print(f"input words: {words}")
    print(f"status: {ieee738.ASSESS_STATUS[result[0]]}, line {result[1]}")
    for l in range(6):
        status, rating, expiry, limit = result[2 + 4 * l:6 + 4 * l]
        i, j, _ = ieee738.WSCC_BRANCHES[l]
        print(f"line {l}, {i}-{j}: {ieee738.RATE_STATUS[status]}, {rating} A until t = {expiry} s,"
              f" limit {limit} kW")
    print(f"check: {ieee738.CHECK_STATUS[result[26]]}, line {result[27]}")


def assess_cases(rng, n):
    w = lambda v: v % WORD
    box = [w(360000), w(380000), w(265000), w(285000), 0, 0, w(-336600), w(-323400),
           w(-244800), w(-235200), 0, 0, w(-280500), w(-269500), 0, 0]
    snaps = lambda weather: [x for l in range(6) for x in [3, 0] + weather + [l]]
    summer = [33315, 30815, 31315, 61, 1000, 0, 3600]
    cold = [29315, 27315, 27815, 300, 300, 0, 3600]
    base = [1] + snaps(cold) + box
    cases = [[1] + snaps(summer) + box, base, base[:76], base + [0], [2] + base[1:]]
    for k in range(6):
        c = list(base)
        c[10 + 10 * k] = (k + 1) % 6
        cases.append(c)
        c = list(base)
        c[4 + 10 * k] = 32316
        cases.append(c)
        c = list(base)
        c[10 + 10 * k] = 6
        cases.append(c)
    for c in range(n):
        words = [1]
        for l in range(6):
            a = rng.randint(26000, 32400)
            b = a + rng.randint(0, 500)
            index = l if rng.random() < 0.98 else rng.randint(0, 7)
            words += [3, rng.randrange(2**40), rng.randint(28000, 37320), a, b,
                      rng.randint(0, 600), rng.randint(0, 1200), rng.randint(0, 3599),
                      rng.randint(0, 3600), index]
        for p in ieee738.CONSOLE_DISPATCH:
            if c % 3 == 0:
                lo, hi = sorted(rng.randint(-500000, 500000) for _ in range(2))
            else:
                lo = p * 1000 + rng.randint(-30000, 20000)
                hi = lo + rng.randint(0, 20000)
            words += [w(lo), w(hi)]
        cases.append(words)
    return cases


def cases_command(args):
    rng = random.Random(args.seed)
    scans = 0
    attacks = attack_cases(rng, args.random)
    for azimuth, start, width in attacks:
        got = ieee738.attack(azimuth, start, width)
        want = ieee738.attack_scan(azimuth, start, width)
        if got != want:
            scans += 1
            print(f"attack {azimuth} {start} {width}: attack {got}, scan {want}")
    print(f"attack: {len(attacks)} cases, {scans} differences from the scan")
    failures = 0
    for name, cases, call, mirror in [
            ("rate", rate_cases(rng, args.random), rate_call, ieee738.rate_words),
            ("short", short_cases(rng, args.random), short_call, ieee738.short_words),
            ("check", check_cases(rng, args.random), check_call, ieee738.check_words),
            ("checkWscc", wscc_cases(rng, args.random), check_wscc_call,
             lambda xs: ieee738.check_words(xs, ieee738.wscc_table())),
            ("assess", assess_cases(rng, args.random), assess_call, ieee738.assess_words)]:
        counts = {}
        for words in cases:
            got, want = call(args, words), mirror(words)
            counts[got[0]] = counts.get(got[0], 0) + 1
            if got != want:
                failures += 1
                print(f"{name} {words}: module {got}, mirror {want}")
        names = (ieee738.RATE_STATUS if name in ("rate", "short") else
                 ieee738.ASSESS_STATUS if name == "assess" else ieee738.CHECK_STATUS)
        summary = ", ".join(f"{names[k]} {v}" for k, v in sorted(counts.items()))
        print(f"{name}: {len(cases)} cases, {summary}")
    print(f"{failures} differences from the mirror")
    sys.exit(1 if failures or scans else 0)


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
        p.add_argument("--direction", nargs=2, default=["0", "360"], metavar=("START", "WIDTH"),
                       help="wind direction interval, clockwise from START over WIDTH, degrees")
        p.add_argument("--line", type=int, default=4,
                       help="line index: 0 to 5 for 4-5, 4-6, 5-7, 6-9, 7-8, and 8-9")
        p.add_argument("--time", type=int, default=0, help="snapshot time, s")
        if name == "short":
            p.add_argument("--current", type=int, required=True, help="proposed current, A")
    p = sub.add_parser("check")
    p.add_argument("--grid", choices=sorted(GRIDS), default="test", help="grid table")
    p.add_argument("--bus", nargs=2, action="append", required=True, metavar=("LOW", "HIGH"),
                   help="injection interval of a bus, MW")
    p.add_argument("--limit", action="append", default=[], help="limit of a line, MW")
    p.add_argument("--rating", type=int, action="append", default=[], help="rating of a line, A")
    p.add_argument("--kv", type=float, help="line voltage for --rating, kV")
    p = sub.add_parser("assess")
    p.add_argument("--conductor", required=True, help="conductor temperature bound, C")
    p.add_argument("--ambient", nargs=2, required=True, metavar=("LOW", "HIGH"),
                   help="ambient temperature interval, C")
    p.add_argument("--wind", required=True, help="wind speed lower bound, m/s")
    p.add_argument("--irradiance", required=True, help="irradiance upper bound, W/m2")
    p.add_argument("--direction", nargs=2, default=["0", "360"], metavar=("START", "WIDTH"),
                   help="wind direction interval, clockwise from START over WIDTH, degrees")
    p.add_argument("--time", type=int, default=0, help="snapshot time, s")
    p.add_argument("--bus", nargs=2, action="append", required=True, metavar=("LOW", "HIGH"),
                   help="injection interval of a bus of the WSCC grid, MW")
    p = sub.add_parser("cases")
    p.add_argument("--random", type=int, default=200, help="random inputs for each export")
    p.add_argument("--seed", type=int, default=738)
    args = parser.parse_args()
    {"rate": rate_command, "short": short_command, "check": check_command,
     "assess": assess_command, "cases": cases_command}[args.command](args)


if __name__ == "__main__":
    main()
