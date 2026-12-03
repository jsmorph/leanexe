# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""The sliding-window pump's image for the ESP32-C3 in the RV32 model against exact fractions.

Usage: uv run tests/baremetal/pumpwin_model.py [CYCLES].  Each run of `rv32-windows pumpwin` runs
the image (tests/TestSupport/RV32/PumpWin.lean) in the model for CYCLES cycles (300 by default),
comparing every window with native Lean, and writes the lines on UART0 and the random numbers that
the step read.  The script checks every line "n C a,b,c d.dddd": the cycle numbers 1 to CYCLES in
order, the condition H for cycles 1 to 40, L for 41 to 80, and so on, the pattern that the cycle's
random number modulo 100 draws from the condition's column of the table against its cumulative
counts, and the posterior, the exact rational posterior of a leak given the last 32 patterns
(fewer at the start) with the prior 1/10, rounded to four places with ties upward.  The runs differ
in the timer: its count starts below 2 ^ 32, so that its low word wraps, and advances by 5,000,000,
16,000,000, or 64,000,000 counts at each update, so that cycles start every few polls, at every
poll, or back to back.  Every run must keep the gap between two chunks of an I2C transaction within
GAP instructions, as tests/baremetal/pump_model.py requires.  The script prints each run's counts
of instructions.
"""

import pathlib
import re
import subprocess
import sys
import tempfile
from fractions import Fraction

HEALTHY = (60, 9, 8, 2, 10, 4, 4, 3)
LEAKING = (15, 5, 4, 4, 20, 8, 8, 36)
W = 32
GAP = 400_000
LIMIT = 10**11


def draw(cond, r):
    x = r % 100
    column = HEALTHY if cond == "H" else LEAKING
    total = 0
    for p, c in enumerate(column):
        total += c
        if x < total:
            return p
    raise AssertionError(x)


def posterior(window):
    odds = Fraction(1, 9)
    for p in window:
        odds *= Fraction(LEAKING[p], HEALTHY[p])
    r = int(10000 * odds / (1 + odds) + Fraction(1, 2))
    return f"{r // 10000}.{r % 10000:04d}"


def check(name, cycles, start, tick, seed):
    with tempfile.TemporaryDirectory() as d:
        out = pathlib.Path(d) / "out"
        rng = pathlib.Path(d) / "rng"
        args = ["lake", "env", ".lake/build/bin/rv32-windows", "pumpwin", str(out), str(rng),
                str(cycles), str(start), str(tick), str(seed), str(LIMIT)]
        res = subprocess.run(args, capture_output=True, text=True, check=False)
        if res.returncode != 0:
            raise SystemExit(f"pumpwin_model: {name}: {res.stdout}{res.stderr}")
        lines = out.read_bytes().decode().splitlines()
        rngs = [int(x) for x in rng.read_text().split()]
    m = re.search(r"transaction: (\d+) instructions", res.stdout)
    if m is None or int(m.group(1)) > GAP:
        raise SystemExit(f"pumpwin_model: {name}: a gap between I2C chunks above {GAP}")
    if len(lines) < cycles or len(rngs) < len(lines):
        raise SystemExit(f"pumpwin_model: {name}: {len(lines)} lines and {len(rngs)} numbers")
    patterns = []
    for i, line in enumerate(lines, 1):
        n, cond, flags, post = line.split(" ")
        want_cond = "H" if (i - 1) // 40 % 2 == 0 else "L"
        p = draw(want_cond, rngs[i - 1])
        patterns.append(p)
        want = f"{i} {want_cond} {p >> 2 & 1},{p >> 1 & 1},{p & 1} {posterior(patterns[-W:])}"
        if line != want:
            raise SystemExit(f"pumpwin_model: {name}: line {i}: {line!r}, want {want!r}")
    print(f"pumpwin_model: {name}: {len(lines)} lines agree", flush=True)
    print(res.stdout, end="", flush=True)


def main():
    cycles = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    check("every few polls", cycles, 2**32 - 40_000_000, 5_000_000, 12345)
    check("every poll", 100, 2**32 - 40_000_000, 16_000_000, 777)
    check("back to back", 100, 0, 64_000_000, 2026)


if __name__ == "__main__":
    main()
