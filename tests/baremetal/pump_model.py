# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""The pump's image for the ESP32-C3 in the RV32 model against exact fractions.

Usage: uv run tests/baremetal/pump_model.py [--long].  Each case writes its input lines to a file,
runs `rv32-windows pump` on them, which compares every window with native Lean, and compares the
bytes written to UART0 with the exact rational posterior after every line, as
tests/pump/check.py does for the command, or with the error line that the program writes at an
invalid line or at a line past the bound.  The far end offers every input byte at once, so the
lines arrive back to back while the display's driver redraws.  Every case must keep the gap
between two chunks of an I2C transaction, the time in which I2C0 holds SCL low, within GAP
instructions: 400,000 take 24 ms at 20 MHz for the 1.21 cycles an instruction of the board's
line at the bound (711 ms for 11,793,456 instructions), under the controller's timeout of 32.8 ms.
A case may start from the counts of earlier lines, which the image's initial state then holds.  --long adds a run to the line bound from no counts:
100 lines of 1,1,1 and 151 of 0,0,0.  The script prints each case's counts of instructions and
the most instructions of a window that computes a line.
"""

import pathlib
import random
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "pump"))
from check import expected, row  # noqa: E402

BOUND = 250
INVALID = "must contain three comma-separated 0/1 flags"
GAP = 400_000
LIMIT = 10**11


def packed(patterns):
    counts = [0] * 8
    for p in patterns:
        counts[p] += 1
    c0 = sum(counts[i] << (16 * i) for i in range(4))
    c1 = sum(counts[4 + i] << (16 * i) for i in range(4))
    return c0, c1


def run(text, start=()):
    with tempfile.TemporaryDirectory() as d:
        src = pathlib.Path(d) / "in"
        dst = pathlib.Path(d) / "out"
        src.write_bytes(text.encode())
        args = ["lake", "env", ".lake/build/bin/rv32-windows", "pump", str(src), str(dst),
                str(LIMIT)]
        if start:
            args += [str(c) for c in packed(start)]
        res = subprocess.run(args, capture_output=True, text=True, check=False)
        if res.returncode != 0:
            raise SystemExit(f"pump_model: {res.stdout}{res.stderr}")
        m = re.search(r"transaction: (\d+) instructions", res.stdout)
        if m is None or int(m.group(1)) > GAP:
            raise SystemExit(f"pump_model: a gap between I2C chunks above {GAP}: {res.stdout}")
        return dst.read_bytes().decode(), res.stdout


def most_lf(report):
    m = re.search(r"the most (\d+)", report)
    return int(m.group(1)) if m else 0


def gap(report):
    m = re.search(r"transaction: (\d+) instructions", report)
    return int(m.group(1)) if m else 0


def check(name, patterns, ending="\n", start=()):
    text = "".join(row(p) + ending for p in patterns)
    got, report = run(text, start)
    want = expected(list(start) + patterns).splitlines(keepends=True)[len(start):]
    if len(start) + len(patterns) > BOUND:
        want = want[:BOUND - len(start)] + [f"line {BOUND + 1} is past the line bound\n"]
    if got != "".join(want):
        raise SystemExit(f"pump_model: {name}: got {got[-120:]!r}, want {''.join(want)[-120:]!r}")
    print(f"pump_model: {name}: {len(want)} lines agree; lines computed in up to "
          f"{most_lf(report)} instructions, gaps between I2C chunks up to {gap(report)}",
          flush=True)
    return got.splitlines(), report


def main():
    long = "--long" in sys.argv[1:]
    got, report = run("")
    assert got == "", got
    print(report, end="", flush=True)
    assert check("sample", [4, 7, 0])[0] == ["0.1818", "0.7273", "0.4000"]
    assert check("tie", [0, 1, 7])[0][-1] == "0.1563"
    check("crlf", list(range(8)), ending="\r\n")
    replay = [7] * 20 + [0] * 36
    assert check("replay", replay)[0][-1] == check("reversed", replay[::-1])[0][-1] == "0.0827"
    rng = random.Random(20261202)
    check("back to back", [rng.randrange(8) for _ in range(40)])
    for invalid in ("", "1,0", "1,2,0", "1,0,0,0", "1, 0,0", "low,slow,odd", "1,0,0\r\r"):
        got, _ = run(f"1,0,0\n{invalid}\n1,1,1\n")
        assert got == f"0.1818\nline 2 {INVALID}\n", (invalid, got)
    print("pump_model: invalid lines: the error line for line 2, and no more output", flush=True)
    got, _ = run("0,0,0\n")
    assert got == "0.0270\n", got
    for p in (0, 4, 7):
        _, report = check(f"bound {p}", [p, p], start=[p] * (BOUND - 1))
        print(report, end="", flush=True)
    if long:
        check("long", [7] * 100 + [0] * 151)


if __name__ == "__main__":
    main()
