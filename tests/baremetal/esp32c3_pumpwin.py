"""The host's check of the ESP32-C3 board's sliding-window pump, the image of
tests/TestSupport/RV32/PumpWin.lean, started from reset.  It reads the lines that the board writes
on the serial port PORT at 115,200 baud, one each second, for CYCLES cycles, and checks every line
"n C a,b,c d.dddd": the cycle numbers 1, 2, 3, and so on in order, the condition H for cycles 1 to
40, L for 41 to 80, and so on, a pattern of three 0/1 flags, and the posterior, the exact rational
posterior of a leak given the last 32 patterns of the lines (fewer at the start) with the prior
1/10, rounded to four places with ties upward.  It also counts the patterns of each condition,
whose frequencies should follow the table's columns, and the time between lines, which should be 1
s.

It writes each line, the check, and the time since the previous line to OUTDIR/pumpwin.log, prints
the counts and the shortest and the longest time between lines, and exits with status 1 when a line
differs or none arrives within 3 s.
Usage: esp32c3_pumpwin.py PORT CYCLES OUTDIR"""
import os
import sys
import termios
import time
from fractions import Fraction

HEALTHY = (60, 9, 8, 2, 10, 4, 4, 3)
LEAKING = (15, 5, 4, 4, 20, 8, 8, 36)
W = 32

port, cycles, outdir = sys.argv[1], int(sys.argv[2]), sys.argv[3]
os.makedirs(outdir, exist_ok=True)

fd = os.open(port, os.O_RDWR | os.O_NOCTTY | os.O_NONBLOCK)
a = termios.tcgetattr(fd)
a[0] = a[1] = a[3] = 0
a[2] = termios.CS8 | termios.CREAD | termios.CLOCAL
a[4] = a[5] = termios.B115200
termios.tcsetattr(fd, termios.TCSANOW, a)
termios.tcflush(fd, termios.TCIOFLUSH)


def readline(timeout):
    buf = b""
    end = time.monotonic() + timeout
    while time.monotonic() < end:
        try:
            c = os.read(fd, 1)
            if c == b"\n":
                return buf.decode("ascii", "replace")
            buf += c
        except BlockingIOError:
            time.sleep(0.001)
    return None


def posterior(window):
    odds = Fraction(1, 9)
    for p in window:
        odds *= Fraction(LEAKING[p], HEALTHY[p])
    r = int(10000 * odds / (1 + odds) + Fraction(1, 2))
    return f"{r // 10000}.{r % 10000:04d}"


log = open(os.path.join(outdir, "pumpwin.log"), "w", buffering=1)
patterns = []
counts = {"H": [0] * 8, "L": [0] * 8}
bad = 0
gaps = []
last = None
for i in range(1, cycles + 1):
    line = readline(3.0)
    now = time.monotonic()
    if line is None:
        msg = "%4d no line within 3 s" % i
        print(msg, flush=True)
        log.write(msg + "\n")
        bad += 1
        break
    gap = None if last is None else now - last
    last = now
    if gap is not None:
        gaps.append(gap)
    fields = line.split(" ")
    ok = len(fields) == 4
    if ok:
        n, cond, flags, post = fields
        bits = flags.split(",")
        ok = (n == str(i) and cond == ("H" if (i - 1) // 40 % 2 == 0 else "L")
              and len(bits) == 3 and all(b in ("0", "1") for b in bits))
        if ok:
            p = int(bits[0]) * 4 + int(bits[1]) * 2 + int(bits[2])
            patterns.append(p)
            counts[cond][p] += 1
            ok = post == posterior(patterns[-W:])
    bad += not ok
    msg = "%4d %-28s %s %s" % (i, line, "ok" if ok else "DIFF",
                               "" if gap is None else "%.3f s" % gap)
    print(msg, flush=True)
    log.write(msg + "\n")
os.close(fd)
summary = "%d lines, %d differ; patterns under H %s, under L %s" % (
    len(patterns), bad, counts["H"], counts["L"])
if gaps:
    summary += "; between lines %.3f to %.3f s" % (min(gaps), max(gaps))
print(summary)
log.write(summary + "\n")
sys.exit(1 if bad else 0)
