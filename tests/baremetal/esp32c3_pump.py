"""The far end of the ESP32-C3 board's pump program (tests/TestSupport/RV32/Pump.lean), started
from reset.  It sends one line at a time on the serial port PORT at 115,200 baud, waits for the
reply, compares it with the exact rational posterior after every line, as tests/pump/check.py
does for the command, and records the time from the line's LF to the reply's LF.

MODE run: lines of random patterns from the seed SEED, a fifth of them with CRLF, up to the line
bound of 250, then one more line, whose reply must be the error line "line 251 is past the line
bound", and then one more, which must get no reply within 3 s.
MODE burst: as run, but the lines go out back to back in groups of 16, at most 112 bytes, which the
receive FIFO of 128 bytes holds, and the replies of a group are read after the whole group is sent,
so a line arrives while the display redraws the line before it.
MODE invalid: 5 lines of random patterns, then "1,2,0", whose reply must be "line 6 must contain
three comma-separated 0/1 flags", and then one more, which must get no reply within 3 s.
MODE bound: for the image pump-bound-esp32c3.bin, whose counts start at 249 lines of 0,0,0: the
line 0,0,0, whose reply is the posterior after 250 such lines, 0.0000, after the most costly line
measured in the model, then one more, whose reply must be the bound's error line.

It writes each line, its reply, and the time to OUTDIR/pump-MODE.log, prints the longest time, and
exits with status 1 when a reply differs.  In burst mode a time runs from the end of the group's
write to the reply.
Usage: esp32c3_pump.py PORT MODE SEED OUTDIR"""
import os
import pathlib
import random
import sys
import termios
import time

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "pump"))
from check import expected, row  # noqa: E402

BOUND = 250
INVALID = "must contain three comma-separated 0/1 flags"

port, mode, seed, outdir = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
os.makedirs(outdir, exist_ok=True)
rng = random.Random(seed)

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


log = open(os.path.join(outdir, "pump-%s.log" % mode), "w", buffering=1)
bad = 0
longest = 0.0


def send(i, text, want, timeout=5.0):
    global bad, longest
    os.write(fd, text.encode())
    t0 = time.monotonic()
    got = readline(timeout)
    dt = time.monotonic() - t0
    if got is not None:
        longest = max(longest, dt)
    ok = got == want
    bad += not ok
    msg = "%3d %-12r want %-48s got %-48s %s %.0f ms" % (i, text, want, got, "ok" if ok else "DIFF",
        1000 * dt)
    print(msg, flush=True)
    log.write(msg + "\n")


def burst(patterns):
    global bad, longest
    want = expected(patterns).splitlines()
    for g in range(0, len(patterns), 16):
        group = patterns[g:g + 16]
        text = "".join(row(p) + ("\r\n" if rng.random() < 0.2 else "\n") for p in group)
        os.write(fd, text.encode())
        t0 = time.monotonic()
        for i, w in enumerate(want[g:g + 16], g + 1):
            got = readline(10.0)
            dt = time.monotonic() - t0
            longest = max(longest, dt) if got is not None else longest
            ok = got == w
            bad += not ok
            msg = "%3d want %-48s got %-48s %s %.0f ms" % (i, w, got, "ok" if ok else "DIFF",
                1000 * dt)
            print(msg, flush=True)
            log.write(msg + "\n")


def run(patterns, start=()):
    want = expected(list(start) + patterns).splitlines()[len(start):]
    for i, (p, w) in enumerate(zip(patterns, want), len(start) + 1):
        ending = "\r\n" if rng.random() < 0.2 else "\n"
        send(i, row(p) + ending, w)


if mode == "run":
    patterns = [rng.randrange(8) for _ in range(BOUND)]
    run(patterns)
    send(BOUND + 1, "1,1,1\n", "line %d is past the line bound" % (BOUND + 1))
    send(BOUND + 2, "0,0,0\n", None, 3.0)
elif mode == "burst":
    patterns = [rng.randrange(8) for _ in range(BOUND)]
    burst(patterns)
    send(BOUND + 1, "1,1,1\n", "line %d is past the line bound" % (BOUND + 1))
    send(BOUND + 2, "0,0,0\n", None, 3.0)
elif mode == "invalid":
    patterns = [rng.randrange(8) for _ in range(5)]
    run(patterns)
    send(6, "1,2,0\n", "line 6 %s" % INVALID)
    send(7, "1,1,1\n", None, 3.0)
elif mode == "bound":
    run([0], start=[0] * (BOUND - 1))
    send(BOUND + 1, "0,0,0\n", "line %d is past the line bound" % (BOUND + 1))
else:
    raise SystemExit("esp32c3_pump: MODE is run, burst, invalid, or bound")
os.close(fd)
summary = "%s: %d replies differ; the longest reply took %.0f ms" % (mode, bad, 1000 * longest)
print(summary)
log.write(summary + "\n")
sys.exit(1 if bad else 0)
