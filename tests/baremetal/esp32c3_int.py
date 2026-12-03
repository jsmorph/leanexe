"""The far end of the ESP32-C3 board's integer-sum program (tests/TestSupport/RV32/IntSum.lean):
sends one line every 2 s on the serial port PORT, from a generator with the seed SEED that mixes
integers in [-20, 80], integers of up to 30 digits, negative ones, leading zeros, lines that are
not integers, and CRLF endings, and compares each reply with this file's model of the
specification: one trailing CR removed, an optional minus sign and one or more digits, the value
clipped to [0, 63], the count, and the sum modulo 64.  With CAMERA, a V4L2 device, it saves a frame
of the board every 10 lines in OUTDIR with ffmpeg.  It exits with status 1 when a reply differs.
Usage: esp32c3_int.py PORT LINES SEED OUTDIR [CAMERA]"""
import os, random, re, subprocess, sys, termios, time

port, nlines, seed, outdir = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
camera = sys.argv[5] if len(sys.argv) > 5 else None
os.makedirs(outdir, exist_ok=True)
rng = random.Random(seed)

def gen():
    r = rng.random()
    if r < 0.35:
        s = str(rng.randint(-20, 80))
    elif r < 0.45:
        s = str(rng.randint(64, 10**rng.randint(2, 30)))
    elif r < 0.52:
        s = "-" + str(rng.randint(1, 10**rng.randint(1, 25)))
    elif r < 0.60:
        s = rng.choice(["-0", "0", "00", "007", "063", "064", "-000", "18446744073709551616"])
    elif r < 0.75:
        s = rng.choice(["", "abc", "12a", "-", "+5", " 7", "1 2", "--1", "4-", "\r", "x\r", "1\r2"])
    else:
        s = str(rng.randint(-10, 70)) + "\r"
    return s

def ref(line, state):
    body = line[:-1] if line.endswith("\r") else line
    if re.fullmatch(r"-?[0-9]+", body):
        n = int(body)
        v = 0 if n < 0 else 63 if n > 63 else n
        state[0] += 1
        state[1] = (state[1] + v) % 64
        return "OK %d %d" % (state[0], state[1])
    return "ERR"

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
            time.sleep(0.002)
    return None

state = [0, 0]
bad = 0
log = open(os.path.join(outdir, "int.log"), "w", buffering=1)
for i in range(1, nlines + 1):
    t0 = time.monotonic()
    line = gen()
    os.write(fd, line.encode() + b"\n")
    want = ref(line, state)
    got = readline(1.5)
    ok = got == want
    bad += not ok
    msg = "%3d %-28r want %-14s got %-14s %s %.0f ms" % (i, line, want, got, "ok" if ok else "DIFF",
        1000 * (time.monotonic() - t0))
    print(msg, flush=True)
    log.write(msg + "\n")
    if camera and i % 10 == 0:
        f = os.path.join(outdir, "frame-%03d.jpg" % i)
        subprocess.run(["ffmpeg", "-hide_banner", "-loglevel", "error", "-f", "v4l2",
            "-input_format", "mjpeg", "-video_size", "1280x960", "-i", camera,
            "-vf", "select=gte(n\\,15)", "-frames:v", "1", "-y", f], timeout=30)
        log.write("frame %s after count %d sum %d\n" % (f, state[0], state[1]))
    time.sleep(max(0, 2 - (time.monotonic() - t0)))
os.close(fd)
summary = "%d lines, %d replies differ; final count %d sum %d" % (nlines, bad, state[0], state[1])
print(summary)
log.write(summary + "\n")
sys.exit(1 if bad else 0)
