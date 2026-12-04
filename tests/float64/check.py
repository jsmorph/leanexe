# /// script
# requires-python = ">=3.12"
# dependencies = ["mpmath==1.3.0"]
# ///
"""The compiled modules of the rounding and exponent functions, the remainders, hypot, cbrt,
sincos, the logistic function, log1pexp, and logsumexp, called in the Wasmtime host and compared
with references computed exactly in Python: with integers and fractions for the exact functions,
with integer square and cube roots for hypot and cbrt, and with mpmath at 60 digits for sincos,
the logistic function, log1pexp, and logsumexp.  The exact functions must equal their references
bit for bit; hypot, cbrt, and sincos must lie within one representable step of the nearest double
of the exact value, the logistic function within five, and log1pexp within seven, and logsumexp
within (2 n + 8) / 2 ^ 53 + |L| / 2 ^ 53 of L and within two steps where |L| >= 2 n + 8, the bounds
that the theorems state.  It prints the largest distance of each function and exits with an error
at the first result outside its bound.
Each call runs in a process of the host's call mode, four at a time, on the module that the host
compiled once with its compile mode.
Usage: uv run tests/float64/check.py.  Needs build/tools/leanexe-wasmtime-host and the modules
build/verified/NAME.wasm that make emit-NAME writes."""
import functools
import math
import random
import struct
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction

import mpmath

mpmath.mp.dps = 60
HOST = "build/tools/leanexe-wasmtime-host"
NAN = 0x7FF8000000000000
TOP = 0x7FEFFFFFFFFFFFFF


def bits(x):
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def flt(b):
    return struct.unpack("<d", struct.pack("<Q", b))[0]


def nearest(q):
    """The bits of the double nearest to the rational q, ties to even, and an infinity from the
    overflow threshold 2 ^ 1024 - 2 ^ 970 on, the midpoint between the largest finite double and
    2 ^ 1024."""
    if q == 0:
        return 0
    negative = q < 0
    q = abs(q)
    e = q.numerator.bit_length() - q.denominator.bit_length()
    if q < Fraction(2) ** e:
        e -= 1
    # q lies in [2 ^ e, 2 ^ (e + 1)); the spacing is 2 ^ (e - 52), at least 2 ^ -1074
    k = max(e - 52, -1074)
    scaled = q / Fraction(2) ** k
    n = scaled.numerator // scaled.denominator
    rest = scaled - n
    if rest > Fraction(1, 2) or (rest == Fraction(1, 2) and n % 2 == 1):
        n += 1
    value = Fraction(n) * Fraction(2) ** k
    if value >= Fraction(2) ** 1024:
        b = 0x7FF0000000000000
    else:
        b = bits(float(value))
    return b | (1 << 63) if negative else b


def mp_nearest(v):
    """The bits of the double nearest to the mpmath value v, from its sign, significand, and
    exponent; a magnitude below 2 ^ -1080 rounds to zero and one above 2 ^ 1030 to infinity."""
    if mpmath.isnan(v):
        return NAN
    if mpmath.isinf(v):
        return 0x7FF0000000000000 if v > 0 else 0xFFF0000000000000
    sign, man, exp, _ = mpmath.mpf(v)._mpf_
    top = int(man).bit_length() + int(exp)
    if top < -1080:
        return (1 << 63) if sign else 0
    if top > 1030:
        return 0xFFF0000000000000 if sign else 0x7FF0000000000000
    q = Fraction(int(man)) * Fraction(2) ** int(exp)
    return nearest(-q if sign else q)


def position(b):
    return -(b & 0x7FFFFFFFFFFFFFFF) if b >> 63 else b


def steps(a, b):
    """The number of doubles between the bits a and b, 0 for two NaNs, None for one."""
    na, nb = math.isnan(flt(a)), math.isnan(flt(b))
    if na or nb:
        return 0 if na and nb else None
    return abs(position(a) - position(b))


@functools.cache
def precompiled(name):
    """build/verified/name.cwasm, the module build/verified/name.wasm compiled once by the host."""
    path = f"build/verified/{name}.cwasm"
    subprocess.run([HOST, "compile", f"build/verified/{name}.wasm", path], check=True)
    return path


def session(name, calls):
    """The results of the calls (export, args, kind) of build/verified/name.wasm, each in a process
    of the host's call mode, where each argument is ("f", bits), ("i", word), or ("a", list of
    words) and kind is the host's result kind."""
    module = precompiled(name)

    def one(call):
        export, args, kind = call
        spec = [f"f64:{v}" if k == "f" else f"i64:{v}" if k == "i" else
                "array-u64:" + ",".join(map(str, v)) for k, v in args]
        run = subprocess.run([HOST, "call", module, export, kind, *spec],
                             capture_output=True, text=True)
        if run.returncode != 0:
            sys.exit(f"{name} {export} {spec}: the host failed: {run.stderr.strip()}")
        return list(map(int, run.stdout.split()))
    with ThreadPoolExecutor(max_workers=4) as pool:
        return list(pool.map(one, calls))


rng = random.Random(20261203)


def hashed(count, lo=0, span=2047):
    """count doubles with random fractions, biased exponents from lo to lo + span - 1, and both
    signs."""
    out = []
    for _ in range(count):
        e = lo + rng.randrange(span)
        b = (e << 52) | rng.getrandbits(52) | (rng.getrandbits(1) << 63)
        out.append(b)
    return out


SPECIALS = [0, 1 << 63, 1, (1 << 63) | 1, 0x000FFFFFFFFFFFFF, 0x0010000000000000, TOP,
            TOP | (1 << 63), 0x7FF0000000000000, 0xFFF0000000000000, NAN] + \
    [bits(v) for v in (0.5, -0.5, 1.5, -1.5, 2.5, -2.5, 0.49999999999999994, 4503599627370495.5,
                       4503599627370496.0, 9007199254740991.0, 1.0, -1.0, 3.0, 1e300, -1e300)]


def finite(b):
    return (b >> 52) & 0x7FF != 0x7FF


def frac(b):
    return Fraction(flt(b))


def zero_like(b):
    return b & (1 << 63)


worst = {}


def record(name, d, bound):
    if d is None or d > bound:
        sys.exit(f"fail: {name}: distance {d} beyond {bound}")
    worst[name] = max(worst.get(name, 0), d)


def check_rounding():
    xs = SPECIALS + hashed(800) + hashed(800, 1000, 80) + [bits(k / 2) for k in range(-201, 202)]
    fns = {
        "floor": math.floor, "ceil": math.ceil,
        "trunc": lambda q: math.trunc(q),
        "round": lambda q: math.floor(q + Fraction(1, 2)) if q >= 0 else math.ceil(q - Fraction(1, 2)),
        "rint": lambda q: round(q),
    }
    calls = []
    for x in xs:
        for name in fns:
            calls.append((name, [("f", x)], "f64"))
        calls += [("frexp", [("f", x)], "list:f64,i64"), ("ilogb", [("f", x)], "i64"),
                  ("logb", [("f", x)], "f64")]
    out = iter(session("rounding", calls))
    for x in xs:
        for name, f in fns.items():
            got = next(out)[0]
            if not finite(x):
                want = NAN if math.isnan(flt(x)) else x
            else:
                n = f(frac(x))
                want = zero_like(x) if n == 0 else bits(float(n))
            if got != want:
                sys.exit(f"fail: {name} at bits {x}: {got}, the reference {want}")
        fr = next(out)
        il = next(out)[0]
        lb = next(out)[0]
        if not finite(x) or flt(x) == 0:
            wf, wk = (NAN if math.isnan(flt(x)) else x), 0
            wi = (2 ** 31 - 1) if not finite(x) else (2 ** 64 - 2 ** 31 + 1)
            wl = NAN if math.isnan(flt(x)) else (0x7FF0000000000000 if not finite(x) else 0xFFF0000000000000)
        else:
            m, k = math.frexp(flt(x))
            wf, wk = bits(m), k % 2 ** 64
            wi = (k - 1) % 2 ** 64
            wl = bits(float(k - 1))
        if fr != [wf, wk] or il != wi or lb != wl:
            sys.exit(f"fail: frexp, ilogb, or logb at bits {x}: {fr} {il} {lb}, "
                     f"the references {[wf, wk]} {wi} {wl}")
    record("floor ceil trunc round rint frexp ilogb logb", 0, 0)
    exps = [0, 1, -1, 52, -52, 53, 1023, 1024, -1022, -1023, -1074, -1075, -1076, 2046, -2046,
            2098, -2098, 2 ** 31 - 1, -2 ** 31, 2 ** 63 - 1, -2 ** 63]
    xs2 = SPECIALS + hashed(250)
    calls = [(f, [("f", x), ("i", n % 2 ** 64)], "f64") for x in xs2 for n in exps
             for f in ("ldexp", "scalbn")]
    ys = SPECIALS + hashed(2000)
    calls += [("copysign", [("f", x), ("f", y)], "f64") for x in xs2[:60] for y in ys[:30]]
    out = iter(session("rounding", calls))
    for x in xs2:
        for n in exps:
            if not finite(x) or flt(x) == 0:
                want = NAN if math.isnan(flt(x)) else x
            else:
                want = nearest(frac(x) * Fraction(2) ** max(-3000, min(3000, n)))
            for f in ("ldexp", "scalbn"):
                got = next(out)[0]
                if got != want:
                    sys.exit(f"fail: {f} at bits {x} and {n}: {got}, the reference {want}")
    for x in xs2[:60]:
        for y in ys[:30]:
            got = next(out)[0]
            want = NAN if math.isnan(flt(x)) else (x & ~(1 << 63)) | (y & (1 << 63))
            if got != want:
                sys.exit(f"fail: copysign at bits {x} {y}: {got}, the reference {want}")
    record("ldexp scalbn copysign", 0, 0)


def check_remainder():
    xs = SPECIALS + hashed(300)
    ys = SPECIALS + hashed(100)
    pairs = [(x, y) for x in xs[:40] for y in ys[:30]] + \
        [(a, b) for a, b in zip(hashed(1500), hashed(1500))] + \
        [(a, b) for a, b in zip(hashed(1500, 1010, 30), hashed(1500, 1015, 8))] + \
        [(bits(2 * k + 1.0), bits(2.0)) for k in range(300)] + [(TOP, 1), (TOP, bits(3.0))]
    calls = []
    for x, y in pairs:
        calls += [("fmod", [("f", x), ("f", y)], "f64"), ("remainder", [("f", x), ("f", y)], "f64"),
                  ("remquo", [("f", x), ("f", y)], "list:f64,i64")]
    out = iter(session("remainder", calls))
    for x, y in pairs:
        fm, rm, rq = next(out)[0], next(out)[0], next(out)
        fx, fy = flt(x), flt(y)
        if math.isnan(fx) or math.isnan(fy) or math.isinf(fx) or fy == 0:
            wf = wr = NAN
            wq = 0
        elif math.isinf(fy):
            wf = wr = x
            wq = 0
        else:
            q = frac(x) / frac(y)
            t = math.trunc(q)
            r = frac(x) - t * frac(y)
            wf = zero_like(x) if r == 0 else bits(float(r))
            n = round(q)
            r2 = frac(x) - n * frac(y)
            wr = zero_like(x) if r2 == 0 else bits(float(r2))
            a = abs(n) % 2 ** 31
            wq = (a if (x >> 63) == (y >> 63) else -a) % 2 ** 64
        if fm != wf or rm != wr or rq != [wr, wq]:
            sys.exit(f"fail: remainders at bits {x} {y}: {fm} {rm} {rq}, the references "
                     f"{wf} {wr} {[wr, wq]}")
    record("fmod remainder remquo", 0, 0)


def isqrt_nearest(n, e):
    """The bits of the double nearest to sqrt(n) * 2 ^ e."""
    k = max(0, 64 - n.bit_length() // 2)
    m = n << (2 * k)
    r = math.isqrt(m)
    v = 2 * r + (0 if r * r == m else 1)
    return nearest(Fraction(v) * Fraction(2) ** (e - k - 1))


def icbrt(n):
    x = 1 << (n.bit_length() // 3 + 1)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            break
        x = y
    while x * x * x > n:
        x -= 1
    return x


def check_hypot_cbrt():
    pairs = list(zip(hashed(4000), hashed(4000))) + \
        list(zip(hashed(3000, 1000, 40), hashed(3000, 1000, 40))) + \
        [(x, y) for x in SPECIALS for y in SPECIALS]
    # pairs whose sqrt(x^2 + y^2) lies next to the overflow threshold, the midpoint M between the
    # largest finite double and 2^1024
    m2 = ((2 ** 54 - 1) * 2 ** 970) ** 2
    for k in range(400):
        xb = TOP - k
        d = m2 - int(frac(xb)) ** 2
        yb = bits(float(math.isqrt(d)))
        pairs += [(xb, yb - 1), (xb, yb), (xb, yb + 1)]
    out = session("hypot", [("hypot", [("f", x), ("f", y)], "f64") for x, y in pairs])
    spurious = 0
    for (x, y), (got,) in zip(pairs, out):
        fx, fy = flt(x), flt(y)
        if math.isinf(fx) or math.isinf(fy):
            want = 0x7FF0000000000000
        elif math.isnan(fx) or math.isnan(fy):
            want = NAN
        else:
            a, b = frac(x), frac(y)
            s = a * a + b * b
            if s == 0:
                want = 0
            else:
                # s = num / 4 ^ j with an integer num
                j = 0
                while s.denominator > 1:
                    s *= 4
                    j += 1
                want = isqrt_nearest(int(s), -j)
        record("hypot", steps(got, want), 1)
        if got == 0x7FF0000000000000 and want != 0x7FF0000000000000:
            spurious += 1
    worst["hypot results +inf where the reference is finite"] = spurious
    xs = SPECIALS + hashed(5000) + [bits(float(k ** 3)) for k in range(1, 1000)]
    out = session("cbrt", [("cbrt", [("f", x)], "f64") for x in xs])
    for x, (got,) in zip(xs, out):
        fx = flt(x)
        if math.isnan(fx):
            want = NAN
        elif math.isinf(fx) or fx == 0:
            want = x
        else:
            q = abs(frac(x))
            j = 0
            while q.denominator > 1 or j % 3:
                q *= 2
                j += 1
            n = int(q)
            k = max(0, 64 - n.bit_length() // 3)
            m = n << (3 * k)
            r = icbrt(m)
            v = 2 * r + (0 if r ** 3 == m else 1)
            want = nearest((-1 if fx < 0 else 1) * Fraction(v) * Fraction(2) ** (-(j // 3) - k - 1))
        record("cbrt", steps(got, want), 1)


def check_sincos():
    xs = SPECIALS + hashed(2500, 993, 1054) + [bits(k * 0.01) for k in range(1500)]
    out = session("sincos", [("sincos", [("f", x)], "list:f64,f64") for x in xs])
    for x, (s, c) in zip(xs, out):
        fx = flt(x)
        if not finite(x):
            if s != NAN or c != NAN:
                sys.exit(f"fail: sincos at bits {x}: {s} {c}")
            continue
        v = mpmath.mpf(frac(x).numerator) / frac(x).denominator
        with mpmath.workdps(60 + max(0, int(abs(math.log10(abs(fx)))) if fx != 0 else 0)):
            ws, wc = mp_nearest(mpmath.sin(v)), mp_nearest(mpmath.cos(v))
        record("sincos", max(steps(s, ws), steps(c, wc)), 1)


def check_logsumexp():
    xs = SPECIALS + hashed(2000) + hashed(2000, 900, 140) + \
        [bits(-760.0 + k * 0.38) for k in range(4001)]
    calls = [(f, [("f", x)], "f64") for x in xs for f in ("logistic", "log1pexp")]
    out = iter(session("logsumexp", calls))
    for x in xs:
        lg, lp = next(out)[0], next(out)[0]
        fx = flt(x)
        if math.isnan(fx):
            if lg != NAN or lp != NAN:
                sys.exit(f"fail: logistic or log1pexp at a NaN: {lg} {lp}")
            continue
        if math.isinf(fx):
            wg = bits(1.0) if fx > 0 else 0
            wp = x if fx > 0 else 0
        else:
            v = mpmath.mpf(frac(x).numerator) / frac(x).denominator
            wg = mp_nearest(1 / (1 + mpmath.exp(-v)))
            wp = mp_nearest(mpmath.log1p(mpmath.exp(v)))
        record("logistic", steps(lg, wg), 5)
        record("log1pexp", steps(lp, wp), 7)
    arrays = []
    for i in range(600):
        lo, hi = [(-1, 1), (-50, 50), (-1000, 1000), (700, 710), (-1e300, 1e300)][i % 5]
        arrays.append([bits(rng.uniform(lo, hi)) for _ in range(i % 64 + 1)])
    for n in range(2, 100):
        arrays.append([bits(-math.log(n))] * n)
    arrays.append([bits(rng.uniform(-50, 50)) for _ in range(4096)])
    out = session("logsumexp", [("logsumexp", [("a", a)], "f64") for a in arrays])
    ratio = 0.0
    for a, (got,) in zip(arrays, out):
        vals = [mpmath.mpf(frac(b).numerator) / frac(b).denominator for b in a]
        m = max(vals)
        with mpmath.workdps(60 + 310):
            L = m + mpmath.log(mpmath.fsum(mpmath.exp(v - m) for v in vals))
        n = len(a)
        err = abs(mpmath.mpf(frac(got).numerator) / frac(got).denominator - L)
        bound = (2 * n + 8 + abs(L)) / mpmath.mpf(2) ** 53
        if err > bound:
            sys.exit(f"fail: logsumexp of {n} elements: {got}, L = {L}")
        ratio = max(ratio, float(err / bound))
        if abs(L) >= 2 * n + 8:
            record("logsumexp steps", steps(got, mp_nearest(L)), 2)
    worst["logsumexp error / bound"] = ratio


check_rounding()
check_remainder()
check_hypot_cbrt()
check_sincos()
check_logsumexp()
for name, d in worst.items():
    print(f"{name}: {d}")
