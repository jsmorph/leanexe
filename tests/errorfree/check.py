# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""The exports of build/verified/errorfree.wasm against exact rational arithmetic.

Each call runs in build/tools/leanexe-wasmtime-host, whose session mode returns only words, so
every call is a process of its own, run in parallel, on the module that the host compiled once.
Every result is first compared bit for bit with the same algorithm evaluated in Python's binary64
arithmetic, which rounds to nearest, ties to even, with the software fused multiply-add replaced
by an exact rounding.  Then, on the inputs that meet each theorem's hypotheses, it checks with
Fractions:

- twoSum: for finite a and b with a + b and (a + b) - b finite, s is the nearest-even rounding of
  a + b, e is finite, and s + e = a + b;
- fastTwoSum: the same for a an integer multiple of the spacing of the binade of b;
- split: for finite x with |x| (2^27 + 1) below the overflow threshold, hi + lo = x, both finite,
  each an integer of fewer than 2^26 in magnitude times a power of two of exponent at least -1074,
  and |lo| 2^26 <= |x|;
- twoProduct and twoProductFma: for finite a and b with expo a + expo b >= -970 or a zero factor,
  splittings below the splitting bound, and |a b| (1 + 2^-26)^2 below the overflow threshold, p is
  the nearest-even rounding of a b, e is finite, and p + e = a b; below the exponent condition it
  checks |p + e - a b| <= 2 units of 2^-1074 for twoProduct and 1/2 unit for twoProductFma, and
  that twoProductFma gives p + e = a b exactly when a b is a multiple of 2^-1074;
- kahanSum: |s - sum x| <= (5/2 u + c n u^2) sum |x|, with c given by --kahan-c, 7 by default;
  for five terms, the result -0x1.0000000000004p+1 and an error of more than 2 u sum |x|, and for
  the family of 2m + 1 terms with m = 50, an error of more than 2.49 u sum |x|;
- sum2: |s - sum x| <= u |sum x| + gamma(n-1)^2 sum |x|;
- dot2: |s - x.y| <= u |x.y| + gamma(n)^2 sum |x_i y_i| + (1 + u) n (eta + gamma(n) ((gamma(n) + 1)
  2^-1075 + eta)), with eta given by --dot-allowance in units of 2^-1074, 2 by default, the error
  of Dekker's product;

where u = 2^-53 and gamma(k) = k u / (1 - k u).  The sums take random arrays, the adversarial
inputs of Kahan's summation, and ill-conditioned sums and dot products from the generator of Ogita,
Rump, and Oishi, section 6, with condition numbers from 1 to 10^30.

Usage: uv run tests/errorfree/check.py [--seed N] [--jobs N] [--scale N] [--kahan-c C]
[--dot-allowance K].  Needs the Wasmtime host and the module that `make emit-errorfree` writes."""

import argparse
import math
import random
import struct
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HOST = ROOT / 'build' / 'tools' / 'leanexe-wasmtime-host'
WASM = ROOT / 'build' / 'verified' / 'errorfree.wasm'
COMPILED = ROOT / 'build' / 'verified' / 'errorfree.cwasm'

U = F(1, 2 ** 53)
TINY = F(1, 2 ** 1074)
THRESHOLD = F(2 ** 1024 - 2 ** 970)
MAX_FINITE = F(2 ** 1024 - 2 ** 971)
SPLIT_FACTOR = 2 ** 27 + 1


def bits(x):
    return struct.unpack('<Q', struct.pack('<d', x))[0]


def flt(w):
    return struct.unpack('<d', struct.pack('<Q', w))[0]


def finite(x):
    return math.isfinite(x)


def pow2(e):
    return F(2) ** e


def floor_log2(a):
    """The exponent e with 2^e <= a < 2^(e+1), for a positive Fraction a."""
    e = a.numerator.bit_length() - a.denominator.bit_length()
    while pow2(e) > a:
        e -= 1
    while pow2(e + 1) <= a:
        e += 1
    return e


def rn(r):
    """The binary64 rounding of the Fraction r to nearest, ties to even, infinite from the overflow
    threshold on."""
    if r == 0:
        return 0.0
    sign = -1.0 if r < 0 else 1.0
    a = abs(r)
    q = max(floor_log2(a) - 52, -1074)
    m = a / pow2(q)
    n = m.numerator // m.denominator
    rest = m - n
    if rest > F(1, 2) or (rest == F(1, 2) and n % 2 == 1):
        n += 1
    v = n * pow2(q)
    if v >= 2 ** 1024:
        return sign * math.inf
    return sign * float(v)


def expo(r):
    a = abs(F(r))
    return -1022 if a < pow2(-1022) else floor_log2(a)


def ulp(r):
    return pow2(expo(r) - 52)


def bits26(x):
    """x is an integer of magnitude below 2^26 times 2^e with e >= -1074."""
    m = abs(F(x)) * 2 ** 1074
    assert m.denominator == 1
    m = m.numerator
    while m and m % 2 == 0:
        m //= 2
    return m < 2 ** 26


def same(x, y):
    """Equal bit patterns, or both NaN, since the host returns the canonical NaN."""
    return (math.isnan(x) and math.isnan(y)) or bits(x) == bits(y)


def gamma(k):
    return k * U / (1 - k * U)


# The program's algorithms in Python's binary64 arithmetic.

def two_sum(a, b):
    s = a + b
    a1 = s - b
    b1 = s - a1
    return s, (a - a1) + (b - b1)


def fast_two_sum(a, b):
    s = a + b
    return s, b - (s - a)


def split(x):
    g = 134217729.0 * x
    d = x - g
    hi = g + d
    return hi, x - hi


def fma(a, b, c):
    """IEEE 754's fusedMultiplyAdd with roundTiesToEven."""
    if math.isnan(a) or math.isnan(b) or math.isnan(c) or not (finite(a) and finite(b)):
        return a * b + c
    if not finite(c):
        return c
    r = F(a) * F(b) + F(c)
    if r == 0:
        return (a * b) + c
    return rn(r)


def two_product(a, b):
    p = a * b
    ah, al = split(a)
    bh, bl = split(b)
    t1 = ah * bh - p
    t2 = t1 + ah * bl
    t3 = t2 + al * bh
    return p, t3 + al * bl


def two_product_fma(a, b):
    p = a * b
    return p, fma(a, b, -p)


def kahan_sum(xs):
    s, c = 0.0, 0.0
    for x in xs:
        y = x - c
        t = s + y
        c = (t - s) - y
        s = t
    return s


def sum2(xs):
    p, s = 0.0, 0.0
    for x in xs:
        p, q = two_sum(p, x)
        s = s + q
    return p + s


def dot2(xs, ys):
    p, s = 0.0, 0.0
    for i, x in enumerate(xs):
        h, r = two_product(x, ys[i] if i < len(ys) else 0.0)
        p, q = two_sum(p, h)
        s = s + (q + r)
    return p + s


# Inputs.

def random_float(rng, emin=-1074, emax=1023):
    """A finite float of a random sign, an exponent in [emin, emax], and a random significand,
    with few significant bits one time in four."""
    e = rng.randint(emin, emax)
    m = rng.getrandbits(52) | (1 << 52)
    if rng.random() < 0.25:
        m &= ~((1 << rng.randint(20, 52)) - 1)
        m |= 1 << 52
    x = math.ldexp(m, e - 52)
    if not finite(x):
        x = flt(0x7FEFFFFFFFFFFFFF)
    return -x if rng.random() < 0.5 else x


def special_floats():
    return [0.0, -0.0, 1.0, -1.0, 0.5, 3.0, flt(1), flt(0x800FFFFFFFFFFFFF),
            flt(0x0010000000000000), flt(0x7FEFFFFFFFFFFFFF), flt(0xFFEFFFFFFFFFFFFE),
            flt(0x7FE0000000000000), 2.0 ** -53, 3 * 2.0 ** -53, 2.0 ** 53, -(2.0 ** 53) + 1,
            1 + 2.0 ** -52, flt(0x7E3FFFFFFBFFFFFF), -3 * 2.0 ** 970, 2.0 ** -1022 * 1.5,
            math.inf, -math.inf, math.nan]


def near_pairs(rng, n):
    """Pairs whose sums cancel or tie: b next to -a, b a small multiple of a's spacing."""
    out = []
    for _ in range(n):
        a = random_float(rng)
        k = rng.choice([0, 1, 2, 3])
        b = -a
        for _ in range(k):
            b = math.nextafter(b, rng.choice([math.inf, -math.inf]))
        out.append((a, b))
        sp = ulp(a)
        out.append((a, float(sp / 2) if sp / 2 >= TINY else a))
        out.append((a, rng.choice([1, -1, 3, -3]) * float(sp / 2) if sp / 2 >= TINY else -a))
    return out


def gen_dot(rng, n, cond):
    """Ogita, Rump, and Oishi's generator of ill-conditioned dot products (their section 6): half
    the pairs with random exponents up to log2(cond) / 2, the other half chosen to cancel the
    exact partial dot product down to decreasing exponents, in random order."""
    b = math.log2(cond)
    n2 = max(n // 2, 1)
    ex = [round(rng.random() * b / 2) for _ in range(n2)]
    ex[0] = round(b / 2) + 1
    ex[-1] = 0
    xs = [(2 * rng.random() - 1) * 2.0 ** e for e in ex]
    ys = [(2 * rng.random() - 1) * 2.0 ** e for e in ex]
    m = n - n2
    for i in range(m):
        e = round(b / 2 * (1 - i / max(m - 1, 1)))
        x = (2 * rng.random() - 1) * 2.0 ** e
        if x == 0:
            x = 1.0
        partial = sum((F(p) * F(q) for p, q in zip(xs, ys)), F(0))
        y = rn((F(2 * rng.random() - 1) * F(2) ** e - partial) / F(x))
        xs.append(x)
        ys.append(y)
    order = list(range(n))
    rng.shuffle(order)
    return [xs[i] for i in order], [ys[i] for i in order]


def gen_sum(rng, n, cond):
    """An ill-conditioned sum of n floats: the error-free split of the products of an
    ill-conditioned dot product of n / 2 pairs into their rounded values and errors."""
    xs, ys = gen_dot(rng, max(n // 2, 2), cond)
    out = []
    for x, y in zip(xs, ys):
        p = x * y
        r = F(x) * F(y) - F(p)
        e = rn(r)
        assert F(e) == r
        out += [p, e]
    rng.shuffle(out)
    return out


KAHAN_HARD = [
    ['0x1.6177e7ef2a258p-41', '0x1.46dbfd1ac932fp-60', '0x1.00da1513494edp-1',
     '0x1.0bb5339ee01a5p-19'],
    ['0x1.5d0cc99c1ec8bp-28', '0x1.01f696639fc2ep-5', '0x1.820ec5d3f3459p-57'],
    ['-0x1.941fc26082ed7p-56', '-0x1.a69373b2ef654p-19', '0x1.011af16eb7bbep-4',
     '-0x1.3b71a23d5bd31p-33', '0x1.b0d13b7fbbf3ap-41'],
    ['0x1.0p-1', '0x1.4000000000001p-52', '0x1.0p+0', '0x1.0000000000001p-53'],
]

# Five terms whose sum by Kahan's method is -0x1.0000000000004p+1, an error of
# 2.2499999999999984 u sum |x|, beyond the leading term 2u of the bound that the request gives.
KAHAN_FIVE = ['0x1.fffffffffffffp-55', '-0x1.0000000000006p-1', '-0x1.0000000000001p-54',
              '-0x1.0000000000003p+0', '-0x1.fffffffffffffp-2']
KAHAN_FIVE_SUM = '-0x1.0000000000004p+1'


def kahan_family(m, h):
    """2m + 1 terms whose error approaches 5/2 u sum |x| as m and h grow."""
    xs = [math.ldexp(1.0, -m - 53)]
    for j in range(m, 1, -1):
        xs.append(math.ldexp(1.0, -j) + math.ldexp(1.0, -j - 51))
        xs.append(-(math.ldexp(1.0, -j - 53) + math.ldexp(1.0, -j - 53 - h)))
    xs += [0.5 + math.ldexp(1.0, -52), math.ldexp(1.0, -m) - math.ldexp(1.0, -53)]
    return xs


# The host.

def call(export, kind, args):
    out = subprocess.run([str(HOST), 'call', str(COMPILED), export, kind, *args],
                         capture_output=True, text=True)
    if out.returncode != 0:
        raise RuntimeError(f'{export} {args}: {out.stderr.strip()}')
    return [flt(int(w)) for w in out.stdout.split()]


def arg_f(x):
    return f'f64:{bits(x)}'


def arg_a(xs):
    return 'array-u64:' + ','.join(str(bits(x)) for x in xs)


class Report:
    def __init__(self):
        self.failures = []
        self.counts = {}
        self.worst = {}

    def count(self, name):
        self.counts[name] = self.counts.get(name, 0) + 1

    def ratio(self, name, r):
        self.worst[name] = max(self.worst.get(name, F(0)), r)

    def fail(self, message):
        self.failures.append(message)


def check_pairs(report, pool, pairs):
    jobs = []
    for a, b in pairs:
        for export in ('twoSum', 'fastTwoSum', 'twoProduct', 'twoProductFma'):
            jobs.append((export, a, b, pool.submit(call, export, 'list:f64,f64',
                                                   [arg_f(a), arg_f(b)])))
    emul = {'twoSum': two_sum, 'fastTwoSum': fast_two_sum, 'twoProduct': two_product,
            'twoProductFma': two_product_fma}
    for export, a, b, job in jobs:
        s, e = job.result()
        es, ee = emul[export](a, b)
        if not (same(s, es) and same(e, ee)):
            report.fail(f'{export}({a.hex()}, {b.hex()}) = ({s.hex()}, {e.hex()}), '
                        f'binary64 gives ({es.hex()}, {ee.hex()})')
            continue
        if not (finite(a) and finite(b)):
            continue
        exact_sum = F(a) + F(b)
        exact_prod = F(a) * F(b)
        if export == 'twoSum':
            if not (finite(a + b) and finite((a + b) - b)):
                report.count('twoSum outside the hypotheses')
                continue
            ok = finite(s) and finite(e) and F(s) == F(rn(exact_sum)) and F(s) + F(e) == exact_sum
            report.count('twoSum')
        elif export == 'fastTwoSum':
            if not (finite(a + b) and (F(a) / ulp(b)).denominator == 1):
                report.count('fastTwoSum outside the hypotheses')
                continue
            ok = finite(s) and finite(e) and F(s) == F(rn(exact_sum)) and F(s) + F(e) == exact_sum
            report.count('fastTwoSum')
        else:
            if not finite(a * b):
                continue
            zero = a == 0 or b == 0
            exponent = zero or expo(a) + expo(b) >= -970
            fits = (abs(F(a)) * SPLIT_FACTOR < THRESHOLD and abs(F(b)) * SPLIT_FACTOR < THRESHOLD
                    and abs(exact_prod) * (1 + F(1, 2 ** 26)) ** 2 < THRESHOLD)
            if export == 'twoProductFma':
                fits = True
            if not fits:
                report.count(f'{export} outside the overflow conditions')
                continue
            if not exponent:
                allowance = F(2) if export == 'twoProduct' else F(1, 2)
                err = abs(F(s) + F(e) - exact_prod) / TINY if finite(s) and finite(e) else None
                if err is not None:
                    report.ratio(f'{export} error below the exponent condition, units of 2^-1074',
                                 err)
                report.count(f'{export} below the exponent condition')
                if err is None or F(s) != F(rn(exact_prod)) or err > allowance:
                    report.fail(f'{export}({a.hex()}, {b.hex()}) = ({s.hex()}, {e.hex()}) exceeds '
                                f'{allowance} units of 2^-1074')
                    continue
                on_grid = (exact_prod / TINY).denominator == 1
                if on_grid:
                    report.count(f'{export} below the exponent condition, a b on the grid')
                    if err == 0:
                        report.count(f'{export} below the exponent condition, a b on the grid, '
                                     'exact')
                if export == 'twoProductFma' and (err == 0) != on_grid:
                    report.fail(f'{export}({a.hex()}, {b.hex()}) = ({s.hex()}, {e.hex()}): '
                                f'exact {err == 0}, a b on the grid of 2^-1074 {on_grid}')
                continue
            ok = finite(s) and finite(e) and F(s) == F(rn(exact_prod)) and F(s) + F(e) == exact_prod
            report.count(export)
        if not ok:
            report.fail(f'{export}({a.hex()}, {b.hex()}) = ({s.hex()}, {e.hex()}) is not exact')


def check_split(report, pool, xs):
    jobs = [(x, pool.submit(call, 'split', 'list:f64,f64', [arg_f(x)])) for x in xs]
    for x, job in jobs:
        hi, lo = job.result()
        ehi, elo = split(x)
        if not (same(hi, ehi) and same(lo, elo)):
            report.fail(f'split({x.hex()}) = ({hi.hex()}, {lo.hex()}), binary64 gives '
                        f'({ehi.hex()}, {elo.hex()})')
            continue
        if not finite(x) or abs(F(x)) * SPLIT_FACTOR >= THRESHOLD:
            report.count('split outside the hypotheses')
            continue
        report.count('split')
        if not (finite(hi) and finite(lo) and F(hi) + F(lo) == F(x) and bits26(hi) and bits26(lo)
                and abs(F(lo)) * 2 ** 26 <= abs(F(x))):
            report.fail(f'split({x.hex()}) = ({hi.hex()}, {lo.hex()}) is not a splitting')


def condition(xs):
    s = sum((F(x) for x in xs), F(0))
    a = sum((abs(F(x)) for x in xs), F(0))
    return a / abs(s) if s else None


def check_sums(report, pool, arrays, kahan_c):
    jobs = []
    for xs in arrays:
        for export in ('kahanSum', 'sum2'):
            jobs.append((export, xs, pool.submit(call, export, 'f64', [arg_a(xs)])))
    for export, xs, job in jobs:
        (r,) = job.result()
        er = (kahan_sum if export == 'kahanSum' else sum2)(xs)
        if not same(r, er):
            report.fail(f'{export} of {len(xs)} elements = {r.hex()}, binary64 gives {er.hex()}')
            continue
        n = len(xs)
        s = sum((F(x) for x in xs), F(0))
        a = sum((abs(F(x)) for x in xs), F(0))
        if not finite(r):
            report.fail(f'{export} of {len(xs)} elements is not finite')
            continue
        err = abs(F(r) - s)
        if export == 'kahanSum':
            bound = (F(5, 2) * U + kahan_c * n * U * U) * a
            if a:
                report.ratio('kahanSum error / (u sum |x|)', err / (U * a))
        else:
            bound = U * abs(s) + gamma(max(n - 1, 0)) ** 2 * a
        report.count(export)
        if bound:
            report.ratio(f'{export} error / bound', err / bound)
        if err > bound:
            report.fail(f'{export} of {n} elements: error {float(err):.3e} exceeds the bound '
                        f'{float(bound):.3e}')


def check_kahan_examples(report, pool):
    """The five terms give their stated sum and an error above 2 u sum |x|, and the family of
    2m + 1 terms with m = 50 errs by more than 2.49 u sum |x|."""
    five = [float.fromhex(h) for h in KAHAN_FIVE]
    family = kahan_family(50, 52)
    jobs = [(name, xs, pool.submit(call, 'kahanSum', 'f64', [arg_a(xs)]))
            for name, xs in (('five terms', five), ('family of 101 terms', family))]
    for name, xs, job in jobs:
        (r,) = job.result()
        s = sum((F(x) for x in xs), F(0))
        a = sum((abs(F(x)) for x in xs), F(0))
        ratio = abs(F(r) - s) / (U * a)
        report.ratio(f'kahanSum error / (u sum |x|) on the {name}', ratio)
        if name == 'five terms':
            if r != float.fromhex(KAHAN_FIVE_SUM) or ratio <= 2:
                report.fail(f'kahanSum of the five terms = {r.hex()}, '
                            f'error {float(ratio)} u sum |x|')
        elif ratio <= F(249, 100):
            report.fail(f'kahanSum of the {name}: error {float(ratio)} u sum |x|')


def check_dots(report, pool, pairs, allowance):
    jobs = [(xs, ys, pool.submit(call, 'dot2', 'f64', [arg_a(xs), arg_a(ys)]))
            for xs, ys in pairs]
    for xs, ys, job in jobs:
        (r,) = job.result()
        er = dot2(xs, ys)
        if not same(r, er):
            report.fail(f'dot2 of {len(xs)} elements = {r.hex()}, binary64 gives {er.hex()}')
            continue
        n = len(xs)
        yv = [ys[i] if i < len(ys) else 0.0 for i in range(n)]
        d = sum((F(x) * F(y) for x, y in zip(xs, yv)), F(0))
        a = sum((abs(F(x) * F(y)) for x, y in zip(xs, yv)), F(0))
        if not finite(r):
            report.fail(f'dot2 of {n} elements is not finite')
            continue
        err = abs(F(r) - d)
        eta = allowance * TINY
        g = gamma(n)
        bound = U * abs(d) + g ** 2 * a + (1 + U) * n * (eta + g * ((g + 1) * TINY / 2 + eta))
        report.count('dot2')
        if bound:
            report.ratio('dot2 error / bound', err / bound)
        if err > bound:
            report.fail(f'dot2 of {n} elements: error {float(err):.3e} exceeds the bound '
                        f'{float(bound):.3e}')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--seed', type=int, default=20261202)
    parser.add_argument('--jobs', type=int, default=6)
    parser.add_argument('--scale', type=int, default=1)
    parser.add_argument('--kahan-c', type=F, default=F(7))
    parser.add_argument('--dot-allowance', type=F, default=F(2))
    args = parser.parse_args()
    rng = random.Random(args.seed)
    k = args.scale
    report = Report()

    specials = special_floats()
    pairs = [(a, b) for a in specials for b in specials]
    pairs += [(random_float(rng), random_float(rng)) for _ in range(200 * k)]
    pairs += [(random_float(rng, -60, 60), random_float(rng, -60, 60)) for _ in range(200 * k)]
    pairs += [(random_float(rng, -1074, -1000), random_float(rng, -1074, -1000))
              for _ in range(60 * k)]
    pairs += [(random_float(rng, 960, 1023), random_float(rng, 960, 1023)) for _ in range(60 * k)]
    pairs += [(random_float(rng, -540, -480), random_float(rng, -540, -480)) for _ in range(60 * k)]
    pairs += near_pairs(rng, 60 * k)
    # products below the exponent condition that are multiples of 2^-1074
    for _ in range(100 * k):
        b1, b2 = rng.randint(1, 26), rng.randint(1, 26)
        r = rng.randint(0, 105 - b1 - b2)
        e1 = rng.randint(-1074, 0)
        e2 = -1074 + r - e1
        m1 = (1 << (b1 - 1)) | rng.getrandbits(b1 - 1) | 1
        m2 = (1 << (b2 - 1)) | rng.getrandbits(b2 - 1) | 1
        pairs.append((rng.choice([1, -1]) * math.ldexp(m1, e1),
                      rng.choice([1, -1]) * math.ldexp(m2, e2)))
    # a an integer multiple of the spacing of b's binade, of either magnitude
    for _ in range(150 * k):
        b = random_float(rng, -1074, 1000)
        m = rng.choice([rng.randint(-2 ** 20, 2 ** 20), rng.getrandbits(60), rng.getrandbits(52)])
        a = float(m * ulp(b)) if abs(m * ulp(b)) < MAX_FINITE else 0.0
        if F(a) == m * ulp(b):
            pairs.append((a, b))

    split_inputs = specials + [random_float(rng) for _ in range(300 * k)]
    bound = flt(0x7E3FFFFFFC000000)
    for x in [bound, -bound]:
        y = x
        for _ in range(4):
            y = math.nextafter(y, 0.0)
            split_inputs.append(y)
        split_inputs += [x, math.nextafter(x, math.copysign(math.inf, x))]
    split_inputs += [random_float(rng, -1074, -1023) for _ in range(60 * k)]
    split_inputs += [math.ldexp(rng.getrandbits(rng.randint(1, 53)), rng.randint(-1074, 940))
                     for _ in range(60 * k)]

    arrays = [[], [1.0], [-0.0], [flt(1)], [1.0, -1.0], [1.0, 2.0 ** -53, 2.0 ** -53],
              [1e100, 1.0, -1e100, 1.0]]
    arrays += [[float.fromhex(h) for h in hs] for hs in KAHAN_HARD + [KAHAN_FIVE]]
    arrays += [kahan_family(m, h) for m, h in ((2, 1), (10, 20), (40, 40), (50, 52))]
    for n in (2, 5, 17, 100, 400):
        for _ in range(4 * k):
            arrays.append([random_float(rng, -30, 30) for _ in range(n)])
            arrays.append([abs(random_float(rng, -60, 0)) for _ in range(n)])
            arrays.append([random_float(rng, -1074, 900) for _ in range(n)])
    conds = [1.0, 1e5, 1e10, 1e15, 1e20, 1e25, 1e30]
    conditions = []
    for n in (6, 20, 100, 500):
        for c in conds:
            for _ in range(k):
                xs = gen_sum(rng, n, c)
                arrays.append(xs)
                cn = condition(xs)
                if cn is not None:
                    conditions.append(cn)
    dots = []
    dot_conditions = []
    for n in (3, 10, 50, 200, 500):
        for c in conds:
            for _ in range(k):
                xs, ys = gen_dot(rng, n, c)
                dots.append((xs, ys))
                d = sum((F(x) * F(y) for x, y in zip(xs, ys)), F(0))
                a = sum((abs(F(x) * F(y)) for x, y in zip(xs, ys)), F(0))
                if d:
                    dot_conditions.append(2 * a / abs(d))
    for n in (0, 1, 4, 30):
        for _ in range(3 * k):
            xs = [random_float(rng, -500, 500) for _ in range(n)]
            ys = [random_float(rng, -500, 500) for _ in range(n)]
            dots += [(xs, ys), (xs, ys[: max(n - 1, 0)]), (xs, ys + [1.0])]
            us = [random_float(rng, -540, -500) for _ in range(n)]
            dots.append((us, us))

    subprocess.run([str(HOST), 'compile', str(WASM), str(COMPILED)], check=True)
    with ThreadPoolExecutor(args.jobs) as pool:
        check_pairs(report, pool, pairs)
        check_split(report, pool, split_inputs)
        check_sums(report, pool, arrays, args.kahan_c)
        check_kahan_examples(report, pool)
        check_dots(report, pool, dots, args.dot_allowance)

    for name in sorted(report.counts):
        print(f'{report.counts[name]:7d} {name}')
    for name in sorted(report.worst):
        print(f'largest {name}: {float(report.worst[name]):.6g}')
    if conditions:
        print(f'condition numbers of the generated sums: {float(min(conditions)):.3g} to '
              f'{float(max(conditions)):.3g}')
    if dot_conditions:
        print(f'condition numbers of the generated dot products: {float(min(dot_conditions)):.3g} '
              f'to {float(max(dot_conditions)):.3g}')
    for message in report.failures[:50]:
        print('FAIL', message)
    print(f'{len(report.failures)} failures')
    sys.exit(1 if report.failures else 0)


if __name__ == '__main__':
    main()
