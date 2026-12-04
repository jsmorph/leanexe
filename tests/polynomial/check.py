# /// script
# requires-python = ">=3.12"
# ///
"""The polynomial module against exact rational arithmetic.

Calls the exports of build/verified/polynomial.wasm in the Wasmtime host and compares each result with the exact value that Python's fractions compute from the binary64
inputs: Horner's value and the derivative against the bounds of horner_master and
hornerDeriv_master, compensated Horner against the bound of compHorner_master, also on the expanded
(x - 1)^n and (x - 2)^n near their roots, with the relative errors of Horner's rule and of
compensated Horner by condition number, Clenshaw's sum against the bound of clenshaw_master, and the interval forms
against the range of the polynomial on the interval, which the values at the ends and at the real
critical points give, the critical points isolated by Sturm sequences to a width of 2^-80 relative
to the interval.  Each bound is checked when the result is finite, and finiteness is checked when
the theorem's condition on the inputs holds.  Prints the largest ratio of an error to its bound
for each kind of case and the median widths of the two interval forms relative to the range.
Usage: uv run tests/polynomial/check.py HOST MODULE.  Fails on any violated bound, enclosure, or
finiteness."""
import concurrent.futures
import math
import random
import struct
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

U = Fraction(1, 2**53)
ETA = Fraction(1, 2**1075)
THRESHOLD = Fraction(2**1024 - 2**970)


def bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]


def unbits(w: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", w))[0]


def gamma(k: int) -> Fraction:
    return k * U / (1 - k * U)


def finite(x: float) -> bool:
    return math.isfinite(x)


class Session:
    """Calls of the module's exports, collected and run with the host's `call` mode, four at a
    time, on the module that the host compiles once to MODULE with the suffix .cwasm."""

    def __init__(self, host: str, module: str):
        self.host, self.module = host, str(Path(module).with_suffix(".cwasm"))
        subprocess.run([host, "compile", module, self.module], check=True)
        self.calls: list[list[str]] = []

    def call(self, name: str, coeffs: list[float], scalars: list[tuple[str, int]], kind: str):
        array = "array-u64:" + ",".join(str(bits(c)) for c in coeffs)
        args = [array] + [f"{k}:{v}" for k, v in scalars]
        self.calls.append([self.host, "call", self.module, name, kind] + args)
        return len(self.calls) - 1

    def run(self) -> list[list[int]]:
        def one(command):
            out = subprocess.run(command, capture_output=True, text=True, check=True).stdout
            return [int(w) for w in out.split()]
        with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
            return list(pool.map(one, self.calls))


def horner_exact(a: list[Fraction], x: Fraction) -> tuple[Fraction, Fraction]:
    p, d = Fraction(0), Fraction(0)
    for c in reversed(a):
        d = d * x + p
        p = p * x + c
    return p, d


def chebyshev_exact(c: list[Fraction], x: Fraction) -> Fraction:
    total, t0, t1 = Fraction(0), Fraction(1), x
    for k, ck in enumerate(c):
        tk = t0 if k == 0 else t1
        total += ck * tk
        if k >= 1:
            t0, t1 = t1, 2 * x * t1 - t0
    return total


def horner_bounds(a: list[float], x: float):
    """The bounds of horner_master and hornerDeriv_master and their finiteness conditions."""
    n = max(len(a) - 1, 0)
    ax = abs(Fraction(x))
    w = max(Fraction(1), ax)
    m = [abs(Fraction(c)) for c in a]
    value = gamma(2 * n) * sum(mi * ax**i for i, mi in enumerate(m)) + \
        (1 + gamma(2 * n)) * ETA * sum(ax**j for j in range(n))
    deriv = gamma(max(2 * n - 1, 0)) * sum(i * mi * ax**(i - 1) for i, mi in enumerate(m) if i > 0) + \
        (1 + gamma(2 * n)) * ETA * sum((j + 2) * ax**j for j in range(n))
    inputs_finite = all(finite(c) for c in a) and finite(x)
    value_ok = inputs_finite and (1 + gamma(2 * n)) * (
        sum(mi * w**i for i, mi in enumerate(m)) + ETA * sum(w**j for j in range(n))) < THRESHOLD
    deriv_ok = inputs_finite and (1 + gamma(2 * n)) * (
        sum((i + 1) * mi * w**i for i, mi in enumerate(m)) +
        ETA * sum((j + 2) * w**j for j in range(n))) < THRESHOLD
    return value, deriv, value_ok, deriv_ok


def comp_bound(a: list[float], x: float):
    """The bound of compHorner_master without its term u |p(x)|, and its conditions."""
    n = max(len(a) - 1, 0)
    ax = abs(Fraction(x))
    w = max(Fraction(1), ax)
    m = [abs(Fraction(c)) for c in a]
    g = gamma(2 * n)
    bound = g * g * sum(mi * ax**i for i, mi in enumerate(m)) + \
        (1 + g) * Fraction(1, 2**1071) * sum(ax**j for j in range(n))
    ok = all(finite(c) for c in a) and finite(x) and ax <= 2**996 and \
        (1 + g) * (sum(mi * w**i for i, mi in enumerate(m)) + ETA * sum(w**j for j in range(n))) <= 2**996
    return bound, ok


def clenshaw_bound(c: list[float]):
    n = max(len(c) - 1, 0)
    s = sum(abs(Fraction(ck)) for ck in c)
    return (6 * n * n + 3) * U * s + 2 * (n + 1) * ETA, (n + 1) * s <= 2**1020


def derivative(p: list[Fraction]) -> list[Fraction]:
    return [i * p[i] for i in range(1, len(p))]


def strip(p: list[Fraction]) -> list[Fraction]:
    while p and p[-1] == 0:
        p = p[:-1]
    return p


def remainder(p: list[Fraction], q: list[Fraction]) -> list[Fraction]:
    p = p[:]
    while len(p) >= len(q) and p:
        f = p[-1] / q[-1]
        shift = len(p) - len(q)
        for i, qi in enumerate(q):
            p[shift + i] -= f * qi
        p = strip(p[:-1])
    return p


def sturm(p: list[Fraction]) -> list[list[Fraction]]:
    seq = [strip(p), strip(derivative(p))]
    while seq[-1] and len(seq[-1]) > 1:
        r = remainder(seq[-2], seq[-1])
        if not r:
            break
        seq.append([-c / r[-1] for c in r])
    return [s for s in seq if s]


def evalp(p: list[Fraction], x: Fraction) -> Fraction:
    v = Fraction(0)
    for c in reversed(p):
        v = v * x + c
    return v


def sign_changes(seq: list[list[Fraction]], x: Fraction) -> int:
    signs = [s for s in (evalp(q, x) for q in seq) if s != 0]
    return sum(1 for u, v in zip(signs, signs[1:]) if (u > 0) != (v > 0))


def roots(p: list[Fraction], lo: Fraction, hi: Fraction, tol: Fraction) -> list[Fraction]:
    """Points within `tol` of each distinct real root of `p` in `(lo, hi]`, by Sturm's theorem."""
    p = strip(p)
    if len(p) <= 1:
        return []
    seq = sturm(p)
    found, stack = [], [(lo, hi)]
    while stack:
        a, b = stack.pop()
        count = sign_changes(seq, a) - sign_changes(seq, b)
        if count == 0:
            continue
        if b - a <= tol:
            found.append((a + b) / 2)
            continue
        m = (a + b) / 2
        stack += [(a, m), (m, b)]
    return found


def poly_range(a: list[Fraction], lo: Fraction, hi: Fraction) -> tuple[Fraction, Fraction]:
    """Values of `p` at the ends of `[lo, hi]` and near each critical point inside: their least and
    largest values bound the range from inside, within the variation of `p` over `tol`."""
    tol = max(hi - lo, Fraction(1, 2**1074)) / 2**80
    points = [lo, hi] + [r for r in roots(derivative(a), lo, hi, tol) if lo <= r <= hi]
    values = [evalp(a, t) for t in points]
    return min(values), max(values)


def random_float(rng: random.Random, spread: int) -> float:
    return rng.uniform(-1, 1) * 2.0 ** rng.randint(-spread, spread)


def main():
    host, module = sys.argv[1], sys.argv[2]
    rng = random.Random(20261202)
    session = Session(host, module)
    horner_cases, cheb_cases, interval_cases = [], [], []

    points = [0.0, -0.0, 1.0, -1.0, 0.5, 2.0, -3.25, 5e-324, 1e-310, -2.5e-320, 1e10, 1e100, 1e300]
    polys = [[]] + [[random_float(rng, 4) for _ in range(d + 1)] for d in range(65)]
    polys += [[random_float(rng, 40) for _ in range(d + 1)] for d in (3, 8, 17, 33, 64)]
    polys += [[math.comb(n, i) * (-1) ** (n - i) * 1.0 for i in range(n + 1)] for n in (2, 3, 5, 8, 12, 20)]
    polys += [[(-2.0) ** (n - i) * math.comb(n, i) for i in range(n + 1)] for n in (4, 9)]
    polys += [[1e-310 * rng.uniform(-1, 1) for _ in range(6)], [1e300, -1e300, 1e300, 2.0]]
    for a in polys:
        xs = points + [rng.uniform(-2, 2) for _ in range(4)]
        if len(a) > 2 and a[0] in (1.0, -1.0) and all(float(c).is_integer() for c in a):
            xs += [1.0 + k * 2.0 ** -20 for k in (-3, -1, 1, 2)] + [1.0 + k * 2.0 ** -40 for k in (-1, 1)]
            xs += [-1.0 + k * 2.0 ** -20 for k in (-1, 1)]
        for x in xs:
            horner_cases.append((a, x, session.call("horner", a, [("f64", bits(x))], "f64"),
                                 session.call("hornerDeriv", a, [("f64", bits(x))], "list:f64,f64"),
                                 session.call("compHorner", a, [("f64", bits(x))], "f64")))

    ill_cases = []
    ill_rng = random.Random(20091208)
    for root in (1, 2):
        for n in (3, 5, 7, 10, 13, 16, 20, 25, 30, 36, 42):
            a = [math.comb(n, i) * float((-root) ** (n - i)) for i in range(n + 1)]
            for k in range(2, 53, 2):
                for sign in (1, -1):
                    x = root + sign * ill_rng.uniform(0.5, 1) * 2.0 ** -k
                    ill_cases.append((a, x, session.call("horner", a, [("f64", bits(x))], "f64"),
                                      session.call("compHorner", a, [("f64", bits(x))], "f64")))

    cheb_points = [-1.0, 1.0, 0.0, -0.0, 0.5, -0.75, 1e-310] + [rng.uniform(-1, 1) for _ in range(6)]
    series = [[], [3.0]] + [[0.5 ** k for k in range(n)] for n in (5, 20, 60)]
    series += [[1.0] * n for n in (5, 20, 60)] + [[(-1.0) ** k for k in range(n)] for n in (7, 33)]
    series += [[random_float(rng, 6) for _ in range(n)] for n in (2, 9, 30, 65)]
    for c in series:
        for x in cheb_points:
            cheb_cases.append((c, x, session.call("clenshaw", c, [("f64", bits(x))], "f64")))

    widths = [0.0, 2.0 ** -40, 2.0 ** -20, 2.0 ** -10, 2.0 ** -4, 0.25, 1.0]
    for degree in (1, 2, 3, 5, 8, 12):
        for _ in range(4):
            a = [random_float(rng, 2) for _ in range(degree + 1)]
            for width in widths:
                center = rng.uniform(-1.5, 1.5)
                lo, hi = center - width / 2, center + width / 2
                args = [("i64", 0), ("f64", bits(lo)), ("f64", bits(hi))]
                interval_cases.append(("random", width, a, lo, hi, session.call("hornerI", a, args, "list:i64,f64,f64"),
                                       session.call("centered", a, args, "list:i64,f64,f64"),
                                       session.call("hornerDerivI", a, args, "list:i64,f64,f64,i64,f64,f64")))
    for n in (3, 5, 8):
        a = [math.comb(n, i) * (-1) ** (n - i) * 1.0 for i in range(n + 1)]
        for width in widths:
            args = [("i64", 0), ("f64", bits(1.0 - width / 3)), ("f64", bits(1.0 + 2 * width / 3))]
            interval_cases.append(("(x - 1)^n", width, a, 1.0 - width / 3, 1.0 + 2 * width / 3,
                                   session.call("hornerI", a, args, "list:i64,f64,f64"),
                                   session.call("centered", a, args, "list:i64,f64,f64"),
                                   session.call("hornerDerivI", a, args, "list:i64,f64,f64,i64,f64,f64")))

    results = session.run()
    failures = []
    worst = {"value": Fraction(0), "derivative": Fraction(0), "clenshaw": Fraction(0),
             "compensated": Fraction(0)}

    def check_comp(a, x, got):
        bound, ok = comp_bound(a, x)
        if ok and not finite(got):
            failures.append(f"compHorner not finite under the condition at {a} {x}")
        if ok and finite(got):
            p, _ = horner_exact([Fraction(c) for c in a], Fraction(x))
            err = abs(Fraction(got) - p)
            total = U * abs(p) + bound
            if err > total:
                failures.append(f"compHorner error {float(err)} above {float(total)} at {a} {x}")
            elif total > 0:
                worst["compensated"] = max(worst["compensated"], err / total)

    for a, x, hv, hd, hc in horner_cases:
        check_comp(a, x, unbits(results[hc][0]))
        y = unbits(results[hv][0])
        yd, dd = (unbits(w) for w in results[hd])
        value_bound, deriv_bound, value_ok, deriv_ok = horner_bounds(a, x)
        if results[hv][0] != results[hd][0]:
            failures.append(f"hornerDeriv's value differs from horner's at {a} {x}")
        if finite(x) and all(finite(c) for c in a):
            p, d = horner_exact([Fraction(c) for c in a], Fraction(x))
            for kind, got, exact, bound in (("value", y, p, value_bound), ("derivative", dd, d, deriv_bound)):
                if finite(got):
                    err = abs(Fraction(got) - exact)
                    if err > bound:
                        failures.append(f"horner {kind} error {float(err)} above {float(bound)} at {a} {x}")
                    elif bound > 0:
                        worst[kind] = max(worst[kind], err / bound)
        if value_ok and not finite(y):
            failures.append(f"horner not finite under the condition at {a} {x}")
        if deriv_ok and not (finite(yd) and finite(dd)):
            failures.append(f"hornerDeriv not finite under the condition at {a} {x}")

    for c, x, k in cheb_cases:
        y = unbits(results[k][0])
        bound, ok = clenshaw_bound(c)
        if finite(y) and finite(x) and abs(x) <= 1:
            err = abs(Fraction(y) - chebyshev_exact([Fraction(ck) for ck in c], Fraction(x)))
            if err > bound:
                failures.append(f"clenshaw error {float(err)} above {float(bound)} at {c} {x}")
            elif bound > 0:
                worst["clenshaw"] = max(worst["clenshaw"], err / bound)
        if ok and abs(x) <= 1 and finite(x) and not finite(y):
            failures.append(f"clenshaw not finite under the condition at {c} {x}")

    ratios: dict[tuple[str, float], list[tuple[float, float]]] = {}
    for label, width, a, lo, hi, kh, kc, kd in interval_cases:
        q = [Fraction(c) for c in a]
        rmin, rmax = poly_range(q, Fraction(lo), Fraction(hi))
        dmin, dmax = poly_range(derivative(q) or [Fraction(0)], Fraction(lo), Fraction(hi))
        forms = [("hornerI", results[kh], rmin, rmax), ("centered", results[kc], rmin, rmax),
                 ("hornerDerivI value", results[kd][:3], rmin, rmax),
                 ("hornerDerivI derivative", results[kd][3:], dmin, dmax)]
        widths_here = []
        for name, (status, l, h), emin, emax in forms:
            if status != 0:
                failures.append(f"{name} rejected [{lo}, {hi}] for {a}")
                continue
            if Fraction(unbits(l)) > emin or Fraction(unbits(h)) < emax:
                failures.append(f"{name} does not enclose the range on [{lo}, {hi}] for {a}")
            widths_here.append(Fraction(unbits(h)) - Fraction(unbits(l)))
        if len(widths_here) >= 2 and rmax > rmin:
            ratios.setdefault((label, width), []).append((float(widths_here[0] / (rmax - rmin)),
                                                   float(widths_here[1] / (rmax - rmin))))

    print(f"horner and hornerDeriv: {len(horner_cases)} cases, largest error over bound "
          f"{float(worst['value']):.3g} for the value and {float(worst['derivative']):.3g} for the derivative")
    conditioned: dict[int, list[tuple[float, float]]] = {}
    for a, x, kh, kc in ill_cases:
        yh, yc = unbits(results[kh][0]), unbits(results[kc][0])
        check_comp(a, x, yc)
        p, _ = horner_exact([Fraction(c) for c in a], Fraction(x))
        if p == 0 or not (finite(yh) and finite(yc)):
            continue
        cond = sum(abs(Fraction(c)) * abs(Fraction(x)) ** i for i, c in enumerate(a)) / abs(p)
        decade = min(int(math.floor(math.log10(cond.numerator) - math.log10(cond.denominator))) // 4 * 4, 40)
        conditioned.setdefault(decade, []).append(
            (float(min(abs(Fraction(yh) - p) / abs(p), 1)), float(min(abs(Fraction(yc) - p) / abs(p), 1))))
    print(f"compHorner: {len(horner_cases) + len(ill_cases)} cases, largest error over bound "
          f"{float(worst['compensated']):.3g}")
    print("compHorner on (x - 1)^n and (x - 2)^n near the root: median relative error by condition "
          "number, 1 for an error of at least |p(x)|")
    for decade in sorted(conditioned):
        r = conditioned[decade]
        hm = sorted(e[0] for e in r)[len(r) // 2]
        cm = sorted(e[1] for e in r)[len(r) // 2]
        span = f"1e{decade} to 1e{decade + 4}" if decade < 40 else "1e40 and above"
        print(f"  condition {span}: horner {hm:.3g}, compHorner {cm:.3g} ({len(r)} cases)")
    print(f"clenshaw: {len(cheb_cases)} cases, largest error over bound {float(worst['clenshaw']):.3g}")
    print(f"interval forms: {len(interval_cases)} cases; median width over the range's width")
    for label, width in sorted(ratios):
        r = ratios[(label, width)]
        hm = sorted(x[0] for x in r)[len(r) // 2]
        cm = sorted(x[1] for x in r)[len(r) // 2]
        print(f"  {label}, operand width {width:.3g}: hornerI {hm:.6g}, centered {cm:.6g} "
              f"({len(r)} cases)")
    for f in failures[:20]:
        print(f)
    sys.exit(1 if failures else 0)


main()
