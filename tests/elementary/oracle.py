# /// script
# requires-python = ">=3.12"
# dependencies = ["mpmath==1.3.0"]
# ///
"""The interval elementary functions of build/verified/libelementary.wasm against exact ranges.

Standard input holds case lines NAME|EXPORT|RESULT|ARGS|EXPECTED, as the case executable
verified-cases-elementary prints them; the check reads those of `libelementary`.  The Wasmtime
host compiles the module once.  For each line the check calls the export in the host, reads the
result's status and ends, and computes with mpmath at 60 digits the exact range of the function
over the operands: the values at the ends and, where the function is not monotone, at the
critical points inside (0 for `cosh`, the even powers, and `hypot`; the corners of the box for
`pow` and `atan2`).

A result with status 0 must contain the exact range, comparing each binary64 end exactly with the
60-digit value.  The status must follow the rules of the functions: a rejected or empty operand
gives a rejection (status 1); an operand that leaves the domain gives a rejection; an operand
within the domain whose exact range lies within 2^1000 in magnitude gives an accepted result,
with the exceptions that the functions' own tests allow, `tan` on an operand of width above 1.5
and `pown` with an exponent above 2^53 in magnitude, whose accepted results must still contain
the range; and the set operations follow their rules of the empty set.  The report gives, for each
export, the accepted cases and the widths of the results relative to the exact ranges: the
largest distance of an end from the exact range in units in the last place of the exact end, and
for exact ranges wider than `2^-1000` the largest ratio of the result's width to the exact width.

Usage: uv run tests/elementary/oracle.py <CASES, as `make elementary` runs it.
Needs build/tools/leanexe-wasmtime-host and build/verified/libelementary.wasm.
"""
import concurrent.futures
import math
import struct
import subprocess
import sys

from mpmath import mp, mpf

mp.dps = 60

HOST = "build/tools/leanexe-wasmtime-host"
MODULE = "build/verified/libelementary.wasm"
COMPILED = "build/verified/libelementary.cwasm"
BIG = mpf(2) ** 1000


def f64(word):
    return struct.unpack("<d", struct.pack("<Q", int(word)))[0]


def call(export, result, args):
    """The status and the words of the ends of the module's result."""
    run = subprocess.run([HOST, "call", COMPILED, export, result, *args.split()],
                         capture_output=True, text=True)
    if run.returncode != 0:
        raise RuntimeError(f"{export} {args}: {run.stderr.strip()}")
    words = run.stdout.replace("[", " ").replace("]", " ").replace(",", " ").split()
    return int(words[0]), int(words[1]), int(words[2])


def operands(args):
    """Intervals (status, lo word, hi word) and a trailing Int64, from the argument words."""
    words = [w.split(":")[1] for w in args.split()]
    ivs = [(int(words[i]), int(words[i + 1]), int(words[i + 2]))
           for i in range(0, len(words) - len(words) % 3, 3)]
    n = None
    if len(words) % 3 == 1:
        n = int(words[-1])
        n = n - 2 ** 64 if n >= 2 ** 63 else n
    return ivs, n


def real(iv):
    return iv[0], f64(iv[1]), f64(iv[2])


def proper(iv):
    """An accepted interval of finite ordered ends, which contains a real."""
    s, lo, hi = real(iv)
    return s == 0 and math.isfinite(lo) and math.isfinite(hi) and lo <= hi


def ulp(v):
    v = abs(v)
    if v == 0 or v < mpf(2) ** -1022:
        return mpf(2) ** -1074
    return mpf(2) ** (int(mp.floor(mp.log(v, 2))) - 52)


def erfc(t):
    """mpmath's erfc, whose series test overflows for large arguments; beyond 30 in magnitude,
    `exp(-t²)/(t√π)` lies within a relative 1/(2t²) of the tail."""
    if t > 30:
        return mp.exp(-t * t) / (t * mp.sqrt(mp.pi))
    if t < -30:
        return 2 - erfc(-t)
    return mp.erfc(t)


def erf(t):
    return 1 - erfc(t) if abs(t) > 30 else mp.erf(t)


class Reject(Exception):
    """The operand leaves the domain: the result must be a rejection."""


class Allowed(Exception):
    """The function's own test may reject the operand; a rejection is no failure."""


def monotone(f, lo, hi):
    a, b = f(mpf(lo)), f(mpf(hi))
    return min(a, b), max(a, b)


def even_range(f, lo, hi):
    a, b = f(mpf(lo)), f(mpf(hi))
    top = max(a, b)
    if lo <= 0 <= hi:
        return f(mpf(0)), top
    return min(a, b), top


def unary(name, lo, hi):
    if name == "expI":
        return monotone(mp.exp, lo, hi)
    if name == "expm1I":
        return monotone(mp.expm1, lo, hi)
    if name == "exp2I":
        return monotone(lambda t: mpf(2) ** t, lo, hi)
    if name == "exp10I":
        return monotone(lambda t: mpf(10) ** t, lo, hi)
    if name == "log1pI":
        if lo <= -1:
            raise Reject
        return monotone(mp.log1p, lo, hi)
    if name in ("log2I", "log10I"):
        if lo <= 0:
            raise Reject
        base = 2 if name == "log2I" else 10
        return monotone(lambda t: mp.log(t, base), lo, hi)
    if name == "atanI":
        return monotone(mp.atan, lo, hi)
    if name in ("asinI", "acosI"):
        if lo < -1 or hi > 1:
            raise Reject
        return monotone(mp.asin if name == "asinI" else mp.acos, lo, hi)
    if name == "sinhI":
        return monotone(mp.sinh, lo, hi)
    if name == "coshI":
        return even_range(mp.cosh, lo, hi)
    if name == "tanhI":
        return monotone(mp.tanh, lo, hi)
    if name == "erfI":
        return monotone(erf, lo, hi)
    if name == "erfcI":
        return monotone(erfc, lo, hi)
    if name == "tanI":
        # The pole above lo and the reduction of each end need digits beyond the magnitude.
        digits = 60 + int(max(0, math.log10(max(abs(lo), abs(hi), 1))))
        with mp.workdps(digits):
            k = mp.ceil((mpf(lo) - mp.pi / 2) / mp.pi)
            pole = mp.pi / 2 + k * mp.pi <= hi
            r = monotone(mp.tan, lo, hi)
        r = (+r[0], +r[1])
        if pole:
            raise Reject
        if mpf(hi) - mpf(lo) > 1.5:
            raise Allowed(r)
        return r
    raise KeyError(name)


def pown(lo, hi, n):
    if n < 0 and lo <= 0 <= hi:
        raise Reject
    if abs(n) > 2 ** 53:
        # No theorem states acceptance above 2^53; an accepted result must contain the range.
        f = lambda t: t ** n
        raise Allowed(even_range(f, lo, hi) if n % 2 == 0 else monotone(f, lo, hi))
    if n == 0:
        return mpf(1), mpf(1)
    if n < 0 and lo <= 0 <= hi:
        raise Reject
    f = lambda t: t ** n
    if n % 2 == 0:
        return even_range(f, lo, hi)
    return monotone(f, lo, hi)


def binary(name, a, b):
    (_, alo, ahi), (_, blo, bhi) = real(a), real(b)
    if name == "powI":
        if alo < 0 or (alo == 0 and blo <= 0):
            raise Reject
        vals = [mpf(x) ** mpf(y) for x in (alo, ahi) for y in (blo, bhi)]
        return min(vals), max(vals)
    if name == "atan2I":
        ylo, yhi, xlo, xhi = alo, ahi, blo, bhi
        if xlo <= 0 and ylo <= 0 <= yhi:
            raise Reject
        vals = [mp.atan2(mpf(y), mpf(x)) for y in (ylo, yhi) for x in (xlo, xhi)]
        return min(vals), max(vals)
    if name in ("hypotI", "hypotCore"):
        def low(lo, hi):
            return mpf(0) if lo <= 0 <= hi else min(abs(mpf(lo)), abs(mpf(hi)))
        top = mp.hypot(max(abs(mpf(alo)), abs(mpf(ahi))), max(abs(mpf(blo)), abs(mpf(bhi))))
        r = mp.hypot(low(alo, ahi), low(blo, bhi)), top
        if name == "hypotCore" and top > mpf(2) ** 500:
            raise Allowed(r)
        return r
    raise KeyError(name)


def expected_set(name, a, b):
    """The rule of a set operation: ("same", operand), ("status", s), ("set", lo, hi), or
    ("any",) for a record that holds no real and is not the empty set."""
    def kind(iv):
        if iv[0] == 2:
            return "empty"
        if iv[0] != 0:
            return "rejected"
        return "real" if proper(iv) else "malformed"
    if name == "meet":
        if a[0] not in (0, 2):
            return ("same", b)
        if b[0] not in (0, 2):
            return ("same", a)
        name = "intersection"
    ka, kb = kind(a), kind(b)
    if name == "hull":
        if ka == "empty":
            return ("same", b)
        if kb == "empty":
            return ("same", a)
        if "rejected" in (ka, kb):
            return ("status", 1)
        if "malformed" in (ka, kb):
            return ("any",)
        _, alo, ahi = real(a)
        _, blo, bhi = real(b)
        return ("set", min(alo, blo), max(ahi, bhi))
    if "rejected" in (ka, kb):
        return ("status", 1)
    if "empty" in (ka, kb):
        return ("status", 2)
    if "malformed" in (ka, kb):
        return ("any",)
    _, alo, ahi = real(a)
    _, blo, bhi = real(b)
    lo, hi = max(alo, blo), min(ahi, bhi)
    return ("set", lo, hi) if lo <= hi else ("status", 2)


def check(line):
    """The export, an error or None, and the widths of an accepted result or None."""
    _, export, result, args, _ = line.rstrip("\n").split("|")[:5]
    status, lw, hw = call(export, result, args)
    rlo, rhi = f64(lw), f64(hw)
    ivs, n = operands(args)
    if export in ("hull", "intersection", "meet"):
        rule = expected_set(export, ivs[0], ivs[1])
        if rule[0] == "any":
            return export, None, None
        if rule[0] == "same":
            ok = (status, lw, hw) == rule[1]
            return export, None if ok else f"expected the operand {rule[1]}", None
        if rule[0] == "status":
            ok = status == rule[1]
            return export, None if ok else f"expected status {rule[1]}, got {status}", None
        _, lo, hi = rule
        ok = status == 0 and rlo <= lo and hi <= rhi
        if not ok:
            return export, f"expected [{lo!r}, {hi!r}], got {status} [{rlo!r}, {rhi!r}]", None
        excess = max((mpf(lo) - mpf(rlo)) / ulp(mpf(lo)), (mpf(rhi) - mpf(hi)) / ulp(mpf(hi)))
        ratio = (mpf(rhi) - mpf(rlo)) / (mpf(hi) - mpf(lo)) if hi - lo > 2.0 ** -1000 else None
        return export, None, (excess, ratio)
    if any(iv[0] != 0 for iv in ivs):
        return export, None if status == 1 else f"status {status} from a non-accepted operand", None
    if not all(proper(iv) for iv in ivs):
        return export, None, None
    allowed = False
    try:
        if export == "pownI":
            lo, hi = pown(f64(ivs[0][1]), f64(ivs[0][2]), n)
        elif len(ivs) == 1:
            lo, hi = unary(export, f64(ivs[0][1]), f64(ivs[0][2]))
        else:
            lo, hi = binary(export, ivs[0], ivs[1])
    except Reject:
        return export, None if status == 1 else f"accepted outside the domain: {status}", None
    except Allowed as e:
        lo, hi = e.args[0]
        allowed = True
    if status != 0:
        if allowed or max(abs(lo), abs(hi)) > BIG:
            return export, None, None
        return export, (f"rejected within the domain, range "
                        f"[{mp.nstr(lo, 17)}, {mp.nstr(hi, 17)}]"), None
    if not (mpf(rlo) <= lo and hi <= mpf(rhi)):
        return export, (f"[{rlo!r}, {rhi!r}] misses the range "
                        f"[{mp.nstr(lo, 20)}, {mp.nstr(hi, 20)}]"), None
    excess = max((lo - mpf(rlo)) / ulp(lo), (mpf(rhi) - hi) / ulp(hi))
    ratio = (mpf(rhi) - mpf(rlo)) / (hi - lo) if hi - lo > mpf(2) ** -1000 else None
    return export, None, (excess, ratio)


def main():
    lines = [l for l in sys.stdin if l.startswith("libelementary|")]
    subprocess.run([HOST, "compile", MODULE, COMPILED], check=True)
    with concurrent.futures.ThreadPoolExecutor(8) as pool:
        results = list(pool.map(check, lines))
    failures = 0
    stats = {}
    for line, (export, error, width) in zip(lines, results):
        st = stats.setdefault(export, [0, 0, [], []])
        st[0] += 1
        if error:
            failures += 1
            print(f"FAIL {line.split('|')[3]}: {export}: {error}")
        if width:
            st[1] += 1
            st[2].append(width[0])
            if width[1] is not None:
                st[3].append(width[1])
    print(f"{'export':14} {'cases':>6} {'accepted':>8} {'max ulps out':>12} "
          f"{'median ulps':>11} {'max width ratio':>15}")
    for export, (count, acc, ex, ra) in sorted(stats.items()):
        ex.sort()
        med = mp.nstr(ex[len(ex) // 2], 3) if ex else "-"
        top = mp.nstr(ex[-1], 3) if ex else "-"
        rr = mp.nstr(max(ra), 6) if ra else "-"
        print(f"{export:14} {count:6} {acc:8} {top:>12} {med:>11} {rr:>15}")
    print(f"{len(lines)} cases, {failures} failures")
    sys.exit(1 if failures else 0)


main()
