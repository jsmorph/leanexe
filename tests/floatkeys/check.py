# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Compares the exports of floatKeys.wasm with a model of IEEE 754-2019's totalOrder predicate,
section 5.10, written here from the clause as the development reads it, without a copy of the
standard, with Python's struct module and no other dependency.

The model decodes each 64-bit word with struct, compares the values of two operands that are not
NaNs with Python's float comparison, puts -0 before +0, puts a NaN with the sign bit 1 below every
other operand and a NaN with the sign bit 0 above, and orders two NaNs by sign, then by the quiet
bit, then by the payload, in reverse for the sign bit 1.  It does not use the module's key.

Run with `uv run tests/floatkeys/check.py [path/to/floatKeys.wasm]`.  Without a path the module is
build/verified/floatKeys.wasm, which `make emit-floatKeys` writes.  The script checks that the
unsigned order of the keys that `key` returns is the model's order on every pair of 260 words, that
`unkey` inverts `key`, and that `keyOfFloat` agrees with `key` on every word, NaNs with payloads
included, since the host passes an `f64:` argument as its bits, and it compares
`sortF64`, `selectF64`, `lowerBoundF64`, `argsortF64`, `gather`, `mergeRuns`, and `mergeF64` with
the model on special encodings, sorted and reversed arrays, duplicates, and random bit patterns.
The argsort's results are checked for being a permutation of the indices, for the order of the
keys, and for the order of the indices of equal keys, on arrays with many equal keys.  The merges
take 1 to 64 runs, empty runs among them.  It fails on the first difference."""
import functools
import math
import pathlib
import random
import struct
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
HOST = ROOT / 'build/tools/leanexe-wasmtime-host'
WASM = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / 'build/verified/floatKeys.wasm'
MASK = 2 ** 64 - 1

SPECIALS = [
    0x7FF8000000000000, 0x7FF8000000000001, 0x7FFFFFFFFFFFFFFF, 0x7FF0000000000001,
    0x7FF4000000000000, 0x7FF7FFFFFFFFFFFF, 0xFFF8000000000000, 0xFFF8000000000001,
    0xFFFFFFFFFFFFFFFF, 0xFFF0000000000001, 0xFFF4000000000000, 0xFFF7FFFFFFFFFFFF,
    0x0000000000000000, 0x8000000000000000, 0x7FF0000000000000, 0xFFF0000000000000,
    0x0000000000000001, 0x8000000000000001, 0x000FFFFFFFFFFFFF, 0x800FFFFFFFFFFFFF,
    0x0010000000000000, 0x8010000000000000, 0x7FEFFFFFFFFFFFFF, 0xFFEFFFFFFFFFFFFF,
    0x3FF0000000000000, 0xBFF0000000000000, 0x3FF0000000000001, 0xBFF0000000000001,
]


def value(x):
    return struct.unpack('<d', struct.pack('<Q', x))[0]


def is_nan(x):
    return math.isnan(value(x))


def total_order(x, y):
    """totalOrder(x, y) of IEEE 754-2019, section 5.10, on binary64 encodings."""
    sx, sy = x >> 63, y >> 63
    if is_nan(x) and is_nan(y):
        # d) 3): by sign, the sign bit 1 first, then by the quiet bit and then by the payload,
        # increasing for the sign bit 0 and decreasing for the sign bit 1.
        if sx != sy:
            return sx == 1
        qx, qy = (x >> 51) & 1, (y >> 51) & 1
        px, py = x & (2 ** 51 - 1), y & (2 ** 51 - 1)
        return (qx, px) <= (qy, py) if sx == 0 else (qy, py) <= (qx, px)
    if is_nan(x):
        # d) 1) and d) 2): a NaN with the sign bit 1 comes before every number, and one with the
        # sign bit 0 after every number.
        return sx == 1
    if is_nan(y):
        return sy == 0
    vx, vy = value(x), value(y)
    if vx < vy:
        return True
    if vx > vy:
        return False
    # c): equal values.  -0 comes before +0, and other equal values are the same encoding.
    if vx == 0 and sx != sy:
        return sx == 1
    return True


def compare(x, y):
    if x == y:
        return 0
    return -1 if total_order(x, y) else 1


def model_sort(xs):
    return sorted(xs, key=functools.cmp_to_key(compare))


def fail(message):
    raise SystemExit(f'fail: {message}')


def call(export, result, *args):
    run = subprocess.run([str(HOST), 'call', str(WASM), export, result, *args],
                         capture_output=True, text=True)
    if run.returncode != 0:
        fail(f'{export} {" ".join(a[:60] for a in args)}: {run.stderr.strip()}')
    return run.stdout.strip()


def arg_array(xs):
    return 'array-u64:' + ','.join(str(x) for x in xs)


def call_array(export, *args):
    text = call(export, 'array-u64', *args)
    inner = text.strip()[1:-1].strip()
    return [int(w) for w in inner.split(',')] if inner else []


def check_model():
    """The model on the cases that the clause names."""
    cases = [
        (0x8000000000000000, 0x0000000000000000, True), (0x0000000000000000, 0x8000000000000000, False),
        (0xFFF8000000000000, 0xFFF0000000000000, True), (0x7FF0000000000000, 0x7FF8000000000000, True),
        (0x7FF0000000000001, 0x7FF8000000000000, True), (0x7FF8000000000000, 0x7FF0000000000001, False),
        (0xFFF8000000000000, 0xFFF0000000000001, True), (0xFFF0000000000001, 0xFFF8000000000000, False),
        (0x7FF8000000000001, 0x7FF8000000000002, True), (0xFFF8000000000002, 0xFFF8000000000001, True),
        (0xFFF8000000000000, 0x7FF8000000000000, True), (0x7FF8000000000000, 0xFFF8000000000000, False),
        (0x3FF0000000000000, 0x4000000000000000, True), (0xBFF0000000000000, 0x0000000000000001, True),
    ]
    for x, y, expected in cases:
        if total_order(x, y) != expected:
            fail(f'model: totalOrder({x:#x}, {y:#x}) is {total_order(x, y)}, expected {expected}')
    for x in SPECIALS:
        if not total_order(x, x):
            fail(f'model: totalOrder({x:#x}, {x:#x}) is false')


def check_keys(rng):
    words = SPECIALS + [rng.getrandbits(64) for _ in range(200)] + \
        [(rng.getrandbits(64) & 0x800FFFFFFFFFFFFF) | 0x3FF0000000000000 for _ in range(32)]
    keys = {x: int(call('key', 'i64', f'i64:{x}')) for x in words}
    if len(set(keys.values())) != len(keys):
        fail('key is not injective on the words')
    for x in words:
        if int(call('unkey', 'i64', f'i64:{keys[x]}')) != x:
            fail(f'unkey(key({x})) != {x}')
        if int(call('keyOfFloat', 'i64', f'f64:{x}')) != keys[x]:
            fail(f'keyOfFloat({x}) != key({x})')
    pairs = 0
    for x in words:
        for y in words:
            if (keys[x] <= keys[y]) != total_order(x, y):
                fail(f'key order of {x:#x} and {y:#x} differs from totalOrder')
            if (keys[x] < keys[y]) != (total_order(x, y) and x != y):
                fail(f'strict key order of {x:#x} and {y:#x} differs from totalOrder')
            pairs += 1
    return len(words), pairs


def arrays(rng):
    shuffled = SPECIALS[:]
    rng.shuffle(shuffled)
    few = [rng.choice(SPECIALS[:8]) for _ in range(300)]
    return [[], [0], [0x8000000000000000, 0], shuffled, model_sort(SPECIALS),
            model_sort(SPECIALS)[::-1], SPECIALS * 3, few,
            [rng.getrandbits(64) for _ in range(500)],
            [(rng.getrandbits(64) & 0x800FFFFFFFFFFFFF) | 0x3FF0000000000000 for _ in range(300)],
            [rng.getrandbits(64) & 0x800000000000000F for _ in range(200)]]


def check_sorting(rng):
    count = 0
    for xs in arrays(rng):
        expected = model_sort(xs)
        if call_array('sortF64', arg_array(xs)) != expected:
            fail(f'sortF64 of {len(xs)} words')
        n = len(xs)
        for k in sorted({0, n // 3, n // 2, max(n - 1, 0), n, n + 5}):
            got = int(call('selectF64', 'i64', arg_array(xs), f'i64:{k}'))
            if got != (expected[k] if k < n else 0):
                fail(f'selectF64 of {n} words at rank {k}')
            count += 1
        probes = SPECIALS + expected[::max(1, n // 7)] + [(v + 1) & MASK for v in expected[::max(1, n // 5)]]
        for v in probes:
            got = int(call('lowerBoundF64', 'i64', arg_array(expected), f'i64:{v}'))
            want = sum(1 for y in expected if total_order(y, v) and y != v)
            if got != want:
                fail(f'lowerBoundF64 of {n} words for {v:#x}: {got}, expected {want}')
            count += 1
        count += 1
    return count


def check_argsort(rng):
    count = 0
    for n, values in [(0, [0]), (1, [5]), (300, SPECIALS[:5]), (500, SPECIALS[12:16]),
                      (400, [rng.getrandbits(64) for _ in range(3)]), (200, SPECIALS)]:
        xs = [rng.choice(values) for _ in range(n)]
        p = call_array('argsortF64', arg_array(xs))
        if sorted(p) != list(range(n)):
            fail(f'argsortF64 of {n} words is not a permutation of the indices')
        for a, b in zip(p, p[1:]):
            if not total_order(xs[a], xs[b]):
                fail(f'argsortF64 of {n} words: keys out of order at indices {a}, {b}')
            if xs[a] == xs[b] and a >= b:
                fail(f'argsortF64 of {n} words: equal keys at indices {a}, {b} out of input order')
        ys = [rng.getrandbits(64) for _ in range(n)]
        zs = [rng.getrandbits(64) for _ in range(n)]
        gx = call_array('gather', arg_array(p), arg_array(xs))
        gy = call_array('gather', arg_array(p), arg_array(ys))
        gz = call_array('gather', arg_array(p), arg_array(zs))
        if gx != model_sort(xs):
            fail(f'gather of the keys by the argsort of {n} words is not the sorted keys')
        if sorted(zip(gx, gy, gz)) != sorted(zip(xs, ys, zs)):
            fail(f'gather of {n} records does not keep the records together')
        if [(xs[i], ys[i], zs[i]) for i in p] != list(zip(gx, gy, gz)):
            fail(f'gather of {n} records differs from the permutation')
        count += 1
    return count


def runs(rng, count, words, order):
    xs, bounds = [], [0]
    for _ in range(count):
        length = rng.choice([0, 0, 1, 2, 3, 5, 8, 13])
        xs += order([words() for _ in range(length)])
        bounds.append(len(xs))
    return xs, bounds


def check_merges(rng):
    count = 0
    for k in range(1, 65):
        for words in (lambda: rng.getrandbits(64), lambda: rng.getrandbits(3)):
            xs, bounds = runs(rng, k, words, sorted)
            if call_array('mergeRuns', arg_array(xs), arg_array(bounds)) != sorted(xs):
                fail(f'mergeRuns of {k} runs, boundaries {bounds}')
            count += 1
        fs, fbounds = runs(rng, k, lambda: rng.choice([rng.choice(SPECIALS), rng.getrandbits(64)]),
                           model_sort)
        if call_array('mergeF64', arg_array(fs), arg_array(fbounds)) != model_sort(fs):
            fail(f'mergeF64 of {k} runs, boundaries {fbounds}')
        count += 1
    for xs, bounds in [([], [0]), ([], [0, 0, 0, 0]), ([3, 1], [0, 1, 1, 2])]:
        if call_array('mergeRuns', arg_array(xs), arg_array(bounds)) != sorted(xs):
            fail(f'mergeRuns of {xs} with boundaries {bounds}')
        count += 1
    return count


def main():
    rng = random.Random(754)
    check_model()
    words, pairs = check_keys(rng)
    sorts = check_sorting(rng)
    argsorts = check_argsort(rng)
    merges = check_merges(rng)
    print(f'key order matched totalOrder on {pairs} pairs of {words} words; '
          f'{sorts} sort, selection, and search calls, {argsorts} argsorts with gathers, '
          f'and {merges} merges matched the model')


main()
