# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""The cooling table of the line rating demo, from the heat balance of IEEE Std 738-2012, and the
rules of the demo's programs applied a second time with exact integers.

    uv run tests/linerating/ieee738.py example
    uv run tests/linerating/ieee738.py table
    uv run tests/linerating/ieee738.py network
    uv run tests/linerating/ieee738.py limit RATING_A VOLTAGE_KV
    uv run tests/linerating/ieee738.py rate WORD ...
    uv run tests/linerating/ieee738.py short WORD ...
    uv run tests/linerating/ieee738.py check WORD ...
    uv run tests/linerating/ieee738.py check-wscc WORD ...
    uv run tests/linerating/ieee738.py assess WORD ...
    uv run tests/linerating/ieee738.py test

`example` reproduces the steady-state rating of the standard's worked example, a Drake ACSR
conductor at 100 C in 40 C air with a perpendicular wind of 0.61 m/s.  `table` computes the test
lines' cooling coefficients: for each wind speed and attack angle of the table, the least ratio of
convective and radiative cooling to the temperature difference, at a conductor temperature of
`T_MAX`, over ambient temperatures from `AMB_MIN` to `AMB_MAX` in steps of 0.01 K, with the
standard's angle factor at that attack angle, scaled by `MARGIN` and rounded down to nW/(m cK).
The table gives no credit for the attack angle below `CREDIT_SPEED`: its entries at lower speeds
have the angle 0 only.  It prints the profile table of `Demos/LineRating/Line.lean`, with the
azimuths `AZIMUTHS` of the six lines' critical spans after the entries.  `network`
prints the grid tables of `Demos/LineRating/NetworkGrid.lean`: the test grid's PTDFs, which are
exact, and the WSCC 9-bus grid's, which it computes from the branch reactances in exact rationals
and rounds to the nearest ppm.  It also prints the inverse of the WSCC grid's reduced susceptance
matrix, which `Demos/LineRating/NetworkWscc.lean` holds as the certificate of its PTDF proof.
`limit` converts a rating in amperes to a limit in kW at 0.95 per unit voltage and a power factor
of 0.95.

`rate`, `short`, `check`, and `check-wscc` take the input words of `rateWith`, `shortWith`, and
`checkWith`, with every word given, and print the result words that the programs of
`Demos/LineRating/Program.lean` and `Demos/LineRating/NetworkProgram.lean` return under the test
tables, and `check-wscc` under the WSCC table: the status index and two words, or the status index
and a line.  `rate_words`, `short_words`, and `check_words` compute them, and
`tests/linerating/linerating.py cases` compares them with the module's results.  `test` compares
the WSCC table with the table of `Demos/LineRating/console.md` and the DC flows of the console's
dispatch with the flows that the console states.  `assess` takes the input words of
`assessWith` and prints its result words under the test lines' table, the WSCC table, and the
rule `WSCC_RULE`: the status index and a line, each line's rating status, rating, expiry, and
limit, and the check's status and line, which `assess_words` computes.  `attack` computes the
program's least attack angle of a direction interval, and `attack_scan` the least attack angle
over the interval's directions in steps of 0.1 degree, against which `linerating.py cases` tests
`attack`.

The forced-convection terms increase with the wind speed at a fixed temperature difference, and
the angle factor `K = 1.194 - cos(phi) + 0.194 cos(2 phi) + 0.368 sin(2 phi)` increases on 0 to
90 degrees, so an entry computed at speed v and attack angle phi bounds the cooling at every speed
at least v and every attack angle at least phi.  The grid over ambient
temperatures and the margin make the table's minimum a computed one: no theorem states that the
table bounds the standard's cooling, and the Lean theorems take that bound as a premise.
"""
import functools
import math
import sys
from fractions import Fraction

D = 0.02814          # Drake outer diameter, m
EMISSIVITY = 0.8
ABSORPTIVITY = 0.8
ELEVATION = 0.0      # m
T_MAX = 100.0        # C
AMB_MIN = -40.0      # C
AMB_MAX = 50.0       # C
R25 = 7.283e-5       # ohm/m at 25 C
R75 = 8.688e-5       # ohm/m at 75 C
MCP = 1300.0         # J/(m K), below the standard's 1310 for Drake
WINDOW = 900         # s
MARGIN = 0.98
SPEEDS = [0, 30] + list(range(50, 201, 10)) + [300, 500]   # cm/s
ANGLES = list(range(0, 901, 100))   # attack angles, tenths of a degree
CREDIT_SPEED = 50    # cm/s, the least speed of an entry with an attack angle above 0
# Azimuths of the critical spans of lines 0 to 5, 4-5, 4-6, 5-7, 6-9, 7-8, and 8-9 of the console's
# WSCC grid, in tenths of a degree, from the map of Demos/LineRating/console.md.
AZIMUTHS = [1170, 670, 1640, 130, 770, 1050]


def air(t_film):
    """Density (kg/m^3), dynamic viscosity (Pa s), and conductivity (W/(m K)) of air at the film
    temperature, C, at the line's elevation, from clause 4.4.1 of the standard."""
    rho = (1.293 - 1.525e-4 * ELEVATION + 6.379e-9 * ELEVATION**2) / (1 + 0.00367 * t_film)
    mu = 1.458e-6 * (t_film + 273) ** 1.5 / (t_film + 383.4)
    k = 2.424e-2 + 7.477e-5 * t_film - 4.407e-9 * t_film**2
    return rho, mu, k


def convection(ts, ta, v, k_angle):
    """Convective cooling, W/m: the larger of the two forced forms and the natural form."""
    rho, mu, k = air((ts + ta) / 2)
    dt = ts - ta
    re = D * rho * v / mu
    qc1 = k_angle * (1.01 + 1.35 * re**0.52) * k * dt
    qc2 = k_angle * 0.754 * re**0.6 * k * dt
    qcn = 3.645 * rho**0.5 * D**0.75 * max(dt, 0.0) ** 1.25
    return max(qc1, qc2, qcn)


def radiation(ts, ta):
    """Radiative cooling, W/m."""
    return 17.8 * D * EMISSIVITY * (((ts + 273) / 100) ** 4 - ((ta + 273) / 100) ** 4)


def resistance(t):
    """AC resistance, ohm/m, by linear interpolation through the 25 C and 75 C values."""
    return R25 + (R75 - R25) * (t - 25) / 50


def angle_factor(phi):
    """The standard's angle factor K at the attack angle phi, tenths of a degree."""
    p = math.radians(phi / 10)
    return 1.194 - math.cos(p) + 0.194 * math.cos(2 * p) + 0.368 * math.sin(2 * p)


def example():
    qc = convection(100, 40, 0.61, 1.0)
    qr = radiation(100, 40)
    qs = 22.44
    i = math.sqrt((qc + qr - qs) / resistance(100))
    print(f"q_c {qc:.2f} W/m, q_r {qr:.2f} W/m, q_s {qs:.2f} W/m, R {resistance(100):.4e} ohm/m")
    print(f"rating {i:.0f} A")


def coefficient(v_cm, phi):
    """Least cooling coefficient, nW/(m cK), at speed v and attack angle phi over the ambient
    range."""
    k = angle_factor(phi)
    v = v_cm / 100
    lowest = math.inf
    steps = round((AMB_MAX - AMB_MIN) * 100)
    for n in range(steps + 1):
        ta = AMB_MIN + n / 100
        h = (convection(T_MAX, ta, v, k) + radiation(T_MAX, ta)) / (T_MAX - ta)
        lowest = min(lowest, h)
    return math.floor(lowest * MARGIN * 1e9 / 100)


def ck(c):
    return round((c + 273.15) * 100)


@functools.cache
def profile():
    entries = [(v, phi) for v in SPEEDS for phi in (ANGLES if v >= CREDIT_SPEED else [0])]
    words = [3, ck(T_MAX), math.ceil(resistance(T_MAX) * 1e9), round(ABSORPTIVITY * D * 1e6),
             ck(AMB_MIN), ck(AMB_MAX), WINDOW, round(MCP * 1e9 / 100), len(entries), len(AZIMUTHS)]
    for v, phi in entries:
        words += [v, phi, coefficient(v, phi)]
    return words + AZIMUTHS


def table():
    words = profile()
    print("#[" + ", ".join(str(w) for w in words) + "]")
    n = words[8]
    for v, phi, h in zip(words[10:10 + 3 * n:3], words[11:10 + 3 * n:3], words[12:10 + 3 * n:3]):
        print(f"  {v / 100:.2f} m/s  {phi / 10:4.1f} deg  {h} nW/(m cK)  "
              f"{h * 100 / 1e9:.4f} W/(m K)")
    for k, a in enumerate(words[10 + 3 * n:]):
        print(f"  line {k}: azimuth {a / 10:.1f} deg")


WORD = 2**64

RATE_STATUS = ["accepted", "length", "version", "range", "order", "ambient", "hot", "noRating",
               "line"]
CHECK_STATUS = ["accepted", "length", "version", "range", "order", "overload"]


def cool(words, wind, angle):
    """The cooling coefficient at the wind speed bound `wind` and the attack angle `angle`."""
    h = 0
    for j in range(words[8]):
        if words[10 + 3 * j] <= wind and words[11 + 3 * j] <= angle:
            h = max(h, words[12 + 3 * j])
    return h


def attack(azimuth, start, width):
    """The least attack angle of the interval from `start` of width `width` against the axis of
    `azimuth`, all in tenths of a degree, as `attack` computes it."""
    d = (azimuth + 3600 - start) % WORD % 1800
    return 0 if d <= width else min(1800 - d, d - width)


def attack_scan(azimuth, start, width):
    """The least attack angle over the directions of the interval in steps of 0.1 degree, which
    attain the least angle, since the interval's ends and the axis lie on that grid."""
    return min(min((t - azimuth) % 1800, (azimuth - t) % 1800)
               for t in range(start, start + width + 1))


def range_ok(xs):
    """The range check of the first nine input words, `rangeOk`."""
    return (xs[1] < 2**40 and xs[2] <= 2**16 and xs[3] <= 2**16 and xs[4] <= 2**16
            and xs[5] <= 2**16 and xs[6] <= 2**11 and xs[7] < 3600 and xs[8] <= 3600)


def rate_words(xs, line=None):
    """The result words of `rateWith line xs`: status, rating, and expiry."""
    line = line or profile()
    if len(xs) != 10:
        return (1, 0, 0)
    if xs[0] != 3:
        return (2, 0, 0)
    if not range_ok(xs):
        return (3, 0, 0)
    if not xs[9] < line[9]:
        return (8, 0, 0)
    if not xs[3] <= xs[4]:
        return (4, 0, 0)
    if not (line[4] <= xs[3] and xs[4] <= line[5]):
        return (5, 0, 0)
    if not xs[2] <= line[1]:
        return (6, 0, 0)
    solar = 1000 * line[3] * xs[6] % WORD
    azimuth = line[10 + 3 * line[8] + xs[9]]
    out = cool(line, xs[5], attack(azimuth, xs[7], xs[8])) * ((line[1] - xs[4]) % WORD) % WORD
    passes = lambda i: (i * i * line[2] + solar) % WORD < out
    if not passes(0):
        return (7, 0, 0)
    lo, hi = 0, 16384
    for _ in range(14):
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if passes(mid) else (lo, mid)
    best = max(i for i in range(16384) if passes(i))
    assert lo == best, (xs, lo, best)
    return (0, lo, (xs[1] + line[6]) % WORD)


def short_words(xs, line=None):
    """The result words of `shortWith line xs`: status, duration, and end."""
    line = line or profile()
    if len(xs) != 11:
        return (1, 0, 0)
    if xs[0] != 3:
        return (2, 0, 0)
    if not (range_ok(xs) and xs[10] < 16384):
        return (3, 0, 0)
    if not xs[9] < line[9]:
        return (8, 0, 0)
    if not xs[3] <= xs[4]:
        return (4, 0, 0)
    if not (line[4] <= xs[3] and xs[4] <= line[5]):
        return (5, 0, 0)
    if not xs[2] <= line[1]:
        return (6, 0, 0)
    heat = (xs[10] * xs[10] * line[2] + 1000 * line[3] * xs[6]) % WORD
    budget = line[7] * ((line[1] - max(xs[2], xs[4])) % WORD) % WORD
    if budget == 0:
        d = 0
    elif heat == 0:
        d = line[6]
    else:
        d = min(line[6], (budget - 1) // heat)
    return (0, d, (xs[1] + d) % WORD)


def signed(w):
    return w - WORD if w >= 2**63 else w


def check_words(xs, grid=None):
    """The result words of `checkWith grid xs`: status and line."""
    grid = grid or grid_table()
    lines, buses = grid[1], grid[2]
    if len(xs) != 1 + 2 * buses + lines:
        return (1, 0)
    if xs[0] != 1:
        return (2, 0)
    lows = [signed(xs[1 + 2 * k]) for k in range(buses)]
    highs = [signed(xs[2 + 2 * k]) for k in range(buses)]
    limits = [xs[1 + 2 * buses + l] for l in range(lines)]
    if not (all(-2**24 <= a and b <= 2**24 for a, b in zip(lows, highs))
            and all(m <= 2**24 for m in limits)):
        return (3, 0)
    if not all(a <= b for a, b in zip(lows, highs)):
        return (4, 0)
    for l in range(lines):
        row = [signed(grid[3 + l * buses + k]) for k in range(buses)]
        low = sum(min(p * a, p * b) for p, a, b in zip(row, lows, highs))
        high = sum(max(p * a, p * b) for p, a, b in zip(row, lows, highs))
        if not (-limits[l] * 10**6 <= low and high <= limits[l] * 10**6):
            return (5, l)
    return (0, 0)


def rate(args):
    print(*rate_words([int(a) for a in args]))


def short(args):
    print(*short_words([int(a) for a in args]))


LINES = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]
BUSES = 4

WSCC_SLACK = 1
WSCC_BUSES = 8
WSCC_MARGIN_KW = 68  # above the bound of `wscc_margin_le`, 8 * 2**24 / (2 * 10**6) kW
WSCC_BRANCHES = [(4, 5, "0.085"), (4, 6, "0.092"), (5, 7, "0.161"), (6, 9, "0.170"),
                 (7, 8, "0.072"), (8, 9, "0.1008"), (1, 4, "0.0576"), (2, 7, "0.0625"),
                 (3, 9, "0.0586")]


def inverse(branches, slack, buses):
    """The inverse of the reduced susceptance matrix of a network whose buses besides the slack
    bus are `slack + 1` to `slack + buses`, for branches `(i, j, x)` of reactance `x`, by
    Gauss-Jordan elimination in exact rationals."""
    from fractions import Fraction
    n = buses
    idx = lambda bus: bus - slack - 1
    b = [[Fraction(0)] * n for _ in range(n)]
    for i, j, x in branches:
        y = 1 / Fraction(x)
        for u, v in ((i, j), (j, i)):
            if u != slack:
                b[idx(u)][idx(u)] += y
                if v != slack:
                    b[idx(u)][idx(v)] -= y
    inv = [[Fraction(int(r == c)) for c in range(n)] for r in range(n)]
    for c in range(n):
        p = b[c][c]
        b[c] = [x / p for x in b[c]]
        inv[c] = [x / p for x in inv[c]]
        for r in range(n):
            if r != c and b[r][c]:
                f = b[r][c]
                b[r] = [x - f * y for x, y in zip(b[r], b[c])]
                inv[r] = [x - f * y for x, y in zip(inv[r], inv[c])]
    return inv


def exact_ptdfs(branches, slack, buses):
    """The exact PTDFs, per unit, of each branch for an injection at each bus besides the slack
    bus, which the slack bus withdraws."""
    from fractions import Fraction
    inv = inverse(branches, slack, buses)
    theta = lambda bus, k: inv[bus - slack - 1][k] if bus != slack else Fraction(0)
    return [[(theta(i, k) - theta(j, k)) / Fraction(x) for k in range(buses)]
            for i, j, x in branches]


def ppm(v):
    """A PTDF in ppm, rounded to the nearest integer and up at a tie."""
    return math.floor(v * 10**6 + Fraction(1, 2))


@functools.cache
def ptdfs():
    """PTDFs in ppm of the test grid: four buses, the slack bus 0, and five lines of equal
    reactance, which are exact integers."""
    rows = exact_ptdfs([(i, j, 1) for i, j in LINES], 0, BUSES - 1)
    assert all((v * 10**6).denominator == 1 for r in rows for v in r)
    return [[ppm(v) for v in r] for r in rows]


@functools.cache
def wscc_ptdfs():
    """PTDFs in ppm of the WSCC 9-bus grid, rounded to the nearest integer."""
    return [[ppm(v) for v in r] for r in exact_ptdfs(WSCC_BRANCHES, WSCC_SLACK, WSCC_BUSES)]


def table_of(rows):
    return [1, len(rows), len(rows[0])] + [v % WORD for r in rows for v in r]


def grid_table():
    return table_of(ptdfs())


def wscc_table():
    return table_of(wscc_ptdfs())


def lean_words(words, per_line):
    lines = [", ".join(str(w) for w in words[:3])]
    rest = words[3:]
    for i in range(0, len(rest), per_line):
        lines.append(", ".join(str(w) for w in rest[i:i + per_line]))
    return "#[" + ",\n    ".join(lines) + "]"


def network():
    print("test grid:")
    print(lean_words(grid_table(), 3))
    for (i, j), r in zip(LINES, ptdfs()):
        print(f"  line {i}-{j}: {r}")
    print("WSCC 9-bus grid:")
    print(lean_words(wscc_table(), 4))
    for (i, j, _), r in zip(WSCC_BRANCHES, wscc_ptdfs()):
        print(f"  line {i}-{j}: {r}")
    print("inverse of the WSCC reduced susceptance matrix:")
    for r in inverse(WSCC_BRANCHES, WSCC_SLACK, WSCC_BUSES):
        print("  [" + ", ".join(f"{v.numerator}/{v.denominator}" for v in r) + "]")


def limit_kw(rating, kv):
    """The limit in kW of a rating in amperes at 0.95 per unit voltage and power factor 0.95."""
    return math.floor(rating * math.sqrt(3) * 0.95 * kv * 1000 * 0.95 / 1000)


def limit(args):
    print(limit_kw(int(args[0]), float(args[1])))


def check(args):
    print(*check_words([int(a) for a in args]))


def check_wscc(args):
    print(*check_words([int(a) for a in args], wscc_table()))


WSCC_RULE = [1, 215718267, 68, 261182, 451182, 332432]
ASSESS_STATUS = ["accepted", "length", "version", "rating", "index", "saturated", "check"]


def rated_power(rule, r):
    """The power in kW of a rating of `r` A at the rule's factor in mW per A, rounded down."""
    return r * rule[1] % WORD // 10**6


def convert_limit(rule, r):
    """The limit in kW of a rating: its power less the rule's margin, or 0 below the margin."""
    p = rated_power(rule, r)
    return 0 if p < rule[2] else p - rule[2]


def assess_words(xs, line=None, grid=None, rule=None):
    """The result words of `assessWith line grid rule xs`: the status, a line, each line's rating
    status, rating, expiry, and limit, and the network check's status and line."""
    line, grid, rule = line or profile(), grid or wscc_table(), rule or WSCC_RULE
    if len(xs) != 77:
        return (1, 0) + (1, 0, 0, 0) * 6 + (1, 0)
    if xs[0] != 1:
        return (2, 0) + (2, 0, 0, 0) * 6 + (2, 0)
    results = []
    for l in range(6):
        status, rating, expiry = rate_words(xs[1 + 10 * l:11 + 10 * l], line)
        limit = convert_limit(rule, rating) if xs[10 + 10 * l] == l else 0
        results.append((status, rating, expiry, limit))
    check = check_words([1] + xs[61:77] + [r[3] for r in results] + rule[3:6], grid)
    for l, (status, rating, _, _) in enumerate(results):
        if status != 0:
            return (3, l) + sum(results, ()) + check
        if xs[10 + 10 * l] != l:
            return (4, l) + sum(results, ()) + check
        if rated_power(rule, rating) < rule[2]:
            return (5, l) + sum(results, ()) + check
    head = (0, 0) if check[0] == 0 else (6, check[1])
    return head + sum(results, ()) + check


def assess(args):
    print(*assess_words([int(a) for a in args]))


CONSOLE_PTDFS = [
    [-638660, -384841, 0, -875147, -135135, -638660, -532902, -384841],
    [-361340, -615159, 0, -124853, -864865, -361340, -467098, -615159],
    [-638660, -384841, 0, 124853, -135135, -638660, -532902, -384841],
    [-361340, -615159, 0, -124853, 135135, -361340, -467098, -615159],
    [361340, -384841, 0, 124853, -135135, 361340, -532902, -384841],
    [361340, -384841, 0, 124853, -135135, 361340, 467098, -384841],
    [-1000000] * 8,
    [1000000, 0, 0, 0, 0, 0, 0, 0],
    [0, 1000000, 0, 0, 0, 0, 0, 0]]
CONSOLE_DISPATCH = [370, 275, 0, -330, -240, 0, -275, 0]
CONSOLE_FLOWS = [125.6, 74.4, -204.4, -165.6, 165.6, -109.4, 200.0, 370.0, 275.0]


def test():
    """Compares the WSCC table with the table of `Demos/LineRating/console.md`, and the flows of the
    console's dispatch, Birch 370 MW, Cedar 275 MW, and the peak loads, in the exact DC model and
    in the table's model, with the console's flows to 0.1 MW."""
    failures = []
    if wscc_ptdfs() != CONSOLE_PTDFS:
        failures.append("the WSCC table differs from the console's")
    exact = exact_ptdfs(WSCC_BRANCHES, WSCC_SLACK, WSCC_BUSES)
    p = [Fraction(v) for v in CONSOLE_DISPATCH]
    for (i, j, _), h, t, want in zip(WSCC_BRANCHES, exact, wscc_ptdfs(), CONSOLE_FLOWS):
        f = sum(a * b for a, b in zip(h, p))
        g = sum(a * b for a, b in zip(t, p)) / 10**6
        print(f"  {i}-{j}: exact {float(f):9.3f} MW, table {float(g):9.3f} MW, console {want} MW")
        if round(float(f), 1) != want or round(float(g), 1) != want:
            failures.append(f"line {i}-{j}")
    if -sum(p) != 200:
        failures.append("the slack bus's output")
    print(f"  slack bus 1: {float(-sum(p))} MW")
    for f in failures:
        print(f"failed: {f}")
    print(f"{len(failures)} failures")
    sys.exit(1 if failures else 0)


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    match sys.argv[1]:
        case "example":
            example()
        case "table":
            table()
        case "rate":
            rate(sys.argv[2:])
        case "short":
            short(sys.argv[2:])
        case "network":
            network()
        case "limit":
            limit(sys.argv[2:])
        case "check":
            check(sys.argv[2:])
        case "check-wscc":
            check_wscc(sys.argv[2:])
        case "assess":
            assess(sys.argv[2:])
        case "test":
            test()
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
