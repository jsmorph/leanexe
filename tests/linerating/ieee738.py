# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""The cooling table of the line rating demo, from the heat balance of IEEE Std 738-2012.

    uv run tests/linerating/ieee738.py example
    uv run tests/linerating/ieee738.py table
    uv run tests/linerating/ieee738.py rate T_HIGH AMB_LOW AMB_HIGH WIND_LOW IRR_HIGH
    uv run tests/linerating/ieee738.py short T_HIGH AMB_LOW AMB_HIGH WIND_LOW IRR_HIGH CURRENT

`example` reproduces the steady-state rating of the standard's worked example, a Drake ACSR
conductor at 100 C in 40 C air with a perpendicular wind of 0.61 m/s.  `table` computes the test
line's cooling coefficients: for each wind speed of the table, the least ratio of convective and
radiative cooling to the temperature difference, at a conductor temperature of `T_MAX`, over
ambient temperatures from `AMB_MIN` to `AMB_MAX` in steps of 0.01 K, for wind parallel to the
conductor, scaled by `MARGIN` and rounded down to nW/(m cK).  It prints the profile table of
`Demos/LineRating/Line.lean`.  `rate` and `short` apply the rules of `Demos/LineRating/Program.lean`
a second time with exact integers, temperatures in cK, to compare with the kernel's examples.

The forced-convection terms increase with the wind speed at a fixed temperature difference, so an
entry computed at speed v bounds the cooling at every speed at least v.  The grid over ambient
temperatures and the margin make the table's minimum a computed one: no theorem states that the
table bounds the standard's cooling, and the Lean theorems take that bound as a premise.
"""
import math
import sys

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
SPEEDS = [0, 30, 61, 100, 150, 200, 300, 500]   # cm/s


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


def example():
    qc = convection(100, 40, 0.61, 1.0)
    qr = radiation(100, 40)
    qs = 22.44
    i = math.sqrt((qc + qr - qs) / resistance(100))
    print(f"q_c {qc:.2f} W/m, q_r {qr:.2f} W/m, q_s {qs:.2f} W/m, R {resistance(100):.4e} ohm/m")
    print(f"rating {i:.0f} A")


def coefficient(v_cm):
    """Least cooling coefficient, nW/(m cK), at speed v over the ambient range, parallel wind."""
    k_parallel = 1.194 - 1 + 0.194
    v = v_cm / 100
    lowest = math.inf
    steps = round((AMB_MAX - AMB_MIN) * 100)
    for n in range(steps + 1):
        ta = AMB_MIN + n / 100
        h = (convection(T_MAX, ta, v, k_parallel) + radiation(T_MAX, ta)) / (T_MAX - ta)
        lowest = min(lowest, h)
    return math.floor(lowest * MARGIN * 1e9 / 100)


def ck(c):
    return round((c + 273.15) * 100)


def profile():
    words = [1, ck(T_MAX), math.ceil(resistance(T_MAX) * 1e9), round(ABSORPTIVITY * D * 1e6),
             ck(AMB_MIN), ck(AMB_MAX), WINDOW, round(MCP * 1e9 / 100), len(SPEEDS)]
    for v in SPEEDS:
        words += [v, coefficient(v)]
    return words


def table():
    words = profile()
    print("#[" + ", ".join(str(w) for w in words) + "]")
    for v, h in zip(words[9::2], words[10::2]):
        print(f"  {v / 100:.2f} m/s  {h} nW/(m cK)  {h * 100 / 1e9:.4f} W/(m K)")


def cool(words, wind):
    h = 0
    for j in range(words[8]):
        if words[9 + 2 * j] <= wind:
            h = max(h, words[10 + 2 * j])
    return h


def rate(args):
    t_high, a_low, a_high, wind, irr = map(int, args)
    w = profile()
    if not (w[4] <= a_low <= a_high <= w[5]):
        print("ambient")
        return
    if t_high > w[1]:
        print("hot")
        return
    heat = cool(w, wind) * (w[1] - a_high)
    qs = 1000 * w[3] * irr
    if not qs < heat:
        print("noRating")
        return
    i = 0
    while i + 1 < 16384 and (i + 1) ** 2 * w[2] + qs < heat:
        i += 1
    print(f"accepted {i} A")


def short(args):
    t_high, a_low, a_high, wind, irr, current = map(int, args)
    w = profile()
    if not (w[4] <= a_low <= a_high <= w[5]):
        print("ambient")
        return
    if t_high > w[1]:
        print("hot")
        return
    heat = current**2 * w[2] + 1000 * w[3] * irr
    budget = w[7] * (w[1] - max(t_high, a_high))
    if budget == 0:
        d = 0
    elif heat == 0:
        d = w[6]
    else:
        d = min(w[6], (budget - 1) // heat)
    print(f"accepted {d} s")


LINES = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]
BUSES = 4


def ptdfs():
    """PTDFs in ppm of the test grid: four buses, the slack bus 0, and five lines of equal
    reactance, from the inverse of the reduced susceptance matrix in exact rationals."""
    from fractions import Fraction
    n = BUSES - 1
    b = [[Fraction(0)] * n for _ in range(n)]
    for i, j in LINES:
        for u, v in ((i, j), (j, i)):
            if u:
                b[u - 1][u - 1] += 1
                if v:
                    b[u - 1][v - 1] -= 1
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
    theta = lambda bus, k: inv[bus - 1][k] if bus else Fraction(0)
    rows = [[(theta(i, k) - theta(j, k)) * 10**6 for k in range(n)] for i, j in LINES]
    assert all(v.denominator == 1 for r in rows for v in r)
    return [[int(v) for v in r] for r in rows]


def network():
    rows = ptdfs()
    words = [1, len(LINES), BUSES - 1] + [v % 2**64 for r in rows for v in r]
    print("#[" + ", ".join(str(w) for w in words) + "]")
    for (i, j), r in zip(LINES, rows):
        print(f"  line {i}-{j}: {r}")


def limit(args):
    rating, kv = int(args[0]), float(args[1])
    print(math.floor(rating * math.sqrt(3) * 0.95 * kv * 1000 * 0.95 / 1000))


def check(args):
    vals = [int(a) for a in args]
    rows = ptdfs()
    k = BUSES - 1
    lows, highs, limits = vals[0:2 * k:2], vals[1:2 * k:2], vals[2 * k:]
    for line, r in enumerate(rows):
        lo = sum(min(p * a, p * b) for p, a, b in zip(r, lows, highs))
        hi = sum(max(p * a, p * b) for p, a, b in zip(r, lows, highs))
        print(f"line {line}: flow from {lo / 1e6:.0f} to {hi / 1e6:.0f} kW, limit {limits[line]}")
        if not (-limits[line] * 10**6 <= lo and hi <= limits[line] * 10**6):
            print(f"overload {line}")
            return
    print("accepted")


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
        case _:
            sys.exit(__doc__)


if __name__ == "__main__":
    main()
