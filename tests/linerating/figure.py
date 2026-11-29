# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Draws the line rating demo's figure as SVG from the module's results.

    uv run tests/linerating/figure.py OUT [--module PATH] [--host PATH]

The left panel shows the steady-state rating that the module's export `rate` returns for the test
lines against the wind speed bound, at every 1 cm/s from 0 to 6 m/s, for three snapshots: the
worked examples' summer afternoon, ambient 35 to 40 C and irradiance up to 1,000 W/m2, winter day,
ambient 0 to 5 C and up to 300 W/m2, and winter night, ambient 0 to 5 C and no sun.  The conductor
bound of each snapshot is 20 C above its ambient bound, and its direction interval admits every
direction, so that the rating takes no credit for the attack angle and is the same for each of the
six lines, of which the calls name line 4, 7-8.  The marked points are the worked examples'
ratings.  The right panel shows, for each line of the test grid, the range of its
DC flow over the worked examples' box of injections, from the PTDFs of `ieee738.grid_table`,
against the limits of the ratings 778 A and 1,307 A at 230 kV, and colors each line by the limit
of the accepted assignment that it carries.  The script requires each result of the module to
equal the mirror's, the accepted assignment to be accepted, and the limit of 778 A on every line
to be rejected for line 0-1.  The exit status is 0 when the figure is drawn, 1 when a result
differs, and 2 for a usage error.
"""
import argparse
import sys
from pathlib import Path

import ieee738
import linerating

W, H = 1060, 520
TOP, BOTTOM = 104, 458

# The snapshots: name, ambient bounds and conductor bound in cK, irradiance bound, class, and the
# wind bound of the worked example on the curve, in cm/s.
SNAPSHOTS = [
    ("summer afternoon: air 35 to 40 °C, sun to 1,000 W/m²", 30815, 31315, 33315, 1000, 2, 61),
    ("winter day: air 0 to 5 °C, sun to 300 W/m²", 27315, 27815, 29315, 300, 1, 300),
    ("winter night: air 0 to 5 °C, no sun", 27315, 27815, 29315, 0, 3, 0),
]
WIND_MAX = 600
AMPS = (600, 1600)

BOX = [(300000, 600000), (-500000, -200000), (-300000, 0)]
KV = 230
SUMMER, WINTER = 778, 1307
ASSIGNED = [WINTER, WINTER, SUMMER, SUMMER, SUMMER]
FLOWS = (-500, 500)

STYLE = """<style>.bg{fill:#fcfcfb} text{fill:#0b0b0b} .t2{fill:#52514e}
.gridl{stroke:#e1e0d9} .inkl{stroke:#52514e}
.l1{stroke:#2a78d6} .l2{stroke:#eb6834} .l3{stroke:#1baf7a}
.m1{fill:#2a78d6} .m2{fill:#eb6834} .m3{fill:#1baf7a}
.ring{stroke:#fcfcfb}
@media (prefers-color-scheme: dark){.bg{fill:#1a1a19} text{fill:#f0efec} .t2{fill:#c3c2b7}
.gridl{stroke:#2c2c2a} .inkl{stroke:#c3c2b7}
.l1{stroke:#3987e5} .l2{stroke:#d95926} .l3{stroke:#199e70}
.m1{fill:#3987e5} .m2{fill:#d95926} .m3{fill:#199e70}
.ring{stroke:#1a1a19}}
text{font-family:system-ui,-apple-system,"Segoe UI",sans-serif}</style>"""


class Difference(Exception):
    pass


def compare(name, words, got, want):
    if got != want:
        raise Difference(f"{name} {words}: module {got}, mirror {want}")
    return got


def ratings(args):
    """The module's rating of each snapshot at each wind bound from 0 to WIND_MAX cm/s."""
    out = []
    for _, low, high, conductor, sun, _, _ in SNAPSHOTS:
        row = []
        for v in range(WIND_MAX + 1):
            words = [3, 0, conductor, low, high, v, sun, 0, 3600, 4]
            status, rating, _ = compare("rate", words, linerating.rate_call(args, words),
                                        ieee738.rate_words(words))
            if status != 0:
                raise Difference(f"rate {words}: status {status}")
            row.append(rating)
        out.append(row)
    return out


def check(args, limits):
    words = [1] + [w % ieee738.WORD for pair in BOX for w in pair] + limits
    return compare("check", words, linerating.check_call(args, words), ieee738.check_words(words))


def flows():
    """The least and largest DC flow of each line over BOX, in MW."""
    out = []
    for row in ieee738.ptdfs():
        low = sum(min(p * a, p * b) for p, (a, b) in zip(row, BOX))
        high = sum(max(p * a, p * b) for p, (a, b) in zip(row, BOX))
        out.append((low / 10**9, high / 10**9))
    return out


def fmt(x):
    return f"{x:.1f}"


def svg(curves, ranges, limits):
    out = []
    add = out.append
    add(f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" '
        'role="img" aria-labelledby="fig-title fig-desc">')
    add('<title id="fig-title">Dynamic ratings of a Drake conductor and the DC flows of the test '
        'grid against their limits</title>')
    add('<desc id="fig-desc">Left: the steady-state rating that the verified module returns for a '
        'Drake ACSR conductor with a maximum temperature of 100 °C against the lower bound of the '
        'wind speed, for a summer afternoon, a winter day, and a winter night.  The rating is flat '
        'up to 1 m/s, where natural convection dominates the cooling, and rises with the wind '
        'from there to 5 m/s, the cooling table\'s last speed.  The marked points are the worked '
        f'examples\' ratings of {curves[0][61]}, {curves[1][300]}, and {curves[2][0]} A.  Right: '
        'the range of the DC flow of each line of the four-bus test grid over the box of '
        'injections, against the limits of the summer rating of 778 A and the winter rating of '
        '1,307 A at 230 kV.  Lines 0-1 and 1-2 exceed the summer limit and lie within the winter '
        'limit, and the other lines lie within the summer limit, so the check accepts the box with '
        'those limits.</desc>')
    add(STYLE)
    add(f'<rect class="bg" width="{W}" height="{H}"/>')
    for i, (name, *_, k, _) in enumerate(SNAPSHOTS):
        x = 84 + 260 * i
        title, detail = name.split(": ")
        add(f'<line class="l{k}" x1="{x}" y1="30" x2="{x + 22}" y2="30" stroke-width="2" '
            'stroke-linecap="round"/>')
        add(f'<circle class="m{k}" cx="{x + 11}" cy="30" r="4"/>')
        add(f'<text x="{x + 30}" y="34" font-size="13">{title}</text>')
        add(f'<text class="t2" x="{x + 30}" y="50" font-size="11">{detail}</text>')

    # The left panel.
    x0, x1 = 84, 560
    px = lambda v: x0 + (x1 - x0) * v / WIND_MAX
    py = lambda a: BOTTOM - (BOTTOM - TOP) * (a - AMPS[0]) / (AMPS[1] - AMPS[0])
    add(f'<text x="{x0}" y="70" font-size="14" font-weight="600">Steady-state rating of a Drake '
        'conductor at 100 °C</text>')
    for a in range(AMPS[0], AMPS[1] + 1, 200):
        add(f'<line class="gridl" x1="{x0}" y1="{fmt(py(a))}" x2="{x1}" y2="{fmt(py(a))}" '
            'stroke-width="1"/>')
        add(f'<text class="t2" x="{x0 - 8}" y="{fmt(py(a) + 4)}" font-size="11" '
            f'text-anchor="end">{a:,} A</text>')
    for v in range(0, WIND_MAX + 1, 100):
        add(f'<line class="gridl" x1="{fmt(px(v))}" y1="{TOP}" x2="{fmt(px(v))}" y2="{BOTTOM}" '
            'stroke-width="1"/>')
        add(f'<text class="t2" x="{fmt(px(v))}" y="476" font-size="11" '
            f'text-anchor="middle">{v // 100}</text>')
    add(f'<text class="t2" x="{fmt((x0 + x1) / 2)}" y="498" font-size="12" '
        'text-anchor="middle">lower bound of the wind speed, m/s</text>')
    for (_, *_, k, example), row in zip(SNAPSHOTS, curves):
        points = []
        for v, a in enumerate(row):
            if v and a != row[v - 1]:
                points.append((v, row[v - 1]))
            if v in (0, WIND_MAX) or a != row[v - 1]:
                points.append((v, a))
        path = " ".join(f"{fmt(px(v))},{fmt(py(a))}" for v, a in points)
        add(f'<polyline class="l{k}" fill="none" stroke-width="2" stroke-linejoin="round" '
            f'stroke-linecap="round" points="{path}"/>')
        a = row[example]
        add(f'<circle class="m{k} ring" cx="{fmt(px(example))}" cy="{fmt(py(a))}" r="5" '
            'stroke-width="2"/>')
        add(f'<text x="{fmt(px(example) + 8)}" y="{fmt(py(a) + (16 if k == 1 else -9))}" '
            f'font-size="11">{a:,} A</text>')

    # The right panel.
    x0, x1 = 660, 940
    py = lambda f: BOTTOM - (BOTTOM - TOP) * (f - FLOWS[0]) / (FLOWS[1] - FLOWS[0])
    add(f'<text x="{x0}" y="70" font-size="14" font-weight="600">DC flows of the test grid over '
        'the box</text>')
    for f in range(FLOWS[0], FLOWS[1] + 1, 100):
        add(f'<line class="gridl" x1="{x0}" y1="{fmt(py(f))}" x2="{x1}" y2="{fmt(py(f))}" '
            'stroke-width="1"/>')
        label = f"{f:,}".replace("-", "−")
        add(f'<text class="t2" x="{x0 - 8}" y="{fmt(py(f) + 4)}" font-size="11" '
            f'text-anchor="end">{label} MW</text>')
    for rating, k in [(SUMMER, 2), (WINTER, 1)]:
        mw = limits[rating] / 1000
        for f in (mw, -mw):
            add(f'<line class="l{k}" x1="{x0}" y1="{fmt(py(f))}" x2="{x1}" y2="{fmt(py(f))}" '
                'stroke-width="1.5" stroke-dasharray="5 4"/>')
        add(f'<text class="t2" x="{x1 + 8}" y="{fmt(py(mw) + 4)}" font-size="11">{rating:,} A: '
            f'{mw:.1f} MW</text>')
        add(f'<text class="t2" x="{x1 + 8}" y="{fmt(py(-mw) + 4)}" font-size="11">'
            f'−{mw:.1f} MW</text>')
    step = (x1 - x0) / len(ranges)
    for l, ((low, high), (i, j), rating) in enumerate(zip(ranges, ieee738.LINES, ASSIGNED)):
        cx = x0 + step * (l + 0.5)
        k = 1 if rating == WINTER else 2
        add(f'<rect class="m{k}" x="{fmt(cx - 11)}" y="{fmt(py(high))}" width="22" '
            f'height="{fmt(py(low) - py(high))}"/>')
        add(f'<text class="t2" x="{fmt(cx)}" y="476" font-size="11" '
            f'text-anchor="middle">{i}–{j}</text>')
    add(f'<text class="t2" x="{fmt((x0 + x1) / 2)}" y="498" font-size="12" '
        'text-anchor="middle">line, between buses</text>')
    add('</svg>')
    return "\n".join(out) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("out", type=Path)
    parser.add_argument("--module", type=Path,
                        default=linerating.ROOT / "build/verified/linerating.wasm")
    parser.add_argument("--host", type=Path,
                        default=linerating.ROOT / "build/tools/leanexe-wasmtime-host")
    args = parser.parse_args()
    limits = {r: ieee738.limit_kw(r, KV) for r in (SUMMER, WINTER)}
    try:
        curves = ratings(args)
        if check(args, [limits[r] for r in ASSIGNED]) != (0, 0):
            raise Difference("the accepted assignment is rejected")
        if check(args, [limits[SUMMER]] * len(ASSIGNED)) != (5, 0):
            raise Difference("the summer limit on every line is not rejected for line 0-1")
    except Difference as e:
        print(e, file=sys.stderr)
        sys.exit(1)
    args.out.write_text(svg(curves, flows(), limits))


if __name__ == "__main__":
    main()
