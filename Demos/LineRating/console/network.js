// The WSCC 9-bus system of the console, as Demos/LineRating/console.md describes it: the branches
// of Anderson and Fouad, MATPOWER's case9, with reactances per unit on 100 MVA, run at 138 kV.
// `ptdfs` computes the power transfer distribution factors of a set of branches with exact
// rational arithmetic for injections at the buses 2 to 9 withdrawn at the slack bus 1.  `PTDF`
// holds them in floating point, the plant's flow model, and `GRID9` the grid table in ppm rounded
// to the nearest integer, the reference model's table until the module exports the 9-bus check.

export const KV = 138;

/** The sites of the map, on its 820 × 560 canvas with y downward. */
export const SITES = [
  { id: "alder", name: "Alder GS", buses: [1, 4], kind: "generator", x: 430, y: 470 },
  { id: "birch", name: "Birch GS", buses: [2, 7], kind: "generator", x: 150, y: 150 },
  { id: "cedar", name: "Cedar GS", buses: [3, 9], kind: "generator", x: 690, y: 160 },
  { id: "elm", name: "Elm Grove", buses: [5], kind: "load", x: 210, y: 360, peak: 330 },
  { id: "fairview", name: "Fairview", buses: [6], kind: "load", x: 640, y: 380, peak: 240 },
  { id: "hollis", name: "Hollis", buses: [8], kind: "load", x: 420, y: 90, peak: 275 },
];

/** The generators' limits in MW. */
export const GENERATORS = {
  alder: { min: 200, max: 250 },
  birch: { min: 100, max: 450 },
  cedar: { min: 50, max: 325 },
};

/** The branches in the order of the grid table: the dynamically rated lines, then the
transformers.  A line's azimuth is the bearing of its chord on the map, which serves as the
azimuth of its critical span, and its stations are the weather stations whose bounds it takes. */
export const BRANCHES = [
  { id: "4-5", from: 4, to: 5, x: "0.085", name: "Alder–Elm Grove", azimuth: 117,
    stations: ["elm"], path: [[430, 470], [330, 424], [210, 360]], monitor: [300, 408] },
  { id: "4-6", from: 4, to: 6, x: "0.092", name: "Alder–Fairview", azimuth: 67,
    stations: ["cedar"], path: [[430, 470], [560, 414], [640, 380]], monitor: [535, 425] },
  { id: "5-7", from: 5, to: 7, x: "0.161", name: "Elm Grove–Birch", azimuth: 164,
    stations: ["elm"], path: [[210, 360], [184, 270], [150, 150]], monitor: [178, 250] },
  { id: "6-9", from: 6, to: 9, x: "0.170", name: "Fairview–Cedar", azimuth: 13,
    stations: ["cedar"], path: [[640, 380], [664, 300], [676, 236], [690, 160]], monitor: [669, 270] },
  { id: "7-8", from: 7, to: 8, x: "0.072", name: "Birch–Hollis", azimuth: 77,
    stations: ["hollis"], path: [[150, 150], [232, 136], [322, 106], [420, 90]], monitor: [280, 122] },
  { id: "8-9", from: 8, to: 9, x: "0.1008", name: "Hollis–Cedar", azimuth: 105,
    stations: ["hollis", "cedar"], path: [[420, 90], [520, 104], [610, 136], [690, 160]],
    monitor: [566, 121] },
  { id: "1-4", from: 1, to: 4, x: "0.0576", name: "T1", mva: 250 },
  { id: "2-7", from: 2, to: 7, x: "0.0625", name: "T2", mva: 450 },
  { id: "3-9", from: 3, to: 9, x: "0.0586", name: "T3", mva: 325 },
];

export const LINES = BRANCHES.filter(b => !b.mva);

/** The buses of the grid table besides the slack bus 1. */
export const BUSES = [2, 3, 4, 5, 6, 7, 8, 9];

const gcd = (a, b) => {
  a = a < 0n ? -a : a;
  b = b < 0n ? -b : b;
  while (b) [a, b] = [b, a % b];
  return a;
};

/** A rational number n / d with d > 0 in lowest terms. */
function q(n, d = 1n) {
  if (d < 0n) [n, d] = [-n, -d];
  const g = gcd(n, d) || 1n;
  return { n: n / g, d: d / g };
}
const add = (a, b) => q(a.n * b.d + b.n * a.d, a.d * b.d);
const sub = (a, b) => q(a.n * b.d - b.n * a.d, a.d * b.d);
const mul = (a, b) => q(a.n * b.n, a.d * b.d);
const div = (a, b) => q(a.n * b.d, a.d * b.n);

function decimal(text) {
  const [whole, frac = ""] = text.split(".");
  return q(BigInt(whole + frac), 10n ** BigInt(frac.length));
}

/** The exact PTDFs of `branches`, one row per branch and one column per bus of `BUSES`: the flow
from the branch's first bus to its second for a unit injection at the bus, withdrawn at bus 1. */
export function ptdfs(branches) {
  const n = BUSES.length;
  const index = bus => BUSES.indexOf(bus);
  const b = Array.from({ length: n }, () => Array.from({ length: n }, () => q(0n)));
  for (const br of branches) {
    const y = div(q(1n), decimal(br.x));
    for (const [u, v] of [[br.from, br.to], [br.to, br.from]]) {
      if (u === 1) continue;
      b[index(u)][index(u)] = add(b[index(u)][index(u)], y);
      if (v !== 1) b[index(u)][index(v)] = sub(b[index(u)][index(v)], y);
    }
  }
  const inv = Array.from({ length: n }, (_, r) => Array.from({ length: n }, (_, c) => q(r === c ? 1n : 0n)));
  for (let c = 0; c < n; c++) {
    let p = c;
    while (b[p][c].n === 0n) p++;
    [b[c], b[p]] = [b[p], b[c]];
    [inv[c], inv[p]] = [inv[p], inv[c]];
    const pivot = b[c][c];
    b[c] = b[c].map(x => div(x, pivot));
    inv[c] = inv[c].map(x => div(x, pivot));
    for (let r = 0; r < n; r++) {
      if (r === c || b[r][c].n === 0n) continue;
      const f = b[r][c];
      b[r] = b[r].map((x, j) => sub(x, mul(f, b[c][j])));
      inv[r] = inv[r].map((x, j) => sub(x, mul(f, inv[c][j])));
    }
  }
  const theta = (bus, k) => (bus === 1 ? q(0n) : inv[index(bus)][k]);
  return branches.map(br => BUSES.map((_, k) =>
    div(sub(theta(br.from, k), theta(br.to, k)), decimal(br.x))));
}

const EXACT = ptdfs(BRANCHES);

/** The PTDFs of the intact network in floating point. */
export const PTDF = EXACT.map(row => row.map(x => Number(x.n) / Number(x.d)));

/** `round` of Mathlib, ⌊x + 1/2⌋, of a rational. */
function roundHalfUp(x) {
  const n = 2n * x.n + x.d;
  const d = 2n * x.d;
  return n >= 0n ? n / d : -((-n + d - 1n) / d);
}

/** The PTDFs in ppm rounded to the nearest integer. */
export const PTDF_PPM = EXACT.map(row => row.map(x => roundHalfUp(mul(x, q(1000000n)))));

/** The grid table of `checkWith` for the WSCC 9-bus system. */
export const GRID9 = [1n, BigInt(BRANCHES.length), BigInt(BUSES.length),
  ...PTDF_PPM.flat().map(v => BigInt.asUintN(64, v))];

/** The PTDFs in floating point of the network without the branch `id`. */
export function ptdfWithout(id) {
  return ptdfs(BRANCHES.filter(b => b.id !== id)).map(row => row.map(x => Number(x.n) / Number(x.d)));
}

/** The DC flows in MW of the injections `p` in MW at the buses of `BUSES`, under the PTDFs
`ptdf`, whose rows follow `branches`. */
export function flows(ptdf, p) {
  return ptdf.map(row => row.reduce((s, f, k) => s + f * p[k], 0));
}

/** `limit_kw` of tests/linerating/ieee738.py: the limit in kW of a rating in amperes at 0.95 per
unit voltage and a power factor of 0.95, rounded down. */
export function limitKw(rating, kv) {
  return Math.floor(rating * Math.sqrt(3) * 0.95 * kv * 1000 * 0.95 / 1000);
}

/** The limits in kW of a transformer per MVA of its rating: the design's rule, 950, and the
page's provisional rule, 1,000, which the page uses until the user decides.  Under the design's
rule, T1's limit is 237.5 MW, below the worst case of T1 over the check's box when Alder, the slack,
is scheduled at its minimum of 200 MW, and T2's is 427.5 MW, below Birch's maximum of 450 MW. */
export const DESIGN_KW_PER_MVA = 950;
export const TRANSFORMER_KW_PER_MVA = 1000;

/** The limit in kW of a transformer of `mva` MVA at `perMva` kW per MVA. */
export const transformerKw = (mva, perMva = TRANSFORMER_KW_PER_MVA) => mva * perMva;

/** The current in A of a flow of `mw` MW at `KV` kV with the voltage-and-power-factor product
`vpf`. */
export const currentOf = (mw, vpf) => (Math.abs(mw) * 1e6) / (Math.sqrt(3) * KV * 1e3 * vpf);
