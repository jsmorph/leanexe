// The weather of the console's scenarios and the loads' daily shape.  A scenario gives each
// station a value of each quantity at each hour, which the page interpolates linearly, and can
// mark a step: the value holds from the previous knot until the step's time and then jumps.  The
// true weather is the scenario's value plus seeded noise of fixed bounds: ambient within ±0.2 C,
// wind speed within ±0.25 m/s, direction within ±5 degrees, and irradiance within ±3 %.

import { noise } from "./random.js";

export const STATIONS = [
  { id: "hollis", name: "Hollis WX", x: 470, y: 148 },
  { id: "cedar", name: "Cedar WX", x: 744, y: 300 },
  { id: "elm", name: "Elm Grove WX", x: 60, y: 470 },
];

export const QUANTITIES = ["ambient", "wind", "from", "irradiance"];

/** The bounds of the true weather's noise around the scenario. */
export const NOISE = { ambient: 0.2, wind: 0.25, from: 5, irradiance: 0.03 };

/** The load factors at hours 0 to 23. */
export const LOAD_SHAPE = [0.62, 0.58, 0.56, 0.55, 0.56, 0.60, 0.66, 0.72, 0.78, 0.83, 0.87, 0.91,
  0.94, 0.96, 0.98, 0.99, 1.00, 1.00, 0.98, 0.94, 0.88, 0.80, 0.72, 0.66];

/** The load factor at time `t`, s. */
export function loadFactor(t) {
  const h = Math.min(Math.max(t / 3600, 0), 24);
  const i = Math.min(Math.floor(h), 23);
  const f = h - i;
  return (1 - f) * LOAD_SHAPE[i] + f * LOAD_SHAPE[(i + 1) % 24];
}

const HOT = [
  [0, 24.0, 2.6, 300, 0], [3, 22.3, 2.7, 302, 0], [6, 23.4, 3.0, 298, 20], [9, 29.4, 2.6, 300, 520],
  [12, 34.0, 1.8, 298, 930], [13, 35.1, 1.6, 298, 960], [15, 36.6, 1.3, 297, 860],
  [16, 37.0, 1.2, 297, 760], [16.5, 36.8, 1.0, 246, 690, true], [17, 36.4, 1.0, 246, 620],
  [18, 35.2, 1.4, 244, 450], [20, 31.5, 2.6, 236, 90], [21, 29.8, 2.9, 235, 0], [23, 27.0, 3.0, 232, 0],
];

const CALM = [
  [0, 27.0, 1.8, 200, 0], [3, 25.5, 1.6, 205, 0], [6, 26.5, 1.4, 210, 20], [9, 32.5, 1.0, 215, 540],
  [11, 36.2, 0.6, 218, 860], [12, 38.0, 0.4, 220, 940], [13, 39.4, 0.35, 220, 970],
  [15, 40.6, 0.3, 225, 870], [16, 41.0, 0.3, 225, 770], [17, 40.4, 0.3, 225, 630],
  [18, 39.0, 0.35, 230, 460], [19, 37.5, 0.4, 230, 280], [20, 35.5, 0.8, 230, 90],
  [21, 33.8, 1.0, 235, 0], [23, 31.0, 1.2, 235, 0],
];

const FRONT = [
  ...HOT.filter(k => k[0] < 20),
  [20, 24.0, 6.0, 330, 90, true], [21, 23.0, 5.5, 335, 0], [23, 21.5, 4.5, 340, 0],
];

/** The scenarios: Hollis WX's knots, as hour, ambient C, wind m/s, from degrees, irradiance
W/m2, and step, and the other stations' offsets in ambient, wind, and direction. */
export const SCENARIOS = [
  { name: "Hot afternoon, wind veers at 16:30", hollis: HOT,
    offsets: { cedar: [0.7, 0.6, 10], elm: [1.0, 0.2, 5] } },
  { name: "Calm heat wave", hollis: CALM,
    offsets: { cedar: [0.7, 0.1, 10], elm: [1.0, 0.05, 5] } },
  { name: "Cold front at 20:00", hollis: FRONT,
    offsets: { cedar: [0.7, 0.6, 10], elm: [1.0, 0.2, 5] } },
];

/** The shorter signed difference b - a of two directions, in (-180, 180]. */
export function turn(a, b) {
  const d = (((b - a) % 360) + 360) % 360;
  return d > 180 ? d - 360 : d;
}

const wrap = a => ((a % 360) + 360) % 360;

/** The value of `quantity` at time `t` on the knots `knots`, each { t, ambient, wind, from,
irradiance, step }. */
export function valueAt(knots, quantity, t) {
  if (t <= knots[0].t) return knots[0][quantity];
  for (let i = 0; i + 1 < knots.length; i++) {
    const a = knots[i];
    const b = knots[i + 1];
    if (t >= b.t) continue;
    if (b.step) return a[quantity];
    const f = (t - a.t) / (b.t - a.t);
    if (quantity === "from") return wrap(a.from + f * turn(a.from, b.from));
    return a[quantity] + f * (b[quantity] - a[quantity]);
  }
  return knots[knots.length - 1][quantity];
}

/** Each station's knots of the scenario `scenario`: Hollis WX's knots at every hour and at each
step, and the other stations' with their offsets. */
export function stationKnots(scenario) {
  const table = scenario.hollis.map(([h, ambient, wind, from, irradiance, step]) =>
    ({ t: h * 3600, ambient, wind, from, irradiance, step: Boolean(step) }));
  const times = new Set([...Array.from({ length: 24 }, (_, h) => h * 3600),
    ...table.filter(k => k.step).map(k => k.t)]);
  const hourly = [...times].sort((a, b) => a - b).map(t => {
    const exact = table.find(k => k.t === t);
    if (exact) return { ...exact };
    const k = { t, step: false };
    for (const q of QUANTITIES) k[q] = valueAt(table, q, t);
    return k;
  });
  const out = { hollis: hourly };
  for (const [id, [da, dw, dd]] of Object.entries(scenario.offsets)) {
    out[id] = hourly.map(k => ({ ...k, ambient: k.ambient + da, wind: k.wind + dw,
      from: wrap(k.from + dd) }));
  }
  return out;
}

const STREAMS = { hollis: 0, cedar: 1, elm: 2 };
const PERIODS = { ambient: 60, wind: 20, from: 30, irradiance: 60 };

/** The true weather at station `id` at time `t`: the scenario's value plus noise, or the
scenario's value when `exact`. */
export function trueWeather(knots, id, t, seed, exact) {
  const s = {};
  for (const q of QUANTITIES) s[q] = valueAt(knots[id], q, t);
  if (exact) return s;
  const n = (q, i) => noise(seed, 10 * STREAMS[id] + i, PERIODS[q], t);
  return {
    ambient: s.ambient + NOISE.ambient * n("ambient", 0),
    wind: Math.max(0, s.wind + NOISE.wind * n("wind", 1)),
    from: wrap(s.from + NOISE.from * n("from", 2)),
    irradiance: Math.max(0, s.irradiance * (1 + NOISE.irradiance * n("irradiance", 3))),
  };
}

/** The least and the greatest value of `quantity` over [a, b] on the knots, sampled every 10 s,
which includes every knot of the hourly table. */
export function forecastRange(knots, quantity, a, b) {
  const values = [];
  for (let t = a; t <= b; t += 10) values.push(valueAt(knots, quantity, t));
  if (quantity === "from") return arcOf(values);
  return [Math.min(...values), Math.max(...values)];
}

/** The least arc [lo, hi], hi - lo < 360, clockwise from lo, that holds the directions `values`,
when they span less than 180 degrees. */
export function arcOf(values) {
  const r = values[0];
  const rel = values.map(v => r + turn(r, v));
  return [Math.min(...rel), Math.max(...rel)];
}

/** The least arc that holds the arcs `a` and `b`, each [lo, hi] clockwise from lo. */
export function unionArc(a, b) {
  const wa = a[1] - a[0];
  const wb = b[1] - b[0];
  const fromA = Math.max(wa, wrap(b[0] - a[0]) + wb);
  const fromB = Math.max(wb, wrap(a[0] - b[0]) + wa);
  return fromA <= fromB ? [a[0], a[0] + Math.min(fromA, 360)] : [b[0], b[0] + Math.min(fromB, 360)];
}
