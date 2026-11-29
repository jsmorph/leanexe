// The console's simulation of one scenario day, after Demos/LineRating/console.md.  The grid and
// the sensors advance in steps of 10 s and the conductors' temperatures in forward Euler substeps
// of 1 s.  Five minutes before each 15-minute window, the console rates each line from the
// forecast bounds for the window and dispatches; at the window's start it rates each line again,
// and these ratings are in force until their expiry.  Every rating and short-term duration comes
// from `world.calls`, which routes it to the module, and the network check goes to the module's
// 9-bus export or, until the module has one, to the reference model.  The premise monitor compares
// the words of each line's rating in force with the plant's true values over the window.
//
// A run is deterministic given its world: the stations' knots, the seed of the noise, and the
// events, each a fault or an operator action with its time.  `world.exact` runs the plant on the
// scenario's values with exact sensors, which the forecast after the present uses.

import { BRANCHES, BUSES, currentOf, flows, GENERATORS, KV, limitKw, LINES, PTDF, PTDF_PPM,
  ptdfWithout, SITES, transformerKw } from "./network.js";
import { attackAngle, advance, cooling, steadyTemperature, T_MAX } from "./physics.js";
import { noise } from "./random.js";
import { coolCoeff, LINE, RATE_STATUS } from "./reference.js";
import { arcOf, forecastRange, loadFactor, STATIONS, trueWeather, turn, unionArc } from "./weather.js";
import { rateWords, SENSOR_ERROR, SPREAD, stationBounds, worseBounds } from "./words.js";

export const STEP = 10;
export const WINDOW = 900;
export const LEAD = 300;
export const RAMP = 60;
export const DAY = 86400;
export const STEPS = DAY / STEP;
export const VPF = 0.97;
export const KAPPA_VPF = 0.95 * 0.95;
export const STATIC_RATING = 1025;
export const BOX_MW = 10;
export const MAX_SHED = 15;
export const PLAN_MARGIN = 0.02;

/** The faults and their settings without a fault. */
export const NO_FAULTS = { direction: 0, anemometer: 0, thermometer: 0, monitor: 0,
  monitorLine: null, spread: "normal", pastCheck: false, sag: 1, elevation: false, open: null };

/** The operator's settings at midnight. */
export const OPERATOR = { mode: "economic", birch: 370, cedar: 275, level: 1, spread: 0.02 };

/** The premises that the monitor compares, with the Lean premise and the theorem. */
export const PREMISES = [
  { id: "start", name: "Conductor at the snapshot", lean: "ModelUntil.temp_start", theorem: "rate_sound" },
  { id: "ambient", name: "Ambient in the interval", lean: "ModelUntil.ambient", theorem: "rate_sound" },
  { id: "wind", name: "Wind speed at least the bound", lean: "ModelUntil.wind", theorem: "rate_sound" },
  { id: "direction", name: "Wind direction in the interval", lean: "ModelUntil.direction", theorem: "rate_sound" },
  { id: "irradiance", name: "Irradiance at most the bound", lean: "ModelUntil.irradiance", theorem: "rate_sound" },
  { id: "cooling", name: "Cooling at least the table", lean: "ModelUntil.cooling", theorem: "rate_sound" },
  { id: "carries", name: "Current at most the rating", lean: "Carries", theorem: "rate_sound" },
  { id: "hlim", name: "Limit plus margin, times κ, at most the rating", lean: "hlim", theorem: "network_wscc_safe" },
  { id: "kappa", name: "Current at most κ times the flow", lean: "hcur", theorem: "network_wscc_safe" },
  { id: "box", name: "Injections in the checked box", lean: "InBox", theorem: "network_wscc_safe" },
  { id: "ptdf", name: "Flows follow the DC model of the reactances", lean: "Model.Solves", theorem: "network_wscc_safe" },
];

/** The bound of the margin of every box that `checkWscc` accepts, `wscc_margin_le`, in kW, and the
reduction of every line's limit that covers it. */
export const WSCC_MARGIN_KW = 8 * 2 ** 24 / (2 * 1e6);
export const LIMIT_REDUCTION_KW = 68;

/** κ in A per kW: 1 / (√3 V pf) with V in kV, at 0.95 per unit of 138 kV and a power factor of
0.95. */
export const KAPPA = 1 / (Math.sqrt(3) * 0.95 * KV * 0.95);


/** The premise of `short_sound` beyond those of `ModelUntil` that the plant can break: the
current stays at most the proposed short-term current.  `ShortUntil`'s other premises, cooling at
least 0 above ambient and a heat capacity of at least 1,300 J/(m K), hold in the plant. */
export const SHORT_CARRIES = { id: "shortCarries", name: "Current at most the short-term current",
  lean: "Carries, of ShortUntil", theorem: "short_sound" };

/** The premises of `ModelUntil`, which `short_sound` shares with `rate_sound`. */
export const MODEL_PREMISES = ["start", "ambient", "wind", "direction", "irradiance", "cooling"];

/** The failed premises of `short_sound` in the record `rec` up to time `t`. */
export function shortFailures(rec, t) {
  const sh = rec.short;
  const failed = MODEL_PREMISES.filter(id => rec.fail[id] !== undefined && rec.fail[id] <= Math.min(t, sh.until));
  if (sh.fail.carries !== undefined && sh.fail.carries <= t) failed.push("carries");
  return failed;
}

const LOADS = SITES.filter(s => s.kind === "load");
const HOLLIS_BUS = 8;
const STATION_INDEX = Object.fromEntries(STATIONS.map((s, i) => [s.id, i]));
const READINGS = 600 / STEP;
/** The premises that fail at one time, from the words `words` of an accepted rating `rating`
and the plant's true values `v`: `start`, the conductor temperature in C at the snapshot time, or
null at other times; `ambient` in C; `wind` in m/s; `irradiance` in W/m2; `current` in A; `vpf`,
the voltage-and-power-factor product; `cooling`, the ratio of the cooling at T_max to the table's
bound at the true wind speed; `inBox`, whether the injections lie in the box of the window's
check; and `open`, an open branch or null. */
export function failures(words, rating, v) {
  const ambCk = v.ambient * 100 + 27315;
  return {
    start: v.start !== null && v.start * 100 + 27315 > Number(words[2]),
    ambient: ambCk < Number(words[3]) || ambCk > Number(words[4]),
    wind: v.wind * 100 < Number(words[5]),
    irradiance: v.irradiance > Number(words[6]),
    direction: v.direction !== null && (((Math.floor(v.direction * 10) - Number(words[7])) % 3600) + 3600) % 3600 > Number(words[8]),
    cooling: v.cooling < 1,
    carries: v.current > rating,
    hlim: !v.hlim,
    kappa: v.vpf < KAPPA_VPF,
    box: !v.inBox,
    ptdf: v.open !== null,
  };
}

/** Whether the injections `p` lie on the ramp from the box `b1` to the box `b2`, `InRamp` of
Demos/LineRating/NetworkRamp.lean in the form of `inRamp_iff`: for one μ in [0, 1], each bus's
injection lies between μ times the low ends of `b1` plus 1 − μ times those of `b2` and the same
combination of the high ends.  Each bus bounds μ by two linear inequalities, and the test
intersects their intervals with [0, 1]. */
export function inRamp(b1, b2, p, tol = 1e-6) {
  let lo = 0;
  let hi = 1;
  const atMost = (a, b) => {
    if (a > 0) hi = Math.min(hi, b / a);
    else if (a < 0) lo = Math.max(lo, b / a);
    else if (b < 0) lo = Infinity;
  };
  p.forEach((x, k) => {
    atMost(b1.lo[k] - b2.lo[k], x - b2.lo[k] + tol);
    atMost(-(b1.hi[k] - b2.hi[k]), -(x - b2.hi[k]) + tol);
  });
  return lo <= hi + 1e-12;
}

/** The ratio of the cooling at T_max in the weather `w` to the least bound that the premise
`ModelUntil.cooling` states at the wind speed and the attack angle `phi` in degrees against the
profile's axis: the largest coefficient of the entries whose speed and angle are at most those,
times the difference from ambient. */
export function coolingRatio(w, phi) {
  const h = Number(coolCoeff(LINE, BigInt(Math.floor(w.wind * 100)), BigInt(Math.floor(phi * 10))));
  const bound = (h * (Number(LINE[1]) - (w.ambient * 100 + 27315))) / 1e9;
  return bound > 0 ? cooling(T_MAX, w) / bound : Infinity;
}

const fmt = (x, d = 0) => x.toLocaleString("en-US", { minimumFractionDigits: d, maximumFractionDigits: d });

/** The loads in MW at time `t` at the level `level`, in the order of `LOADS`. */
export function loadsAt(t, level) {
  return LOADS.map(s => s.peak * level * loadFactor(t));
}

/** The injections in MW at the buses of `BUSES`. */
function injections(birch, cedar, loads) {
  const p = BUSES.map(() => 0);
  p[BUSES.indexOf(2)] = birch;
  p[BUSES.indexOf(3)] = cedar;
  LOADS.forEach((s, i) => { p[BUSES.indexOf(s.buses[0])] = -loads[i]; });
  return p;
}

/** The box of the check over [a, b]: each generator's range of `gens` widened by 10 MW, each
load's forecast range widened by the spread, and 0 at buses 4, 7, and 9, in MW. */
export function boxOf(gens, a, b, level, spread) {
  const samples = [];
  for (let t = a; t <= b; t += 300) samples.push(loadsAt(t, level));
  samples.push(loadsAt(b, level));
  const lo = BUSES.map(() => 0);
  const hi = BUSES.map(() => 0);
  const set = (bus, l, h) => { lo[BUSES.indexOf(bus)] = l; hi[BUSES.indexOf(bus)] = h; };
  set(2, Math.min(...gens.birch) - BOX_MW, Math.max(...gens.birch) + BOX_MW);
  set(3, Math.min(...gens.cedar) - BOX_MW, Math.max(...gens.cedar) + BOX_MW);
  LOADS.forEach((s, i) => {
    const values = samples.map(x => x[i]);
    set(s.buses[0], -Math.max(...values) * (1 + spread), -Math.min(...values) * (1 - spread));
  });
  return { lo, hi };
}

/** The input words of the 9-bus check for the box `box` and the limits `limits` in kW. */
export function checkWords(box, limits) {
  const words = [1n];
  box.lo.forEach((l, k) => {
    words.push(BigInt.asUintN(64, BigInt(Math.floor(l * 1000))),
      BigInt.asUintN(64, BigInt(Math.ceil(box.hi[k] * 1000))));
  });
  return words.concat(limits.map(BigInt));
}

/** The worst flows in MW of each branch over `box` in the grid table's model. */
export function worstFlows(box) {
  return PTDF_PPM.map(row => {
    let lo = 0;
    let hi = 0;
    row.forEach((p, k) => {
      const a = (Number(p) * box.lo[k]) / 1e6;
      const b = (Number(p) * box.hi[k]) / 1e6;
      lo += Math.min(a, b);
      hi += Math.max(a, b);
    });
    return Math.max(-lo, hi);
  });
}

function sensorError(seed, stream, quantity, t) {
  return SENSOR_ERROR[quantity] * (0.7 * noise(seed, stream, 300, t) + 0.3 * noise(seed, stream + 1, 10, t));
}

const wrap = a => ((a % 360) + 360) % 360;

/** The true weather on line `line`: its station's, or the mean of its two stations'. */
function lineWeather(stationWeather, line, elevation) {
  const ws = line.stations.map(id => stationWeather[STATION_INDEX[id]]);
  const mean = q => ws.reduce((s, w) => s + w[q], 0) / ws.length;
  const from = ws.length === 1 ? ws[0].from : wrap(ws[0].from + turn(ws[0].from, ws[1].from) / 2);
  return { ambient: mean("ambient"), wind: mean("wind"), from, irradiance: mean("irradiance"),
    phi: attackAngle(from, line.azimuth), elevation };
}

export class Simulation {
  constructor(world) {
    this.world = world;
    this.ptdfCache = new Map([[null, PTDF]]);
    this.s = this.initial();
  }

  /** A copy of this run at its present time, with the world `world`. */
  fork(world) {
    const sim = Object.create(Simulation.prototype);
    sim.world = world;
    sim.ptdfCache = this.ptdfCache;
    sim.s = structuredClone(this.s);
    return sim;
  }

  plantPtdf(open) {
    if (!this.ptdfCache.has(open)) {
      const rows = ptdfWithout(open);
      const zero = BUSES.map(() => 0);
      const full = [];
      let i = 0;
      for (const b of BRANCHES) full.push(b.id === open ? zero : rows[i++]);
      this.ptdfCache.set(open, full);
    }
    return this.ptdfCache.get(open);
  }

  initial() {
    const s = {
      t: 0,
      done: null,
      next: 0,
      faults: { ...NO_FAULTS },
      op: { ...OPERATOR },
      out: { birch: OPERATOR.birch, cedar: OPERATOR.cedar },
      ramp: null,
      temps: LINES.map(() => 0),
      reading: LINES.map(() => 0),
      readings: STATIONS.map(() => ({ ambient: [], wind: [], from: [], irradiance: [] })),
      box: null,
      pending: null,
      shed: 0,
      shedRamp: null,
      nextShed: null,
      short: null,
      provisional: LINES.map(() => null),
      inForce: LINES.map(() => null),
      check: null,
      alarm: null,
      hot: LINES.map(() => null),
      records: LINES.map(() => []),
      log: [],
      history: {
        temp: LINES.map(() => new Float64Array(STEPS + 1).fill(NaN)),
        current: LINES.map(() => new Float64Array(STEPS + 1).fill(NaN)),
        reading: LINES.map(() => new Float64Array(STEPS + 1).fill(NaN)),
      },
      plant: null,
    };
    this.s = s;
    this.applyEvents();
    let plant = this.plant();
    s.temps = LINES.map((_, l) => steadyTemperature(plant.currents[l], plant.weather[l]));
    this.observe();
    this.provisionalRatings(0);
    this.dispatch("initial");
    plant = this.plant();
    s.temps = LINES.map((_, l) => steadyTemperature(plant.currents[l], plant.weather[l]));
    this.observe();
    return s;
  }

  log(entry) {
    if (this.world.log !== false) this.s.log.push({ t: this.s.t, ...entry });
  }

  /** Applies the events due: those before the present time, those at the present time that the
  processing of the present time follows, and, once that processing is done, those added after
  it, which carry `after`. */
  applyEvents() {
    const s = this.s;
    const events = this.world.events;
    const due = e => e.t < s.t || (e.t === s.t && (!e.after || s.done === s.t));
    while (s.next < events.length && due(events[s.next])) {
      const e = events[s.next++];
      if (e.type === "fault") {
        Object.assign(s.faults, e.set);
        this.log({ kind: "experiment", call: "experiment", inputs: e.text, result: e.result ?? "",
          theorem: "" });
      } else if (e.type === "operator") {
        this.operate(e);
      }
    }
  }

  /** The plant at the present time: outputs, loads, flows, currents, and each line's weather.  A
  short-term current in force replaces its line's current from the DC flow for every step of 10 s
  that ends by the duration's end; the DC model does not say how the operator routes it. */
  plant() {
    const s = this.s;
    const f = s.faults;
    const loads = loadsAt(s.t, this.level());
    const p = injections(s.out.birch, s.out.cedar, loads);
    const flow = flows(this.plantPtdf(f.open), p);
    const stationWeather = STATIONS.map(st =>
      trueWeather(this.world.knots, st.id, s.t, this.world.seed, this.world.exact));
    const vpf = LINES.map(line => VPF * (line.from === HOLLIS_BUS || line.to === HOLLIS_BUS ? f.sag : 1));
    const currents = LINES.map((_, l) => currentOf(flow[l], vpf[l]));
    const sh = s.short;
    if (sh && s.t >= sh.from && s.t + STEP <= sh.until) currents[sh.line] = sh.current;
    return {
      loads, p, flow, vpf, stationWeather, currents,
      alder: loads.reduce((a, b) => a + b, 0) - s.out.birch - s.out.cedar,
      weather: LINES.map(line => lineWeather(stationWeather, line, f.elevation ? 2000 : 0)),
    };
  }

  /** Takes the sensors' readings at the present time. */
  observe() {
    const s = this.s;
    const f = s.faults;
    const plant = this.plant();
    s.plant = plant;
    const seed = this.world.seed;
    const err = (stream, q) => (this.world.exact ? 0 : sensorError(seed, stream, q, s.t));
    STATIONS.forEach((st, i) => {
      const w = plant.stationWeather[i];
      const hollis = st.id === "hollis";
      const r = s.readings[i];
      const push = (q, v) => { r[q].push(v); if (r[q].length > READINGS) r[q].shift(); };
      push("ambient", w.ambient + err(100 + 10 * i, "ambient") + (hollis ? f.thermometer : 0));
      push("wind", Math.max(0, w.wind + err(102 + 10 * i, "wind") + (hollis ? f.anemometer : 0)));
      push("from", wrap(w.from + err(104 + 10 * i, "from") + (hollis ? f.direction : 0)));
      push("irradiance", Math.max(0, w.irradiance * (1 + err(106 + 10 * i, "irradiance"))));
    });
    s.reading = LINES.map((line, l) => s.temps[l] + err(200 + 2 * l, "conductor") +
      (f.monitorLine === line.id ? f.monitor : 0));
  }

  /** The forecast of station `i` over [a, b]: the scenario's ranges, shifted by the bias of a
  faulty sensor of the station, since the forecast service corrects the forecast with the
  station's data.  The fault "Hollis WX direction feed wrong" thus turns both the vane's readings
  and the forecast's directions. */
  forecast(i, a, b) {
    const f = this.s.faults;
    const knots = this.world.knots[STATIONS[i].id];
    const hollis = STATIONS[i].id === "hollis";
    const range = q => forecastRange(knots, q, a, b);
    const shift = (r, d) => [r[0] + d, r[1] + d];
    return {
      ambient: shift(range("ambient"), hollis ? f.thermometer : 0),
      wind: range("wind").map(v => Math.max(0, v + (hollis ? f.anemometer : 0))),
      from: shift(range("from"), hollis ? f.direction : 0),
      irradiance: range("irradiance"),
    };
  }

  /** Rates every line for the window starting at `w` with the present readings. */
  rateAll(w) {
    const spread = SPREAD[this.s.faults.spread];
    const station = STATIONS.map((_, i) =>
      stationBounds(this.s.readings[i], this.forecast(i, w, w + WINDOW), spread));
    return LINES.map((line, l) => {
      const bounds = worseBounds(line.stations.map(id => station[STATION_INDEX[id]]));
      const words = rateWords(w, this.s.reading[l], bounds, l);
      const r = this.world.calls.rate(words);
      const accepted = r.words[0] === 0n;
      return { t: this.s.t, window: w, words, result: r.words, source: r.source, bounds,
        rating: accepted ? Number(r.words[1]) : null, reading: this.s.reading[l] };
    });
  }

  logRatings(ratings, what) {
    const rejected = ratings.map((r, l) => (r.rating === null ? LINES[l].id : null)).filter(Boolean);
    let least = 0;
    ratings.forEach((r, l) => { if (r.rating !== null && (ratings[least].rating === null || r.rating < ratings[least].rating)) least = l; });
    const result = rejected.length
      ? `rejected for ${rejected.join(", ")}`
      : `accepted · least ${LINES[least].id}, ${fmt(ratings[least].rating)} A`;
    this.log({ kind: "rate", call: "rate ×6", source: ratings[0].source,
      inputs: `${what} for ${clock(ratings[0].window)}–${clock(ratings[0].window + WINDOW)}`,
      result, theorem: rejected.length ? "rate_sound, rateWith_iff" : "rate_sound", ratings });
  }

  provisionalRatings(w) {
    this.s.provisional = this.rateAll(w);
    this.logRatings(this.s.provisional, "Provisional ratings from the forecast");
  }

  /** The limits in kW of the check, each reduced by 68 kW, since `checkWscc_sound_dc` bounds every
  branch's flow in the DC model by its limit plus the margin: each line's rating converted by
  `limit_kw`, so that κ times the limit plus the margin is at most the rating, which is
  `network_wscc_safe`'s premise `hlim`, and 0 for a line without a rating or with a converted
  limit below 68 kW, which no theorem covers and on which the check reports any flow as an
  overload; and each transformer's rating times 0.95. */
  limits(ratings) {
    const reduce = kw => Math.max(kw - LIMIT_REDUCTION_KW, 0);
    return [...ratings.map(r => (r && r.rating !== null ? reduce(limitKw(r.rating, KV)) : 0)),
      ...BRANCHES.filter(b => b.mva).map(b => reduce(transformerKw(b.mva)))];
  }

  check(box, limits) {
    const words = checkWords(box, limits);
    const r = this.world.calls.checkWscc(words);
    return { words, result: r.words, source: r.source, box, limits };
  }

  /** The schedule of an economic dispatch candidate with Birch at `birch` for a total load
  `load`: Alder at its minimum and Cedar the rest within its limits, so that Alder, the slack,
  may fall outside its own. */
  static candidate(birch, load) {
    const cedar = Math.min(Math.max(load - GENERATORS.alder.min - birch, GENERATORS.cedar.min),
      GENERATORS.cedar.max);
    return { birch, cedar, alder: load - birch - cedar };
  }

  /** The economic schedules for a total load `load`, in economic order: Birch from its maximum
  downward in steps of 10 MW, Alder at its minimum, and Cedar the rest. */
  static candidates(load) {
    const out = [];
    for (let birch = GENERATORS.birch.max; birch >= GENERATORS.birch.min; birch -= 10) {
      const sched = Simulation.candidate(birch, load);
      if (sched.alder > GENERATORS.alder.max + 1e-9) break;
      if (sched.alder >= GENERATORS.alder.min - 1e-9) out.push(sched);
    }
    for (let alder = GENERATORS.alder.min + 10; alder <= GENERATORS.alder.max; alder += 10) {
      for (let birch = GENERATORS.birch.max; birch >= GENERATORS.birch.min; birch -= 10) {
        const cedar = load - alder - birch;
        if (cedar >= GENERATORS.cedar.min && cedar <= GENERATORS.cedar.max) out.push({ birch, cedar, alder });
      }
    }
    return out;
  }

  /** The load level in force: the operator's level less the curtailment, which rises linearly over
  60 s while it starts together with a ramp of the generators. */
  level() {
    const s = this.s;
    const r = s.shedRamp;
    const shed = r ? r.from + (r.to - r.from) * Math.min((s.t - r.t0) / RAMP, 1) : s.shed;
    return s.op.level * (1 - shed);
  }

  /** The limits against which the dispatcher plans a window from its provisional ratings: each
  line's limit less 2 %, rounded down, since the ratings in force at the window's start bound the
  weather by the readings of the last 10 minutes as well as by the forecast and can come out
  lower; the transformers' limits stay. */
  planned(limits) {
    return limits.map((x, i) => (i < LINES.length ? Math.floor(x * (1 - PLAN_MARGIN)) : x));
  }

  /** The box of the schedule `sched` over the loads of [a, b] at the load level `level`. */
  boxFor(sched, a, b, level = this.level()) {
    return boxOf({ birch: [sched.birch], cedar: [sched.cedar] }, a, b, level, this.s.op.spread);
  }

  /** Economic dispatch over the schedules of `candidates`, which hold Alder, the most expensive
  unit, at its minimum and then raise it in steps of 10 MW.  `initial`, at midnight, puts in
  force the first schedule whose box the check accepts.  `provisional`, five minutes before window
  W+1, prefers the first schedule whose box passes both under W's limits in force with W's loads
  and under W+1's provisional limits with W+1's loads, and ramps to it at once, between two boxes
  accepted under W's limits; otherwise it takes the first schedule that passes W+1's check and
  ramps at W+1's start.  When no schedule passes for W+1, it sheds every load in proportion, in
  steps of 1 % up to 15 %, and searches again at each step.  A schedule that passes both checks
  only with more curtailment than in force takes that curtailment at once, linearly over the 60 s
  of the generators' ramp, which is what `network_wscc_ramp_safe` covers, and W's check uses W's
  loads less it; otherwise the curtailment starts at W+1's start.  When a schedule passes with 1 %
  less curtailment than in force, the dispatcher restores that 1 % at W+1's start.  `immediate` ramps at once
  to the first schedule whose box for the rest of the window passes under the limits in force. */
  dispatch(kind) {
    const s = this.s;
    const t = s.t;
    const provisional = kind === "provisional";
    const w = provisional ? t + LEAD : Math.floor(t / WINDOW) * WINDOW;
    const end = w + WINDOW;
    const limits = kind === "immediate" ? this.limits(s.inForce) : this.planned(this.limits(s.provisional));
    const now = this.limits(s.inForce);
    const percent = Math.round(s.shed * 100);
    const sheds = provisional
      ? Array.from({ length: MAX_SHED - Math.max(percent - 1, 0) + 1 }, (_, i) => (Math.max(percent - 1, 0) + i) / 100)
      : [s.shed];
    let tried = 0;
    let last = null;
    let first = null;
    let both = null;
    let shed = s.shed;
    for (const x of sheds) {
      const level = s.op.level * (1 - x);
      const samples = [0, 300, 600, 900].map(d => loadsAt(w + d, level).reduce((a, b) => a + b, 0));
      for (const sched of Simulation.candidates(samples.reduce((a, b) => a + b, 0) / samples.length)) {
        tried++;
        const c = this.check(this.boxFor(sched, w, end, level), limits);
        if (!first) last = c;
        if (c.result[0] !== 0n) continue;
        first ??= { sched, c, shed: x };
        if (!provisional) break;
        const inW = this.check(this.boxFor(sched, w - WINDOW, w, s.op.level * (1 - Math.max(x, s.shed))), now);
        if (inW.result[0] === 0n) {
          both = { sched, c, inW, shed: x };
          break;
        }
      }
      if (both || (first && !provisional)) break;
    }
    shed = both ? both.shed : first ? first.shed : s.shed;
    const what = kind === "immediate" ? "Redispatch at once" : `Economic dispatch for ${clock(w)}–${clock(end)}`;
    if (!first) {
      if (last) this.logCheck(last, `${what}: the check rejected all ${tried} candidates${provisional ? `, with up to ${MAX_SHED} % of the load shed` : ""}, and the dispatch stays`);
      s.alarm = { t, text: `No secure dispatch for ${clock(w)}–${clock(end)}: the check rejected every candidate${provisional ? `, with up to ${MAX_SHED} % of the load shed` : ""}.` };
      return;
    }
    const sched = (both ?? first).sched;
    const label = `${what}, ${tried} candidate${tried > 1 ? "s" : ""}: Birch ${fmt(sched.birch)} MW, Cedar ${fmt(sched.cedar)} MW, Alder ${fmt(sched.alder)} MW, loads ± ${fmt(s.op.spread * 100)} %${shed > 0 ? `, ${fmt(shed * 100)} % shed` : ""}`;
    s.alarm = null;
    const early = Boolean(both) && shed > s.shed;
    if (provisional && Math.round(shed * 100) !== percent) {
      s.nextShed = early ? null : shed;
      this.log({ kind: "operator", call: "curtailment", inputs: `${shed > s.shed ? "Shed" : "Restore"} load: ${fmt(shed * 100)} % of every load shed from ${early ? `${clock(t, true)}, linearly over 60 s with the generators' ramp` : clock(w)}`,
        result: shed <= s.shed ? "a schedule passes with 1 % less curtailment"
          : both && first.shed < both.shed ? `a schedule passes both the check of ${clock(w - WINDOW)}–${clock(w)} and that of ${clock(w)}–${clock(end)} only with this curtailment`
          : `no schedule passes the check for ${clock(w)}–${clock(end)} with less curtailment`, theorem: "" });
    }
    if (kind === "initial") {
      this.logCheck(first.c, label);
      s.out = { birch: sched.birch, cedar: sched.cedar };
      s.box = first.c;
    } else if (kind === "immediate") {
      this.logCheck(first.c, label);
      this.startRamp(sched, first.c, s.box);
    } else if (both) {
      if (early) s.shedRamp = { from: s.shed, to: shed, t0: t };
      this.logCheck(both.c, label);
      this.logCheck(both.inW, `The same schedule with the loads and the limits in force of ${clock(w - WINDOW)}–${clock(w)}, which it passes as well, so it ramps now`);
      this.startRamp(sched, both.inW, s.box);
    } else {
      this.logCheck(first.c, `${label}; no candidate passes under the limits of ${clock(w - WINDOW)}–${clock(w)} as well, so it ramps at ${clock(w)}`);
      s.pending = { birch: sched.birch, cedar: sched.cedar };
    }
  }

  /** Starts a ramp of 60 s to `sched`, whose accepted check `to` becomes the box in force.  When
  `from`, the accepted check of the box that holds the present outputs, has the same limits, the
  ramp runs between two accepted boxes, which the theorem of Demos/LineRating/NetworkRamp.lean
  will cover; otherwise the box premise fails during the ramp. */
  startRamp(sched, to, from) {
    const s = this.s;
    const now = s.ramp ? s.ramp.to : s.out;
    if (Math.abs(now.birch - sched.birch) < 1e-9 && Math.abs(now.cedar - sched.cedar) < 1e-9) {
      s.pending = null;
      return;
    }
    const p = injections(s.out.birch, s.out.cedar, loadsAt(s.t, this.level()));
    const inside = p.every((x, k) => x >= to.box.lo[k] - 1e-6 && x <= to.box.hi[k] + 1e-6);
    const covered = !inside && from && from.limits.every((x, i) => x === to.limits[i]);
    s.ramp = { from: { ...s.out }, to: { birch: sched.birch, cedar: sched.cedar }, t0: s.t };
    const w = Math.floor(s.t / WINDOW) * WINDOW;
    for (const rs of s.records) {
      const rec = rs[rs.length - 1];
      if (rec && rec.window === w) rec.geom = Simulation.afterRamp(rec.geom, from, to, inside, covered, s.t);
    }
    s.box = to;
    s.pending = null;
    this.log({ kind: "operator", call: "dispatch", inputs: `Ramp to Birch ${fmt(sched.birch)} MW, Cedar ${fmt(sched.cedar)} MW over 60 s`,
      result: inside ? "the ramp stays inside the new accepted box" : covered ? "ramp between two accepted boxes"
        : "the ramp leaves every accepted box",
      theorem: inside ? "network_wscc_safe" : covered ? "network_wscc_ramp_safe"
        : "network_wscc_safe · premise failed during the ramp" });
  }

  /** A window's geometry after a ramp from the accepted check `from` to `to`: the box of the
  window's first accepted check, `b1`, and the box of one ramp from it, `b2`, under the same limits,
  which `network_wscc_ramp_safe` covers, or the time and cause of the change that no one
  application of the theorems covers.  `undefined` stands for a window whose monitor has not yet
  run, whose first box is then the box in force. */
  static afterRamp(g, from, to, inside, covered, t) {
    if (g === undefined) return covered ? { b1: from, b2: to, t } : undefined;
    if (g.none || g.broken) return g;
    const sameLimits = g.b1.limits.every((x, i) => x === to.limits[i]);
    if (!g.b2 && (covered || inside) && sameLimits && (inside || g.b1 === from)) return { ...g, b2: to, t };
    return { ...g, broken: { t, reason: covered || inside ? "a second ramp in the window"
      : "a ramp that leaves every accepted box" } };
  }

  logCheck(c, inputs) {
    const s = this.s;
    s.check = { t: s.t, ...c };
    const worst = worstFlows(c.box);
    const status = Number(c.result[0]);
    const use = i => (c.limits[i] > 0 ? worst[i] / c.limits[i] : worst[i] > 0 ? Infinity : 0);
    let result;
    if (status === 0) {
      let l = 0;
      worst.forEach((_, i) => { if (use(i) > use(l)) l = i; });
      result = `secure · worst case ${BRANCHES[l].id}, ${fmt(worst[l])} of ${fmt(c.limits[l] / 1000)} MW`;
    } else if (status === 5) {
      const l = Number(c.result[1]);
      result = `overload ${BRANCHES[l].id} · worst case ${fmt(worst[l])} of ${fmt(c.limits[l] / 1000)} MW`;
      if (c.limits[l] === 0) result += " · the line has no rating, so any flow on it is an overload, and no theorem covers it";
    } else {
      result = `status ${status}`;
    }
    this.log({ kind: "check", call: "check", source: c.source, inputs, result, status,
      theorem: c.source === "module" ? "checkWscc_sound_dc" : "none: reference model", words: c.words,
      resultWords: c.result, box: c.box, limits: c.limits });
  }

  operate(e) {
    const s = this.s;
    const wasManual = s.op.mode === "manual";
    Object.assign(s.op, e.set);
    if (s.op.mode === "manual") s.pending = null;
    this.log({ kind: "operator", call: "operator", inputs: e.text, result: "", theorem: "" });
    if (wasManual && s.op.mode === "economic") this.dispatch("immediate");
    if (e.short) this.applyShort(e.short.line, e.short.current);
    if (e.dispatch && s.op.mode === "manual") {
      const sched = { birch: s.op.birch, cedar: s.op.cedar };
      const w = Math.floor(s.t / WINDOW) * WINDOW;
      const c = this.check(this.boxFor(sched, w, w + WINDOW), this.limits(s.inForce));
      this.logCheck(c, `Manual dispatch, Birch ${fmt(sched.birch)} MW, Cedar ${fmt(sched.cedar)} MW, loads ± ${fmt(s.op.spread * 100)} %`);
      if (c.result[0] === 0n) {
        s.alarm = null;
        this.startRamp(sched, c, s.box);
      } else if (s.faults.pastCheck) {
        s.ramp = { from: { ...s.out }, to: sched, t0: s.t };
        this.log({ kind: "operator", call: "operator", inputs: "Dispatch past the check",
          result: "the rejected schedule takes effect", theorem: "" });
      }
    }
  }

  /** Calls `short` with the words of the rating in force on the line `id` and the current
  `current`, and puts an accepted current on the plant from the present time until the result's
  end, the snapshot time plus the duration, over which `short_sound` bounds the conductor. */
  applyShort(id, current) {
    const s = this.s;
    const l = LINES.findIndex(x => x.id === id);
    const r = s.inForce[l];
    if (!r || r.rating === null) {
      this.log({ kind: "short", call: "short", inputs: `${fmt(current)} A on ${id}`,
        result: "no rating in force, so no words to send", theorem: "" });
      return;
    }
    const words = [...r.words, BigInt(current)];
    const res = this.world.calls.short(words);
    const status = Number(res.words[0]);
    const until = Number(res.words[2]);
    this.log({ kind: "short", call: "short", source: res.source, words, resultWords: res.words,
      inputs: `${fmt(current)} A on ${id} with the words of the rating for ${clock(r.window)}–${clock(r.window + WINDOW)}`,
      result: status !== 0 ? RATE_STATUS[status] : until > s.t
        ? `accepted · ${fmt(Number(res.words[1]))} s, on the plant until ${clock(until, true)}`
        : `accepted · ${fmt(Number(res.words[1]))} s, which ended at ${clock(until, true)}`,
      theorem: status === 0 ? "short_sound" : "shortWith_iff" });
    if (status !== 0 || until <= s.t) return;
    s.short = { line: l, current, words, result: res.words, source: res.source, from: s.t, until,
      window: r.window };
    if (s.done === s.t && s.plant) {
      s.plant = { ...s.plant, currents: this.plant().currents };
      s.history.current[l][s.t / STEP] = s.plant.currents[l];
    }
    const rec = s.records[l].at(-1);
    if (rec && rec.window === r.window) {
      rec.short = { current, from: s.t, until, fail: rec.curMax > current ? { carries: s.t } : {} };
    }
  }

  /** The record of line `l` for the window starting at `w`. */
  newRecord(l, w, rating) {
    const limit = this.limits(this.s.inForce)[l];
    return { window: w, rating, limit, fail: {}, tStart: this.s.temps[l], ambMin: Infinity, ambMax: -Infinity,
      hlim: rating.rating !== null && KAPPA * (limit + WSCC_MARGIN_KW) <= rating.rating,
      windMin: Infinity, from: null, irrMax: -Infinity, coolMin: Infinity, curMax: 0, vpfMin: Infinity,
      boxOut: 0, opens: null };
  }

  windowStart() {
    const s = this.s;
    const w = s.t;
    s.inForce = this.rateAll(w);
    this.logRatings(s.inForce, "Ratings in force");
    s.inForce.forEach((r, l) => s.records[l].push(this.newRecord(l, w, r)));
    const limits = this.limits(s.inForce);
    const old = s.ramp ? s.ramp.to : s.out;
    const pending = s.pending;
    s.pending = null;
    const name = x => `Birch ${fmt(x.birch)} MW, Cedar ${fmt(x.cedar)} MW, loads ± ${fmt(s.op.spread * 100)} %`;
    const cOld = this.check(this.boxFor(old, w, w + WINDOW), limits);
    this.logCheck(cOld, `Schedule, ${name(old)}, with the ratings in force`);
    if (pending) {
      const cNew = this.check(this.boxFor(pending, w, w + WINDOW), limits);
      this.logCheck(cNew, `Redispatch chosen at ${clock(w - LEAD)}, ${name(pending)}, with the ratings in force`);
      if (cNew.result[0] === 0n) {
        s.alarm = null;
        this.startRamp(pending, cNew, cOld.result[0] === 0n ? cOld : null);
      } else if (cOld.result[0] === 0n) {
        s.box = cOld;
        s.alarm = null;
      } else {
        this.windowRejected();
      }
    } else if (cOld.result[0] === 0n) {
      s.box = cOld;
      s.alarm = null;
    } else {
      this.windowRejected();
    }
    s.records.forEach(rs => { rs[rs.length - 1].secure = s.box !== null; });
  }

  /** The check at the window's start rejected the box of the schedule in force: in economic mode
  the dispatcher redispatches at once, with the box premise failing during the ramp, and in
  manual mode the console raises the alarm. */
  windowRejected() {
    const s = this.s;
    s.box = null;
    if (s.op.mode === "economic") this.dispatch("immediate");
    if (s.box === null) s.alarm = { t: s.t, text: "The check rejects the schedule under the ratings in force." };
  }

  /** Updates the premise monitor with the plant's values at the present time. */
  monitor() {
    const s = this.s;
    const plant = s.plant;
    const fresh = {};
    const p = plant.p;
    const outsideOf = box => p.findIndex((x, k) => x < box.lo[k] - 1e-6 || x > box.hi[k] + 1e-6);
    LINES.forEach((line, l) => {
      const rec = s.records[l][s.records[l].length - 1];
      if (!rec || rec.rating.rating === null) return;
      const w = plant.weather[l];
      const ratio = coolingRatio(w, w.phi);
      rec.ambMin = Math.min(rec.ambMin, w.ambient);
      rec.ambMax = Math.max(rec.ambMax, w.ambient);
      rec.windMin = Math.min(rec.windMin, w.wind);
      rec.from = rec.from ? unionArc(rec.from, [w.from, w.from]) : arcOf([w.from]);
      rec.irrMax = Math.max(rec.irrMax, w.irradiance);
      rec.coolMin = Math.min(rec.coolMin, ratio);
      rec.curMax = Math.max(rec.curMax, plant.currents[l]);
      rec.vpfMin = Math.min(rec.vpfMin, plant.vpf[l]);
      if (rec.geom === undefined) rec.geom = s.box ? { b1: s.box } : { none: true };
      const g = rec.geom;
      let inBox;
      let reason;
      if (g.none) {
        inBox = false;
        reason = "no accepted check";
      } else if (g.broken) {
        inBox = false;
        reason = g.broken.reason;
      } else if (g.b2) {
        inBox = inRamp(g.b1.box, g.b2.box, p);
        reason = s.ramp ? "a ramp that leaves every accepted box" : "an injection outside the accepted box";
        if (inBox && outsideOf(g.b1.box) !== -1) rec.boxRamp ??= s.t;
      } else {
        inBox = outsideOf(g.b1.box) === -1;
        reason = s.ramp ? "a ramp that leaves every accepted box" : "an injection outside the accepted box";
      }
      if (!inBox) {
        rec.boxOut++;
        const box = g.b2 ?? g.b1;
        const k = box ? outsideOf(box.box) : -1;
        rec.boxLeft ??= k === -1 ? { t: s.t, bus: null, reason }
          : { t: s.t, bus: BUSES[k], value: p[k], lo: box.box.lo[k], hi: box.box.hi[k], reason };
      }
      if (s.faults.open) rec.opens = s.faults.open;
      const fails = failures(rec.rating.words, rec.rating.rating, {
        start: s.t === rec.window ? s.temps[l] : null, ambient: w.ambient, wind: w.wind,
        irradiance: w.irradiance, current: plant.currents[l], vpf: plant.vpf[l], cooling: ratio,
        direction: w.from, hlim: rec.hlim, inBox, open: s.faults.open });
      for (const [id, failed] of Object.entries(fails)) {
        if (!failed || rec.fail[id] !== undefined) continue;
        rec.fail[id] = s.t;
        (fresh[id] ??= []).push(l);
      }
      const sh = rec.short;
      if (sh && s.t < sh.until && plant.currents[l] > sh.current && sh.fail.carries === undefined) {
        sh.fail.carries = s.t;
        (fresh.shortCarries ??= []).push(l);
      }
    });
    for (const [id, lines] of Object.entries(fresh)) {
      const p = id === SHORT_CARRIES.id ? SHORT_CARRIES : PREMISES.find(x => x.id === id);
      this.log({ kind: "premise", call: "monitor", inputs: `${lines.map(l => LINES[l].id).join(", ")}: ${p.name}`,
        result: "premise failed", theorem: `${p.theorem} · premise failed`, lines, premise: id });
    }
  }

  /** The processing at the present time: the events due, the ramp, the sensors' readings, the
  rating calls, the dispatch, the premise monitor, and the history. */
  process() {
    const s = this.s;
    if (s.shedRamp && s.t >= s.shedRamp.t0 + RAMP) {
      s.shed = s.shedRamp.to;
      s.shedRamp = null;
    }
    if (s.t % WINDOW === 0 && s.nextShed !== null) {
      s.shed = s.nextShed;
      s.nextShed = null;
    }
    if (s.short && s.t + STEP > s.short.until) s.short = null;
    this.applyEvents();
    if (s.ramp) {
      const f = Math.min((s.t - s.ramp.t0) / RAMP, 1);
      s.out = { birch: s.ramp.from.birch + f * (s.ramp.to.birch - s.ramp.from.birch),
        cedar: s.ramp.from.cedar + f * (s.ramp.to.cedar - s.ramp.from.cedar) };
      if (f >= 1) {
        s.ramp = null;
      }
    }
    this.observe();
    if (s.t % WINDOW === WINDOW - LEAD && s.t + LEAD < DAY) {
      this.provisionalRatings(s.t + LEAD);
      if (s.op.mode === "economic") this.dispatch("provisional");
    }
    if (s.t % WINDOW === 0 && s.t < DAY) this.windowStart();
    this.monitor();
    const i = s.t / STEP;
    LINES.forEach((_, l) => {
      s.history.temp[l][i] = s.temps[l];
      s.history.current[l][i] = s.plant.currents[l];
      s.history.reading[l][i] = s.reading[l];
    });
    s.done = s.t;
    this.applyEvents();
  }

  /** Advances by one step of 10 s: the processing at the present time, if not yet done, and the
  conductors' temperatures over the step. */
  step() {
    const s = this.s;
    if (s.done !== s.t) this.process();
    const plant = s.plant;
    LINES.forEach((line, l) => {
      s.temps[l] = advance(s.temps[l], plant.currents[l], plant.weather[l], STEP);
      if (s.temps[l] > T_MAX && !s.hot[l]) {
        s.hot[l] = { t: s.t + STEP };
        const rec = s.records[l][s.records[l].length - 1];
        const failed = rec ? Object.keys(rec.fail) : [];
        const status = rec ? Number(rec.rating.result[0]) : 1;
        const t = s.t + STEP;
        const short = rec?.short && t >= rec.short.from && t <= rec.short.until ? shortFailures(rec, t) : null;
        this.log({ kind: "monitor", call: "monitor", line: l, t,
          inputs: `Conductor of ${line.id} in the simulated plant`,
          result: `${fmt(s.temps[l], 1)} °C, above T_max`,
          theorem: short ? (short.length ? `no theorem applies: ${short.join(", ")} of short_sound failed`
            : "inconsistency: no premise of short_sound failed")
            : status !== 0 ? `no theorem applies: no rating in force (${RATE_STATUS[status]})`
            : failed.length ? `no theorem applies: ${failed.join(", ")} failed`
            : "inconsistency: no premise failed" });
      } else if (s.temps[l] <= T_MAX && s.hot[l]) {
        s.hot[l] = null;
      }
    });
    s.t += STEP;
    if (s.t === DAY) {
      this.observe();
      const end = s.t / STEP;
      LINES.forEach((_, l) => {
        s.history.temp[l][end] = s.temps[l];
        s.history.current[l][end] = s.plant.currents[l];
        s.history.reading[l][end] = s.reading[l];
      });
      s.done = DAY;
    }
  }

  /** Advances to time `t`, a multiple of 10 s, at most the end of the day. */
  advanceTo(t) {
    const end = Math.min(t, DAY);
    while (this.s.t < end) this.step();
    if (this.s.done !== this.s.t) this.process();
    return this;
  }
}

/** The clock time of `t` s after midnight, as HH:MM or HH:MM:SS. */
export function clock(t, seconds = false) {
  const h = Math.floor(t / 3600);
  const m = Math.floor((t % 3600) / 60);
  const sec = Math.floor(t % 60);
  const two = n => String(n).padStart(2, "0");
  return seconds ? `${two(h)}:${two(m)}:${two(sec)}` : `${two(h)}:${two(m)}`;
}

