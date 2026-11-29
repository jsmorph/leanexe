// The line rating console's interface: the console view and the experiments view of
// Demos/LineRating/console.md.  The page loads the module from the query parameter `module`, or
// from build/verified/linerating.wasm at the repository's root, and runs the simulation of
// simulation.js with the module's calls.  The query parameter `t` sets the starting time, HH:MM,
// `view=experiments` opens the experiments view, and `map=oneline` the one-line diagram.

import { chart, esc, hourTicks, niceTicks } from "./chart.js";
import { compare, inputs } from "./fuzz.js";
import { Calls, ModuleHost } from "./host.js";
import { COLOURS, mapSvg, oneLineSvg } from "./map.js";
import { BRANCHES, BUSES, GENERATORS, GRID9, LINES } from "./network.js";
import { ASSESS_STATUS, attack, CHECK_STATUS, checkWith, GRID4, LINE, RATE_STATUS, rateWith, shortWith } from "./reference.js";
import { clock, DAY, KAPPA_VPF, NO_FAULTS, PREMISES, shortFailures, SHORT_CARRIES, Simulation, STATIC_RATING, STEP, WINDOW } from "./simulation.js";
import { SCENARIOS, STATIONS, stationKnots, valueAt } from "./weather.js";
import { celsius, MARGIN, SENSOR_ERROR } from "./words.js";

const $ = id => document.getElementById(id);
const params = new URLSearchParams(location.search);
const MODULE_URL = params.get("module") ?? "../../../build/verified/linerating.wasm";
const VIEW = params.get("view") === "experiments" ? "experiments" : "console";
const START = (m => (m ? Number(m[1]) * 3600 + Number(m[2]) * 60 : 16.5 * 3600))(/^(\d{1,2}):(\d{2})$/.exec(params.get("t") ?? "16:30"));
const n0 = x => Math.round(x).toLocaleString("en-US");
const n1 = x => x.toLocaleString("en-US", { minimumFractionDigits: 1, maximumFractionDigits: 1 });
const n2 = x => x.toLocaleString("en-US", { minimumFractionDigits: 2, maximumFractionDigits: 2 });
const deg = x => String(Math.round(((x % 360) + 360) % 360)).padStart(3, "0");

const app = {
  host: null, loadError: null, calls: null,
  scenario: 0, knots: null, seed: 738, events: [], cfEvents: [],
  sim: null, cf: null, forecast: null, forecastKey: "", version: 0,
  view: VIEW, selected: 4, station: 0,
  playing: false, speed: 60, last: 0, carry: 0, dirty: true,
  toggles: { wind: true, sensors: true, static: false }, oneLine: params.get("map") === "oneline",
  direct: { name: "rate", words: ["3", "0", "33315", "30815", "31315", "61", "1000", "0", "3600", "4"], outcome: null },
  fuzzSeed: 1, directLog: [],
};

function world(events, extra = {}) {
  return { knots: app.knots, seed: app.seed, calls: app.calls, events, exact: false, ...extra };
}

/** Recomputes the run and the run without faults from midnight to `t`. */
function rebuild(t) {
  app.sim = new Simulation(world(app.events)).advanceTo(t);
  app.cf = new Simulation(world(app.cfEvents, { log: false })).advanceTo(t);
  app.version++;
  app.dirty = true;
  $("short-result").textContent = "";
}

function advance(dt) {
  const t = Math.min(app.sim.s.t + dt, DAY);
  app.sim.advanceTo(t);
  app.cf.advanceTo(t);
  app.dirty = true;
}

function insertSorted(list, e) {
  let i = list.length;
  while (i > 0 && (list[i - 1].t > e.t || (list[i - 1].t === e.t && list[i - 1].after && !e.after))) i--;
  list.splice(i, 0, e);
}

/** Adds the fault or operator event `e` at the present time and applies it.  The processing of
the present time is done, so a replay applies the event after it. */
function addEvent(e) {
  e.t = app.sim.s.t;
  e.after = app.sim.s.done === e.t;
  insertSorted(app.events, e);
  if (e.type !== "fault") insertSorted(app.cfEvents, structuredClone(e));
  app.sim.applyEvents();
  app.cf.applyEvents();
  app.version++;
  app.dirty = true;
}

/** The forecast after the present: the run continued to midnight on the scenario's values with
exact sensors and no new events. */
function forecast() {
  const s = app.sim.s;
  const key = `${app.version}:${s.t - (s.t % WINDOW)}`;
  if (key === app.forecastKey) return app.forecast;
  if (app.playing && app.speed > 60) return app.forecast;
  const events = app.events.filter(e => e.t <= s.t);
  app.forecast = app.sim.fork(world(events, { exact: true, log: false })).advanceTo(DAY).s;
  app.forecastKey = key;
  return app.forecast;
}

// Header, provenance, and banners

function provenance() {
  const sources = app.calls.sources();
  let text;
  if (!app.host) {
    text = `The module did not load (${app.loadError}).  Every rating, limit, short-term duration, and network check on this page is a result of the page's JavaScript reference model of the programs.  The grid, weather and sensors are simulated in this page.`;
  } else if (sources.assess === "module") {
    text = "Ratings, limits, network checks and short-term durations are return values of the verified WebAssembly module, which decides each window with one call of assess.  The grid, weather and sensors are simulated in this page.";
  } else {
    text = "Short-term durations are return values of the verified WebAssembly module.  The module has no export assess, so each window's ratings, limits, and network check are results of this page's JavaScript reference model of assessWith, marked as such.  The grid, weather and sensors are simulated in this page.";
  }
  text += "  The dispatcher's 2 % planning margin runs in this page and can only reject candidates that assess accepted.";
  $("provenance").textContent = text;
  const info = app.host?.info;
  $("module-info").textContent = info ? `${info.name} · ${n0(info.size)} B · sha256 ${info.sha256.slice(0, 4)}…${info.sha256.slice(-4)}` : "";
  $("module-info").title = info ? `${info.url}\nSHA-256 ${info.sha256}` : "";
}

const PLAY = '<svg aria-hidden="true" width="16" height="16" viewBox="0 0 16 16" fill="currentColor"><path d="M5 3 L13 8 L5 13 Z"/></svg>';
const PAUSE = '<svg aria-hidden="true" width="16" height="16" viewBox="0 0 16 16" fill="currentColor"><rect x="4" y="3" width="3" height="10" rx="1"/><rect x="9" y="3" width="3" height="10" rx="1"/></svg>';

function activeFaults(f) {
  return Object.keys(NO_FAULTS).filter(k => k !== "monitorLine" && f[k] !== NO_FAULTS[k]);
}

function renderHeader() {
  const s = app.sim.s;
  $("play").innerHTML = app.playing ? PAUSE : PLAY;
  $("play").setAttribute("aria-label", app.playing ? "Pause simulation" : "Play simulation");
  $("clock").textContent = `Sat 18 Jul 2026 · ${clock(s.t, true)}`;
  const w = Math.min(s.t - (s.t % WINDOW), DAY - WINDOW);
  const next = w + WINDOW - s.t;
  $("window").textContent = `Rating window ${clock(w)}–${clock(w + WINDOW)} · next update in ${clock(next, true).slice(3)}`;
  const n = activeFaults(s.faults).length;
  $("fault-count").textContent = n ? `${n} fault${n > 1 ? "s" : ""}` : "";
  $("view").setAttribute("aria-pressed", String(app.view === "experiments"));
  const status = $("status");
  const c = s.check;
  const by = c?.source === "reference" ? " (reference model)" : "";
  if (s.alarm) {
    status.className = "chip alarm";
    status.textContent = `No secure dispatch${by}`;
  } else if (c && c.result[0] === 0n) {
    status.className = "chip secure";
    status.textContent = `Check: secure${by}`;
  } else if (c) {
    const code = Number(c.result[0]);
    const line = Number(c.result[1]);
    status.className = "chip alarm";
    status.textContent = `Check: ${code === 6 ? `${CHECK_STATUS[Number(c.result[26])]} ${BRANCHES[line].id}`
      : `${ASSESS_STATUS[code]}${[3, 4, 5].includes(code) ? ` ${LINES[line].id}` : ""}`}${by}`;
  }
  $("shed-chip").hidden = s.shed === 0 && !s.shedRamp;
  $("shed-chip").textContent = s.shedRamp ? `Curtailment rising to ${Math.round(s.shedRamp.to * 100)} %`
    : `Curtailment ${Math.round(s.shed * 100)} %`;
  const hot = LINES.filter((_, l) => s.temps[l] > 100);
  $("alarm-chip").hidden = hot.length === 0;
  $("alarm-chip").textContent = hot.map(l => l.id).join(", ") + " above T_max";
}

function renderBanner() {
  const s = app.sim.s;
  const hot = LINES.map((line, l) => ({ line, l })).filter(({ l }) => s.hot[l]);
  $("banner").hidden = hot.length === 0;
  if (hot.length) {
    const text = hot.map(({ line, l }) => {
      const rec = s.records[l].at(-1);
      const failed = rec && rec.rating.rating !== null ? PREMISES.filter(p => rec.fail[p.id] !== undefined) : [];
      const why = !rec || rec.rating.rating === null
        ? `No rating is in force for ${clock(rec?.window ?? 0)}–${clock((rec?.window ?? 0) + WINDOW)}: the assessment rated the line ${RATE_STATUS[Number(rec?.rating.result[0] ?? 1)]}, and no theorem applies.`
        : failed.length
          ? `The premises ${failed.map(p => `${p.name.toLowerCase()} (${sentTrue(p.id, rec)})`).join("; ")} failed, so ${[...new Set(failed.map(p => p.theorem))].join(" and ")} gives no bound for this window.`
          : "No premise failed, which the theorems exclude: the simulation is inconsistent.";
      return `<b>Line ${esc(line.id)} passed 100 °C at ${clock(s.hot[l].t, true)} and reads ${n1(s.temps[l])} °C.</b> ${esc(why)}`;
    }).join("<br>");
    $("banner").innerHTML = `<p>${text}</p><button id="banner-clear">Clear all faults</button>`;
    $("banner-clear").onclick = clearFaults;
  }
  const notice = $("notice");
  notice.hidden = !s.alarm;
  if (s.alarm) notice.textContent = `${s.alarm.text}  The dispatch stays as it was, and the assessment reports the schedule's worst case in the log.`;
}

// Map

function readingOf(i, q) {
  const r = app.sim.s.readings[i][q];
  return r[r.length - 1];
}

function renderMap() {
  const s = app.sim.s;
  const plant = app.sim.plant();
  const mw = x => n0(x);
  const lines = LINES.map((line, l) => ({
    current: plant.currents[l],
    rating: app.toggles.static ? STATIC_RATING : s.inForce[l]?.rating ?? null,
    temp: s.temps[l], hot: s.temps[l] > 100, open: s.faults.open === line.id,
  }));
  const loads = Object.fromEntries(["elm", "fairview", "hollis"].map((id, i) => [id, plant.loads[i]]));
  const mva = id => BRANCHES.find(b => b.name === id).mva;
  const transformers = { T1: `T1 ${mw(plant.alder)}/${mva("T1")} MVA`, T2: `T2 ${mw(s.out.birch)}/${mva("T2")} MVA`,
    T3: `T3 ${mw(s.out.cedar)}/${mva("T3")} MVA` };
  const sites = {
    alder: [["Alder GS", " · buses 1, 4 · slack"], `${mw(plant.alder)} MW · ${transformers.T1}`],
    birch: [["Birch GS", " · buses 2, 7"], `${mw(s.out.birch)} MW`, transformers.T2],
    cedar: [["Cedar GS", " · 3, 9"], `${mw(s.out.cedar)} MW`, transformers.T3],
    elm: [["Elm Grove", " · bus 5"], `load ${mw(loads.elm)} MW`],
    fairview: [["Fairview", " · bus 6"], `load ${mw(loads.fairview)} MW`],
    hollis: [["Hollis", " · bus 8"], `load ${mw(loads.hollis)} MW`],
  };
  const stations = STATIONS.map((_, i) => ({ ambient: readingOf(i, "ambient"), wind: readingOf(i, "wind"),
    from: readingOf(i, "from") }));
  const description = "Map of the WSCC 9-bus network. " + LINES.map((line, l) =>
    `Line ${line.id}: ${n0(lines[l].current)} A of ${lines[l].rating ? `${n0(lines[l].rating)} A` : "no rating"}${lines[l].hot ? ", above T_max" : ""}.`).join(" ");
  const model = { lines, selected: app.selected, sites, stations, transformers, description, ...app.toggles };
  $("map").innerHTML = app.oneLine ? oneLineSvg(model) : mapSvg(model);
  $("view-map").setAttribute("aria-pressed", String(!app.oneLine));
  $("view-oneline").setAttribute("aria-pressed", String(app.oneLine));
  $("t-wind").disabled = app.oneLine;
}

// Selected line

const lengthKm = line => line.path.reduce((s, p, i) => (i ? s + Math.hypot(p[0] - line.path[i - 1][0], p[1] - line.path[i - 1][1]) : 0), 0) / 4;

function explain(l) {
  const recs = app.sim.s.records[l];
  const cur = recs.at(-1);
  const prev = recs.at(-2);
  if (!cur) return "";
  const span = `${clock(cur.window)}–${clock(cur.window + WINDOW)}`;
  if (cur.rating.rating === null) {
    return `The assessment rated the line's input for ${span} with the status ${RATE_STATUS[Number(cur.rating.result[0])]}.  No rating is in force, the line's limit is 0 kW, and the assessment rejects the window.`;
  }
  const w = cur.rating.words;
  const now = `ambient at most ${n2(celsius(w[4]))} °C, wind at least ${n2(Number(w[5]) / 100)} m/s, and irradiance at most ${n0(Number(w[6]))} W/m²`;
  if (!prev || prev.rating.rating === null) return `The rating for ${span} is ${n0(cur.rating.rating)} A, from ${now}.`;
  const p = prev.rating.words;
  const d = cur.rating.rating - prev.rating.rating;
  const verb = d > 0 ? `rose from ${n0(prev.rating.rating)} A to` : d < 0 ? `fell from ${n0(prev.rating.rating)} A to` : "stayed at";
  return `At ${clock(cur.window)} the rating ${verb} ${n0(cur.rating.rating)} A.  The window's bounds are ${now}, against ${n2(celsius(p[4]))} °C, ${n2(Number(p[5]) / 100)} m/s, and ${n0(Number(p[6]))} W/m² for the window before.  ${directionText(cur.rating, LINES[l])}`;
}

/** What the direction words of the rating `r` of line `line` credit. */
function directionText(r, line) {
  const w = r.words;
  const phi = Number(attack(LINE, w)) / 10;
  return `The direction interval ${deg(Number(w[7]) / 10)}–${deg((Number(w[7]) + Number(w[8])) / 10)}° has a least attack angle of ${phi.toFixed(1)}° to the axis of ${line.id}, ${deg(line.azimuth)}°.`;
}

const perMinute = (arr, from, to) => {
  const out = [];
  for (let i = Math.floor(from / STEP); i <= Math.floor(to / STEP); i += 6) if (Number.isFinite(arr[i])) out.push([i * STEP, arr[i]]);
  return out;
};

function ratingSteps(records, from, to) {
  const pts = records.filter(r => r.window >= from && r.window < to).map(r => [r.window, r.rating.rating ?? 0]);
  if (pts.length) pts.push([Math.min(pts.at(-1)[0] + WINDOW, to), pts.at(-1)[1]]);
  return pts;
}

function renderLine() {
  const s = app.sim.s;
  const l = app.selected;
  const line = LINES[l];
  const plant = app.sim.plant();
  const r = s.inForce[l];
  const current = plant.currents[l];
  const share = r?.rating ? current / r.rating : Infinity;
  const fc = forecast();
  const now = s.t;
  const ratings = ratingSteps(s.records[l], 0, now);
  const ratingsAhead = fc ? ratingSteps(fc.records[l], now - (now % WINDOW) + WINDOW, DAY) : [];
  const currents = perMinute(s.history.current[l], 0, now);
  const currentsAhead = fc ? perMinute(fc.history.current[l], now, DAY) : [];
  const values = [STATIC_RATING, ...ratings.map(p => p[1]), ...ratingsAhead.map(p => p[1]),
    ...currents.map(p => p[1]), ...currentsAhead.map(p => p[1])].filter(v => v > 0);
  const lo = Math.max(0, Math.floor(Math.min(...values) / 100) * 100 - 100);
  const hi = Math.ceil(Math.max(...values) / 100) * 100 + 100;
  const ratingChart = chart({ x0: 0, x1: DAY, y0: lo, y1: hi, yTicks: niceTicks(lo, hi), xTicks: hourTicks(0, DAY, 6),
    xLabel: t => String(t / 3600).padStart(2, "0"),
    label: `Dynamic rating, static rating, and current of line ${line.id} from midnight; the rating in force is ${r?.rating ? `${r.rating} A` : "none"} and the current ${Math.round(current)} A.`,
    hlines: [{ at: STATIC_RATING, color: "#8792a2", dash: "5 4" }],
    series: [{ points: ratings, color: "#1f4f99", step: true },
      { points: ratingsAhead, color: "#1f4f99", width: 1.5, dash: "3 3", step: true, opacity: 0.7 },
      { points: currents, color: COLOURS.high },
      { points: currentsAhead, color: COLOURS.high, width: 1.5, dash: "3 3", opacity: 0.7 }],
    vlines: [{ at: now }] });
  const temps = perMinute(s.history.temp[l], 0, now);
  const reading = perMinute(s.history.reading[l], 0, now);
  const tempsAhead = fc ? perMinute(fc.history.temp[l], now, DAY) : [];
  const tv = [...temps, ...tempsAhead].map(p => p[1]);
  const tlo = Math.floor((Math.min(...tv) - 5) / 10) * 10;
  const thi = Math.max(110, Math.ceil((Math.max(...tv) + 5) / 10) * 10);
  const tempChart = chart({ x0: 0, x1: DAY, y0: tlo, y1: thi, height: 140, yTicks: niceTicks(tlo, thi), xTicks: hourTicks(0, DAY, 6),
    xLabel: t => String(t / 3600).padStart(2, "0"),
    label: `Simulated conductor temperature of line ${line.id} from midnight, ${n1(s.temps[l])} °C now, against the 100 °C limit.`,
    bands: [{ lower: reading.map(([t, v]) => [t, v - SENSOR_ERROR.conductor]), upper: reading.map(([t, v]) => [t, v + SENSOR_ERROR.conductor]), color: "#dbe4f0" }],
    hlines: [{ at: 100, color: COLOURS.over }],
    series: [{ points: temps, color: "#17202b" }, { points: tempsAhead, color: "#17202b", width: 1.5, dash: "3 3", opacity: 0.6 }],
    vlines: [{ at: now }] });
  const tile = (k, v, sub, cls = "") => `<div class="tile ${cls}"><span class="k">${k}</span><span class="v">${v}</span><span class="s">${sub}</span></div>`;
  const source = r ? (r.source === "module" ? "" : " · reference model") : "";
  $("line-panel").innerHTML = `
    <div class="panel-head">
      <h2 style="font-size: 16px">Line ${esc(line.id)} ${esc(line.name)}</h2>
      <span class="small muted">Drake 795 kcmil 26/7 ACSR · ${n0(lengthKm(line))} km · critical span at the line monitor · axis ${deg(line.azimuth)}°</span>
      <label class="end small"><span class="sr">Selected line</span><select id="line-select">${LINES.map((x, i) => `<option value="${i}"${i === l ? " selected" : ""}>${x.id} ${esc(x.name)}</option>`).join("")}</select></label>
    </div>
    <div class="tiles">
      ${tile("Dynamic rating", r?.rating ? `${n0(r.rating)} A` : "none", r?.rating ? `until ${clock(Number(r.result[2]))}${source}` : `rate: ${RATE_STATUS[Number(r?.result[0] ?? 1)]}`)}
      ${tile("Seasonal static", "1,025 A", "40 °C · 0.61 m/s, perpendicular")}
      ${tile("Current", `${n0(current)} A`, s.short?.line === l ? `short-term until ${clock(s.short.until, true)}` : Number.isFinite(share) ? `${Math.round(100 * share)} % of rating` : "no rating", share > 0.95 ? "over" : share >= 0.8 ? "warn" : "")}
      ${tile("Conductor", `${n1(s.temps[l])} °C`, "limit 100 °C", s.temps[l] > 100 ? "over" : "")}
    </div>
    <div class="note">${esc(explain(l))}</div>
    <figure><figcaption>Rating and current, today <span>· the module's result per 15-minute window${fc ? `, forecast after ${clock(now)}` : ""}</span></figcaption>${ratingChart}
      <div class="legend"><span><i class="key" style="border-color: #1f4f99"></i>dynamic rating</span><span><i class="key" style="border-color: #8792a2; border-top-style: dashed"></i>seasonal static</span><span><i class="key" style="border-color: ${COLOURS.high}"></i>line current</span><span>dashed: forecast</span></div></figure>
    <figure><figcaption>Conductor temperature <span>· simulated, with the line monitor's band of ± ${SENSOR_ERROR.conductor} °C</span></figcaption>${tempChart}</figure>`;
  $("line-select").onchange = e => { app.selected = Number(e.target.value); app.dirty = true; $("short-result").textContent = ""; };
}

// Premises sent

function sourceText(l) {
  const ids = LINES[l].stations.map(id => STATIONS.find(s => s.id === id).name);
  return ids.join(" and ");
}

function renderPremises() {
  const s = app.sim.s;
  const l = app.selected;
  const line = LINES[l];
  const r = s.inForce[l];
  $("premises-title").textContent = r ? `Premises sent for ${line.id}, ${clock(r.window)}–${clock(r.window + WINDOW)}` : `Premises sent for ${line.id}`;
  if (!r) { $("premises").innerHTML = ""; return; }
  const w = r.words;
  const from = Number(w[7]) / 10;
  const rows = [
    [`Conductor at ${clock(r.window)}`, `≤ ${n2(celsius(w[2]))} °C`, `line monitor of ${line.id}, reading ${n1(r.reading)} °C + ${MARGIN.conductor}`],
    ["Ambient", `${n2(celsius(w[3]))}–${n2(celsius(w[4]))} °C`, `${sourceText(l)}, readings and forecast ± ${MARGIN.ambient} and the spread`],
    ["Wind speed", `≥ ${n2(Number(w[5]) / 100)} m/s`, `10-minute minimum and forecast − ${MARGIN.wind} and the spread`],
    ["Wind direction", `${deg(from)}–${deg(from + Number(w[8]) / 10)}°`, `vane and forecast ± ${MARGIN.from}° and the spread · least attack angle ${(Number(attack(LINE, w)) / 10).toFixed(1)}° to the line's axis, ${deg(line.azimuth)}°`],
    ["Irradiance", `≤ ${n0(Number(w[6]))} W/m²`, `pyranometer and forecast + ${MARGIN.irradiance * 100} % and the spread`],
  ];
  const status = Number(r.result[0]);
  const result = status === 0 ? `assess → ${line.id} accepted · ${n0(r.rating)} A · until ${clock(Number(r.result[2]), true)} · limit ${n0(r.limit)} kW` : `assess → ${line.id} ${RATE_STATUS[status]}`;
  $("premises").innerHTML = `
    <table><tbody>${rows.map(([a, b, c]) => `<tr><td>${a}</td><td class="mono">${b}</td><td class="muted">${c}</td></tr>`).join("")}</tbody></table>
    <div class="panel-head small" style="margin-top: 8px">
      <span class="result">${esc(result)}</span>
      <span class="muted">assess_lines, ${status === 0 ? "rate_sound" : "rateWith_iff"} · ${r.source === "module" ? "module" : "reference model"}</span>
    </div>
    <details class="words"><summary>Input and output words</summary><pre>assess, words ${1 + 10 * l} to ${10 + 10 * l}: [${w.join(", ")}]
→ words ${2 + 4 * l} to ${5 + 4 * l}: [${[...r.result, BigInt(r.limit)].join(", ")}]</pre></details>`;
}

function evaluateShort() {
  const s = app.sim.s;
  const r = s.inForce[app.selected];
  const text = $("short-current").value.replace(/[,\s]/g, "").replace(/A$/i, "");
  if (!r || !/^\d+$/.test(text)) {
    $("short-result").textContent = "Enter a current in whole amperes.";
    return;
  }
  const words = [...r.words, BigInt(text)];
  const out = app.calls.short(words);
  const status = Number(out.words[0]);
  const by = out.source === "module" ? "" : " · reference model";
  const until = Number(out.words[2]);
  const apply = status === 0 && until > s.t
    ? `<br><button id="apply-short">Apply ${n0(Number(text))} A to ${LINES[app.selected].id} until ${clock(until, true)}</button>`
    : status === 0 ? `<br><span class="muted">The duration counts from the snapshot at ${clock(r.window)} and ended at ${clock(until, true)}.</span>` : "";
  $("short-result").innerHTML = status === 0
    ? `<b class="mono">${n0(Number(out.words[1]))} s</b> from ${n2(Math.max(celsius(r.words[2]), celsius(r.words[4])))} °C at ${clock(r.window)} with no cooling credit, until ${clock(until, true)}<br><span class="muted">short → accepted · short_sound${by}</span>${apply}`
    : `<b class="mono">${RATE_STATUS[status]}</b><br><span class="muted">short → rejected · shortWith_iff${by}</span>`;
  const button = $("apply-short");
  if (button) {
    const line = LINES[app.selected].id;
    const current = Number(text);
    button.onclick = () => {
      addEvent({ type: "operator", short: { line, current }, text: `Short-term current ${n0(current)} A on ${line}` });
      $("short-result").textContent = "";
    };
  }
}

// Weather

const RANGES = { ambient: [-10, 50], wind: [0, 8], from: [0, 360], irradiance: [0, 1100] };
const ROWS = [["ambient", "Ambient °C"], ["wind", "Wind speed m/s"], ["from", "Wind from °"], ["irradiance", "Irradiance W/m²"]];

function curveSvg(q) {
  const knots = app.knots[STATIONS[app.station].id];
  const [lo, hi] = RANGES[q];
  const X = t => (t / DAY) * 480;
  const Y = v => 38 - ((v - lo) / (hi - lo)) * 36;
  const pts = [];
  for (let t = 0; t <= DAY; t += 600) pts.push(`${X(t).toFixed(1)},${Y(valueAt(knots, q, t)).toFixed(1)}`);
  const parts = [];
  if (q === "from") {
    const a = LINES[app.selected].azimuth;
    for (const c of [a, a + 180]) {
      const c0 = ((c % 360) + 360) % 360;
      parts.push(`<rect x="0" y="${Y(Math.min(c0 + 15, 360)).toFixed(1)}" width="480" height="${(Y(Math.max(c0 - 15, 0)) - Y(Math.min(c0 + 15, 360))).toFixed(1)}" fill="#f2dcc0"/>`);
    }
  }
  parts.push(`<polyline points="${pts.join(" ")}" fill="none" stroke="#17202b" stroke-width="1.5"/>`);
  parts.push(`<path d="M ${X(app.sim.s.t).toFixed(1)} 0 L ${X(app.sim.s.t).toFixed(1)} 40" stroke="#17202b"/>`);
  knots.forEach((k, i) => parts.push(`<circle class="handle" cx="${X(k.t).toFixed(1)}" cy="${Y(k[q]).toFixed(1)}" r="3.5" data-q="${q}" data-i="${i}"><title>${clock(k.t)}: ${q === "from" ? deg(k[q]) : n1(k[q])}</title></circle>`));
  return `<svg class="curve" data-q="${q}" viewBox="0 0 480 40" preserveAspectRatio="none" role="img" aria-label="Hourly ${q} at ${esc(STATIONS[app.station].name)}, with drag handles">${parts.join("")}</svg>`;
}

function renderWeather() {
  const i = app.station;
  const st = STATIONS[i];
  $("stations").innerHTML = STATIONS.map((x, j) => `<button data-station="${j}" aria-pressed="${j === i}">${esc(x.name)}</button>`).join("");
  const value = {
    ambient: `${n1(readingOf(i, "ambient"))} °C <span class="muted">± ${SENSOR_ERROR.ambient}</span>`,
    wind: `${n1(readingOf(i, "wind"))} m/s <span class="muted">± ${SENSOR_ERROR.wind}</span>`,
    from: `${deg(readingOf(i, "from"))}° <span class="muted">± ${SENSOR_ERROR.from}°</span>`,
    irradiance: `${n0(readingOf(i, "irradiance"))} W/m² <span class="muted">± ${SENSOR_ERROR.irradiance * 100} %</span>`,
  };
  $("weather").innerHTML = ROWS.map(([q, name]) => `<div class="muted">${name}</div>${curveSvg(q)}<div class="mono">${value[q]}</div>`).join("");
  $("weather-note").textContent = `Drag a handle to change an hourly value of ${st.name}; the page then recomputes the day from midnight.  The right column shows the station's latest reading and the bound of its sensor's error.  The shaded band on the direction row marks wind within 15° of the axis of line ${LINES[app.selected].id}, which cools the line least.`;
}

function dragWeather(e) {
  const h = e.target.closest(".handle");
  if (!h) return;
  e.preventDefault();
  const q = h.dataset.q;
  const box = h.ownerSVGElement.getBoundingClientRect();
  const knot = app.knots[STATIONS[app.station].id][Number(h.dataset.i)];
  const [lo, hi] = RANGES[q];
  app.playing = false;
  const move = ev => {
    const y = ((ev.clientY - box.top) / box.height) * 40;
    const v = Math.min(Math.max(lo + ((38 - y) / 36) * (hi - lo), lo), hi);
    knot[q] = q === "ambient" || q === "wind" ? Math.round(v * 10) / 10 : Math.round(v);
    document.querySelector(`svg.curve[data-q="${q}"]`).outerHTML = curveSvg(q);
  };
  const up = () => {
    window.removeEventListener("pointermove", move);
    window.removeEventListener("pointerup", up);
    rebuild(app.sim.s.t);
  };
  window.addEventListener("pointermove", move);
  window.addEventListener("pointerup", up);
}

// Operator

function renderOperator() {
  const s = app.sim.s;
  const manual = s.op.mode === "manual";
  $("mode-economic").setAttribute("aria-pressed", String(!manual));
  $("mode-manual").setAttribute("aria-pressed", String(manual));
  for (const id of ["birch", "cedar"]) {
    const input = $(id);
    input.disabled = !manual;
    if (document.activeElement !== input) input.value = manual ? s.op[id] : Math.round(s.out[id]);
    $(`${id}-v`).textContent = `${n0(s.out[id])} MW`;
  }
  const alder = app.sim.plant().alder;
  $("alder-bar").style.width = `${Math.min(Math.max(alder / GENERATORS.alder.max, 0), 1) * 100}%`;
  $("alder-v").textContent = `${n0(alder)} MW`;
  if (document.activeElement !== $("level")) $("level").value = Math.round(s.op.level * 100);
  $("level-v").textContent = `${Math.round(s.op.level * 100)} %`;
  $("spread").value = String(s.op.spread);
  $("shed-n").textContent = `${Math.round(s.shed * 100)} %`;
  $("shed-v").textContent = s.shedRamp
    ? `rising linearly to ${Math.round(s.shedRamp.to * 100)} % by ${clock(s.shedRamp.t0 + 60, true)}, with the generators' ramp`
    : s.nextShed !== null
    ? `${Math.round(s.nextShed * 100)} % of every load from ${clock(s.t - (s.t % WINDOW) + WINDOW)}`
    : s.shed > 0 ? "of every load, shed by the dispatcher" : "none";
  $("operator-note").textContent = manual
    ? "Manual mode: moving a slider proposes the schedule, which the check of the box around it must accept before it takes effect, unless the fault Dispatch past the check is on."
    : "Economic dispatch tries Birch, the cheapest unit, from 450 MW downward in steps of 10 MW, holds Alder at 200 MW, gives Cedar the rest, and takes the first schedule whose box the assessment accepts with every line's worst case at most 98 % of its limit, the planning margin; when none passes, it raises Alder in steps of 10 MW to 250 MW, and then sheds every load in proportion in steps of 1 % up to 15 % from the next window's start, restoring 1 % a window when a schedule passes with less.  When the next window's schedule passes both windows' assessments only with more curtailment, the simulation sheds that load at once, linearly over the 60 s of the generators' ramp and together with the generators, since assess_ramp_safe covers a ramp in which loads and generators move together; a step in the loads during a ramp would leave it.";
  $("operator-note").textContent += "  The module's assess converts each line's rating of r A to a limit of ⌊215,718,267 r / 10⁶⌋ kW less 68 kW and takes the transformers' limits from its rule, so that assess_safe needs no premise on the limits.";
}

// Faults

const FAULT_ROWS = [
  { key: "direction", name: "Hollis WX direction feed wrong", unit: "°", step: 5, premise: "wind direction in the sent interval", theorem: "rate_sound" },
  { key: "anemometer", name: "Hollis WX anemometer bias", unit: "m/s", step: 0.1, premise: "wind speed at least the sent bound", theorem: "rate_sound" },
  { key: "thermometer", name: "Hollis WX thermometer bias", unit: "°C", step: 0.5, premise: "ambient in the sent interval", theorem: "rate_sound" },
  { key: "monitor", name: "Line monitor bias", unit: "°C", step: 1, premise: "conductor at most the sent bound", theorem: "rate_sound" },
  { key: "spread", name: "Forecast spread", options: [["normal", "normal"], ["none", "none"]], premise: "weather in the interval all window", theorem: "rate_sound" },
  { key: "pastCheck", name: "Dispatch past the check", bool: true, premise: "current at most the rating", theorem: "rate_sound" },
  { key: "sag", name: "Voltage sag at Hollis", unit: "pu", step: 0.01, premise: "current at most κ times the flow", theorem: "assess_safe" },
  { key: "elevation", name: "Lines at 2,000 m elevation", bool: true, premise: "cooling at least the table", theorem: "rate_sound" },
  { key: "open", name: "Open a line", options: [["", "none"], ...LINES.map(l => [l.id, l.id])], premise: "flows follow the DC model of the reactances", theorem: "assess_safe" },
];

function buildFaults() {
  $("faults").innerHTML = `<thead><tr><th>Fault</th><th>Setting</th><th>Premise it breaks</th></tr></thead><tbody>${FAULT_ROWS.map(f => {
    let input;
    if (f.bool) input = `<label class="check"><input type="checkbox" data-fault="${f.key}"><span>off</span></label>`;
    else if (f.options) input = `<select data-fault="${f.key}" aria-label="${esc(f.name)}">${f.options.map(([v, t]) => `<option value="${v}">${t}</option>`).join("")}</select>`;
    else input = `<input type="number" step="${f.step}" data-fault="${f.key}" aria-label="${esc(f.name)}, ${f.unit}"> <span class="small muted">${f.unit}</span>`;
    return `<tr data-row="${f.key}"><td id="fault-name-${f.key}">${esc(f.name)}</td><td>${input}</td><td>${esc(f.premise)}<div class="lean">${f.theorem}</div></td></tr>`;
  }).join("")}</tbody>`;
  $("faults").addEventListener("change", e => {
    const key = e.target.dataset.fault;
    if (!key) return;
    const f = FAULT_ROWS.find(x => x.key === key);
    let value = f.bool ? e.target.checked : f.options ? e.target.value : Number(e.target.value);
    if (key === "open" && value === "") value = null;
    if (!f.bool && !f.options && !Number.isFinite(value)) return;
    const set = { [key]: value };
    let text = `Fault: ${f.name} ${f.bool ? (value ? "on" : "off") : value ?? "none"}${f.unit ? ` ${f.unit}` : ""}`;
    if (key === "monitor") {
      set.monitorLine = LINES[app.selected].id;
      text = `Fault: line monitor bias ${value} °C on ${LINES[app.selected].id}`;
    }
    addEvent({ type: "fault", set, text });
  });
}

function renderFaults() {
  const f = app.sim.s.faults;
  for (const row of FAULT_ROWS) {
    const input = document.querySelector(`[data-fault="${row.key}"]`);
    const v = f[row.key];
    if (document.activeElement !== input) {
      if (row.bool) { input.checked = v; input.nextElementSibling.textContent = v ? "on" : "off"; }
      else if (row.options) input.value = v ?? "";
      else input.value = row.key === "sag" ? v.toFixed(2) : v;
    }
    document.querySelector(`[data-row="${row.key}"]`).classList.toggle("active", v !== NO_FAULTS[row.key]);
  }
  $("fault-name-monitor").textContent = `Line monitor bias, ${f.monitorLine ?? LINES[app.selected].id}`;
}

function clearFaults() {
  addEvent({ type: "fault", set: { ...NO_FAULTS }, text: "Clear all faults" });
}

// Premise monitor

function fmtSent(id, w) {
  switch (id) {
    case "start": return `≤ ${n1(celsius(w[2]))} °C`;
    case "ambient": return `${n1(celsius(w[3]))}–${n1(celsius(w[4]))} °C`;
    case "wind": return `≥ ${n2(Number(w[5]) / 100)} m/s`;
    case "irradiance": return `≤ ${n0(Number(w[6]))} W/m²`;
    case "direction": return Number(w[8]) >= 3600 ? "full circle" : `${deg(Number(w[7]) / 10)}–${deg((Number(w[7]) + Number(w[8])) / 10)}°`;
    default: return "";
  }
}

const BUS_NAMES = { 2: "Birch", 3: "Cedar", 5: "Elm Grove load", 6: "Fairview load", 8: "Hollis load" };

/** The first injection that left the window's box, or the absence of an accepted check. */
function boxText(left) {
  if (!left) return "inside";
  if (left.bus === null) return `no accepted check at ${clock(left.t, true)}`;
  const [a, b] = [Math.abs(left.lo), Math.abs(left.hi)].sort((x, y) => x - y);
  const during = left.reason === "a ramp that leaves every accepted box" ? ", during a ramp that leaves every accepted box" : "";
  return `${BUS_NAMES[left.bus] ?? `bus ${left.bus}`} ${n1(Math.abs(left.value))} MW outside ${n1(a)}–${n1(b)} at ${clock(left.t, true)}${during}`;
}

function sentTrue(id, rec) {
  const w = rec.rating.words;
  const truth = {
    start: `${n1(rec.tStart)} °C`, ambient: `${n1(rec.ambMin)}–${n1(rec.ambMax)} °C`, wind: `≥ ${n2(rec.windMin)} m/s`,
    irradiance: `≤ ${n0(rec.irrMax)} W/m²`, cooling: `${n2(rec.coolMin)} × the table`, carries: `≤ ${n0(rec.curMax)} A`,
    kappa: `${n2(rec.vpfMin)}`,
    box: !rec.boxLeft && rec.boxRamp !== undefined ? `ramp between two accepted boxes from ${clock(rec.boxRamp, true)}` : boxText(rec.boxLeft), ptdf: rec.opens ? `${rec.opens} open` : "intact",
    direction: rec.from ? `${deg(rec.from[0])}–${deg(rec.from[1])}°` : "",
  }[id];
  const sent = { cooling: "≥ 1 × the table", carries: `≤ ${n0(rec.rating.rating)} A`, kappa: `≥ ${KAPPA_VPF.toFixed(4)}`,
    box: "the window's box", ptdf: "intact" }[id] ?? fmtSent(id, w);
  return `sent ${sent}, true ${truth}`;
}

function renderMonitor() {
  const s = app.sim.s;
  const l = app.selected;
  const line = LINES[l];
  const rec = s.records[l].at(-1);
  $("monitor-title").textContent = rec ? `Premise monitor · ${line.id}, ${clock(rec.window)}–${clock(rec.window + WINDOW)}` : `Premise monitor · ${line.id}`;
  if (!rec) { $("monitor").innerHTML = ""; return; }
  const accepted = rec.rating.rating !== null;
  const network = s.check?.source === "reference";
  const rows = PREMISES.map(p => {
    const [sent, truth] = sentTrue(p.id, rec).replace(/^sent /, "").split(", true ");
    const failedAt = rec.fail[p.id];
    const ramp = p.id === "box" && failedAt === undefined && rec.boxRamp !== undefined;
    const state = !accepted ? "" : failedAt !== undefined ? `fails since ${clock(failedAt, true)}`
      : ramp ? "holds on the ramp between two accepted boxes" : "holds";
    const cls = failedAt === undefined && accepted ? "holds" : "";
    const lean = ramp ? "InRamp, hramp · assess_ramp_safe" : `${p.lean} · ${p.theorem}`;
    return `<tr class="${failedAt !== undefined ? "fails" : ""}"><td>${p.name}<div class="small muted mono">${lean}</div></td><td class="mono">${esc(sent)}</td><td class="mono">${esc(truth)}</td><td class="state ${cls}">${state}</td></tr>`;
  }).join("") + (rec.short ? (() => {
    const at = rec.short.fail.carries;
    return `<tr class="${at !== undefined ? "fails" : ""}"><td>${SHORT_CARRIES.name}<div class="small muted mono">${SHORT_CARRIES.lean} · ${SHORT_CARRIES.theorem}</div></td><td class="mono">≤ ${n0(rec.short.current)} A until ${clock(rec.short.until, true)}</td><td class="mono">≤ ${n0(rec.curMax)} A</td><td class="state ${at === undefined ? "holds" : ""}">${at === undefined ? "holds" : `fails since ${clock(at, true)}`}</td></tr>`;
  })() : "");
  const failed = PREMISES.filter(p => rec.fail[p.id] !== undefined);
  let sentence;
  if (!accepted) sentence = `The assessment rated the line's input for this window with the status ${RATE_STATUS[Number(rec.rating.result[0])]}, so no rating is in force and no theorem bounds the conductor.`;
  else if (failed.length) sentence = `The premise${failed.length > 1 ? "s" : ""} ${failed.map(p => p.name.toLowerCase()).join(", ")} failed, so ${[...new Set(failed.map(p => p.theorem))].join(" and ")} gives no bound for ${line.id} in this window.  The module answered correctly for the words it received.`;
  else sentence = `Every premise holds since ${clock(rec.window)}, so rate_sound bounds the conductor of ${line.id} at 100 °C until ${clock(rec.window + WINDOW)}.`;
  if (rec.short) {
    const sf = shortFailures(rec, s.t);
    sentence += `  From ${clock(rec.short.from, true)} to ${clock(rec.short.until, true)} the line carries a short-term current of ${n0(rec.short.current)} A, above its rating, so rate_sound's premise on the current fails, and short_sound covers that interval ${sf.length ? `only if its premises hold, but ${sf.join(", ")} failed` : "with every premise holding"}.`;
  }
  if (network) sentence += "  assess_safe concerns the module's assessment, and this window's assessment came from the reference model, so the network rows report the plant without a theorem behind them.";
  const t1 = Math.min(rec.window + WINDOW, DAY);
  const t0 = Math.max(0, rec.window - 1800);
  const temps = [];
  const cf = [];
  for (let i = t0 / STEP; i <= Math.min(s.t, t1) / STEP; i++) {
    temps.push([i * STEP, s.history.temp[l][i]]);
    cf.push([i * STEP, app.cf.s.history.temp[l][i]]);
  }
  const tv = [...temps, ...cf].map(p => p[1]).filter(Number.isFinite);
  const lo = Math.floor((Math.min(...tv, 95) - 5) / 10) * 10;
  const hi = Math.max(110, Math.ceil((Math.max(...tv) + 3) / 10) * 10);
  const starts = app.events.filter(e => e.type === "fault" && e.t <= s.t && activeFaults({ ...NO_FAULTS, ...e.set }).length).map(e => e.t);
  const faultFrom = activeFaults(s.faults).length && starts.length ? starts.at(-1) : null;
  const passed = s.log.filter(e => e.kind === "monitor" && e.line === l && e.t >= t0 && e.t <= t1).map(e => ({ t: e.t, v: 100, color: COLOURS.over }));
  const c = chart({ x0: t0, x1: t1, y0: lo, y1: hi, height: 160, yTicks: niceTicks(lo, hi), xTicks: [t0, t0 + 900, t0 + 1800, t1],
    xLabel: t => clock(t), label: `Conductor temperature of ${line.id} from ${clock(t0)} to ${clock(t1)}, with the run without faults.`,
    shade: faultFrom !== null ? [{ from: Math.max(faultFrom, t0), to: t1, color: "#fff3d6", label: `fault from ${clock(faultFrom, true)}` }] : [],
    hlines: [{ at: 100, color: COLOURS.over }],
    series: [{ points: cf, color: "#8792a2", width: 1.5, dash: "4 3" }, { points: temps, color: "#17202b" }],
    vlines: [{ at: s.t }], marks: passed });
  $("monitor").innerHTML = `<div class="scroll"><table><thead><tr><th>Premise</th><th>Sent at ${clock(rec.window)}</th><th>True, ${clock(rec.window)}–${clock(s.t)}</th><th></th></tr></thead><tbody>${rows}</tbody></table></div>
    <p class="small" style="margin: 0">${esc(sentence)}</p>
    <figure><figcaption>Conductor temperature of ${line.id} <span>· simulated plant, ${clock(t0)}–${clock(t1)}</span></figcaption>${c}
    <div class="legend"><span><i class="key" style="border-color: #17202b"></i>this run</span><span><i class="key" style="border-color: #8792a2; border-top-style: dashed"></i>the same run without faults</span>${passed.length ? `<span><i class="key" style="border-color: ${COLOURS.over}"></i>T_max passed, ${clock(passed[0].t, true)}</span>` : ""}</div></figure>`;
}

// Event log

function renderLog() {
  const s = app.sim.s;
  const show = { rate: $("f-rate").checked, check: $("f-check").checked, experiments: $("f-exp").checked };
  const entries = [];
  const all = [...s.log, ...app.directLog.filter(e => e.t <= s.t)].sort((a, b) => a.t - b.t);
  for (let i = all.length - 1; i >= 0 && entries.length < 250; i--) {
    const e = all[i];
    if ((e.kind === "rate" || e.kind === "short") && !show.rate) continue;
    if (e.kind === "check" && !show.check) continue;
    if (["experiment", "premise", "monitor"].includes(e.kind) && !show.experiments) continue;
    entries.push(e);
  }
  const row = e => {
    let theorem = e.theorem;
    let bad = /premise failed|no theorem|inconsistency|none/.test(theorem);
    if (e.kind === "rate" && e.inputs.startsWith("Ratings in force")) {
      const w = e.ratings[0].window;
      const rated = PREMISES.filter(p => p.theorem === "rate_sound").map(p => p.id);
      if (s.records.some(rs => rs.some(r => r.window === w && rated.some(id => r.fail[id] !== undefined)))) {
        theorem = "rate_sound · premise failed";
        bad = true;
      }
    }
    const call = e.source === "reference" ? `${e.call} · reference model` : e.call;
    const result = e.kind === "check" ? (e.status === 0 ? `<b>${esc(e.result.split(" · ")[0])}</b> · ${esc(e.result.split(" · ").slice(1).join(" · "))}` : `<span style="color: ${COLOURS.over}"><b>${esc(e.result.split(" · ")[0])}</b></span> · ${esc(e.result.split(" · ").slice(1).join(" · "))}`)
      : e.kind === "monitor" || e.kind === "premise" ? `<span style="color: ${COLOURS.over}">${esc(e.result)}</span>` : esc(e.result);
    return `<tr><td class="mono">${clock(e.t, true)}</td><td class="mono">${esc(call)}</td><td>${esc(e.inputs)}</td><td class="${e.kind === "check" && e.status === 0 ? "good" : ""}">${result}</td><td class="${bad ? "bad" : "muted"}">${esc(theorem)}</td></tr>`;
  };
  $("log").innerHTML = `<table><thead><tr><th style="width: 72px">Time</th><th style="width: 150px">Call</th><th>Inputs</th><th>Result</th><th style="width: 220px">Theorem</th></tr></thead><tbody>${entries.map(row).join("")}</tbody></table>`;
}

// Call the module directly

const RATE_FIELDS = ["Version", "Time", "Conductor bound", "Ambient low", "Ambient high", "Wind lower bound",
  "Irradiance bound", "Direction start", "Direction width", "Line index"];
const FIELDS = {
  rate: RATE_FIELDS,
  short: [...RATE_FIELDS, "Proposed current"],
  check: ["Version", "Bus 1 low", "Bus 1 high", "Bus 2 low", "Bus 2 high", "Bus 3 low", "Bus 3 high",
    "Limit 0–1", "Limit 1–2", "Limit 2–3", "Limit 3–0", "Limit 0–2"],
  checkWscc: ["Version", ...BUSES.flatMap(b => [`Bus ${b} low`, `Bus ${b} high`]), ...BRANCHES.map(b => `Limit ${b.id}`)],
};

const SIGNED = { check: true, checkWscc: true };

const REFERENCE = {
  rate: ws => rateWith(LINE, ws), short: ws => shortWith(LINE, ws), check: ws => checkWith(GRID4, ws),
  checkWscc: ws => checkWith(GRID9, ws),
};

const STATEMENTS = {
  rate: "rateWith_iff: rate accepts exactly when the input has 10 words, version 3, words 1 to 8 in range, the direction start below 3,600 and the width at most 3,600 among them, a line index below the table's 6 lines, the ambient interval ordered and inside the table's range, the conductor bound at most T_max, and 0 A passing the steady-state test at the least attack angle against the named line's azimuth.",
  rateAccepted: "rateWith_rating: the rating passes the steady-state test, lies below 2^14 A, is at least every current below 2^14 A that passes, and expires at t_m + 900 s.  rate_sound: under ModelUntil and a current at most the rating, the conductor stays at or below T_max until the expiry.",
  short: "shortWith_iff: short accepts exactly when the input has 11 words, version 3, words 1 to 8 in range, the current in word 10 below 2^14 A, a line index below the table's 6 lines, the ambient interval ordered and inside the table's range, and the conductor bound at most T_max.",
  shortAccepted: "shortWith_duration: the duration passes the short-term test, lies within the window, and is at least every duration within the window that passes.  short_sound: under ShortUntil and a current at most the proposed one, the conductor stays at or below T_max for the duration.",
  check: "checkWith_iff: check accepts exactly when the input has 1 + 2K + L words, version 1, every injection interval within 2^24 kW of 0 and ordered, every limit at most 2^24 kW, and every line secure over the box.",
  checkOverload: "checkWith_overload: the second word names the least line whose worst-case DC flow over the box exceeds its limit.",
  checkAccepted: "check_sound: every injection in the box gives every line a DC flow, in the table's model, within its limit.",
  checkWscc: "checkWscc_iff: checkWscc accepts exactly when the input has 26 words, version 1, every injection interval within 2^24 kW of 0 and ordered, every limit at most 2^24 kW, and every line of the WSCC grid secure over the box.",
  checkWsccOverload: "checkWscc_overload: the second word names the least line whose worst-case flow in the table's model exceeds its limit.",
  checkWsccAccepted: "checkWscc_sound_dc: every injection in the box gives every line a flow, in the DC model of the WSCC grid's reactances, within its limit plus the rounding margin, at most 67.108864 kW.",
};

const WSCC_BOX = "1,290000,310000,270000,290000,0,0,-302940,-291060,-220320,-211680,0,0,-252451,-242549,0,0";
const PRESETS = {
  rate: [["Worked example", "3,0,33315,30815,31315,61,1000,0,3600,4"], ["Ambient low above high", "3,0,33315,31315,30815,61,1000,0,3600,4"],
    ["Ambient 35–55 °C", "3,0,33315,30815,32815,61,1000,0,3600,4"], ["Conductor 101 °C", "3,0,37415,30815,31315,61,1000,0,3600,4"],
    ["Version 2", "2,0,33315,30815,31315,61,1000,0,3600,4"], ["Nine words", "3,0,33315,30815,31315,61,1000,0,3600"],
    ["Conductor word 2^64 − 1", "3,0,18446744073709551615,30815,31315,61,1000,0,3600,4"],
    ["Time 2^40 s", "3,1099511627776,33315,30815,31315,61,1000,0,3600,4"],
    ["Direction start 360°", "3,0,33315,30815,31315,61,1000,3600,0,4"], ["Direction width 360.1°", "3,0,33315,30815,31315,61,1000,0,3601,4"],
    ["Line index 6", "3,60300,34315,30875,31055,60,709,3110,500,6"],
    ["Cross-wind at 16:45 on 7–8", "3,60300,34315,30875,31055,60,709,3110,500,4"], ["Wind near the axis at 16:45 on 7–8", "3,60300,34315,30875,31055,60,709,2210,500,4"],
    ["Cross-wind at 16:45 on 4–6", "3,60300,34315,30875,31055,60,709,3110,500,1"]],
  short: [["Short at 1,300 A", "3,0,33315,30815,31315,61,1000,0,3600,4,1300"], ["Short at 16,384 A", "3,0,33315,30815,31315,61,1000,0,3600,4,16384"],
    ["Short from 100 °C", "3,0,37315,30815,31315,61,1000,0,3600,4,1300"], ["Short from 90 °C", "3,0,36315,30815,31315,61,1000,0,3600,4,1300"]],
  check: [["Every line at 279,714 kW", "1,300000,600000,-500000,-200000,-300000,0,279714,279714,279714,279714,279714"],
    ["Every line at 469,906 kW", "1,300000,600000,-500000,-200000,-300000,0,469906,469906,469906,469906,469906"],
    ["Lines 0–1, 1–2 at 469,906 kW", "1,300000,600000,-500000,-200000,-300000,0,469906,469906,279714,279714,279714"],
    ["Line 0–1 at 469,906 kW", "1,300000,600000,-500000,-200000,-300000,0,469906,279714,279714,279714,279714"],
    ["Bus 1 low above high", "1,600000,300000,-500000,-200000,-300000,0,469906,469906,469906,469906,469906"]],
  checkWscc: [["Loads 90 %, Birch 300, Cedar 280, lines at 1,000 A", `${WSCC_BOX},215650,215650,215650,215650,215650,215650,261182,451182,332432`],
    ["The same, lines at 833 A", `${WSCC_BOX},179625,179625,179625,179625,179625,179625,261182,451182,332432`],
    ["The same at 1,000 A, line 7–8 without a rating", `${WSCC_BOX},215650,215650,215650,215650,0,215650,261182,451182,332432`]],
};

/** The word of a field's text: a decimal from 0 to 2^64 − 1, or from −2^63 for `check`. */
function parseWord(text, signed) {
  const t = text.trim().replace(/,/g, "");
  if (!/^-?\d+$/.test(t)) return null;
  const v = BigInt(t);
  if (v > 2n ** 64n - 1n || v < (signed ? -(2n ** 63n) : 0n)) return null;
  return BigInt.asUintN(64, v);
}

/** The reading of each word in physical units, and whether the word fails a check of the program. */
function readings(name, words) {
  const out = words.map(() => ({ text: "", bad: false }));
  const n = i => (words[i] === null || words[i] === undefined ? null : words[i]);
  if (SIGNED[name]) {
    const buses = name === "check" ? 3 : BUSES.length;
    const lines = name === "check" ? 5 : BRANCHES.length;
    words.forEach((w, i) => {
      if (w === null) { out[i] = { text: "not a word", bad: true }; return; }
      if (i === 0) out[i] = { text: String(w), bad: w !== 1n };
      else if (i <= 2 * buses) {
        const v = BigInt.asIntN(64, w);
        out[i] = { text: `${(Number(v) / 1000).toLocaleString("en-US")} MW`, bad: v < -(2n ** 24n) || v > 2n ** 24n };
        if (i % 2 === 0 && n(i - 1) !== null && BigInt.asIntN(64, words[i - 1]) > v) { out[i].bad = out[i - 1].bad = true; out[i].text += ", below low"; }
      } else if (i <= 2 * buses + lines) out[i] = { text: `${(Number(w) / 1000).toLocaleString("en-US")} MW`, bad: w > 2n ** 24n };
      else out[i] = { text: "extra word", bad: true };
    });
    return out;
  }
  const temp = w => `${n2(celsius(w))} °C`;
  words.forEach((w, i) => {
    if (w === null) { out[i] = { text: "not a word", bad: true }; return; }
    switch (i) {
      case 0: out[i] = { text: String(w), bad: w !== 3n }; break;
      case 1: out[i] = { text: `${w.toLocaleString("en-US")} s`, bad: w >= 2n ** 40n }; break;
      case 2: out[i] = { text: temp(w), bad: w > 2n ** 16n || w > LINE[1] }; if (w > LINE[1] && w <= 2n ** 16n) out[i].text += ", above T_max"; break;
      case 3: case 4: out[i] = { text: temp(w), bad: w > 2n ** 16n || (i === 3 ? w < LINE[4] : w > LINE[5]) }; break;
      case 5: out[i] = { text: `${n2(Number(w) / 100)} m/s`, bad: w > 2n ** 16n }; break;
      case 6: out[i] = { text: `${n0(Number(w))} W/m²`, bad: w > 2n ** 11n }; break;
      case 7: out[i] = { text: w < 3600n ? `${(Number(w) / 10).toFixed(1)}°` : `${w.toLocaleString("en-US")} tenths of a degree`, bad: w >= 3600n }; break;
      case 8: out[i] = { text: w <= 3600n ? `${(Number(w) / 10).toFixed(1)}° clockwise` : `${w.toLocaleString("en-US")} tenths of a degree`, bad: w > 3600n }; break;
      case 9: out[i] = { text: w < 6n ? `line ${LINES[Number(w)].id}, ${deg(LINES[Number(w)].azimuth)}°` : "no such line", bad: w >= 6n }; break;
      case 10: if (name === "short") { out[i] = { text: `${w.toLocaleString("en-US")} A`, bad: w >= 2n ** 14n }; break; }
      // falls through
      default: out[i] = { text: "extra word", bad: true };
    }
  });
  if (n(3) !== null && n(4) !== null && words[3] > words[4]) {
    out[3].bad = out[4].bad = true;
    out[3].text += ", above high";
  }
  return out;
}

function renderCall() {
  const d = app.direct;
  const fields = FIELDS[d.name];
  const words = d.words.map(t => parseWord(t, SIGNED[d.name]));
  const reads = readings(d.name, words);
  $("exports").innerHTML = ["rate", "short", "check", "checkWscc"].map(x => `<button data-export="${x}" aria-pressed="${x === d.name}" class="mono">${x}</button>`).join("");
  const by = app.calls.module(d.name) ? `Calls go to ${app.host.info.name}, the instance that runs the simulation, and leave the simulation unchanged.` : "The module did not load, so calls go to the reference model.";
  $("call-note").textContent = `${by}  Any word may hold any value from 0 to 2^64 − 1${SIGNED[d.name] ? `, and an injection may be negative; ${d.name === "check" ? "check is the export of the four-bus test grid" : "checkWscc checks the WSCC 9-bus grid"}` : ""}.`;
  $("words").innerHTML = `<thead><tr><th>#</th><th>Field</th><th>Word</th><th>Reads as</th></tr></thead><tbody>${d.words.map((t, i) => `<tr><td class="mono muted">${i}</td><td>${esc(fields[i] ?? "Extra")}</td><td><input class="word${reads[i].bad ? " invalid" : ""}" data-word="${i}" value="${esc(t)}" aria-label="Word ${i}, ${esc(fields[i] ?? "extra")}"></td><td class="${reads[i].bad ? "invalid" : "muted"}">${esc(reads[i].text)}</td></tr>`).join("")}</tbody>`;
  $("call").textContent = `Call ${d.name}`;
  const o = d.outcome;
  if (o) {
    const status = Number(o.words[0]);
    const names = SIGNED[o.name] ? CHECK_STATUS : RATE_STATUS;
    let text = STATEMENTS[o.name];
    if (status === 0) text += `  ${STATEMENTS[`${o.name}Accepted`]}`;
    if (SIGNED[o.name] && status === 5) text += `  ${STATEMENTS[`${o.name}Overload`]}`;
    $("call-result").innerHTML = o.error
      ? `<span class="mono" style="color: ${COLOURS.over}">${esc(o.name)} trapped: ${esc(o.error)}</span>`
      : `<div class="mono">${esc(o.name)} → ${o.words.join(", ")} · status ${names[status] ?? status}${o.source === "module" ? "" : " · reference model"}</div><div style="margin-top: 4px">${esc(text)}</div>`;
  } else {
    $("call-result").textContent = "The result words, the status, and the statement of the matching theorem appear here.";
  }
  $("presets").innerHTML = PRESETS[d.name].map(([label, ws], i) => {
    const r = app.calls[d.name](ws.split(",").map(w => BigInt.asUintN(64, BigInt(w))));
    const status = Number(r.words[0]);
    const names = SIGNED[d.name] ? CHECK_STATUS : RATE_STATUS;
    const shown = status === 0 ? (d.name === "rate" ? `${r.words[1]} A` : d.name === "short" ? `${r.words[1]} s` : "accepted") : names[status];
    return `<button data-preset="${i}"><span>${esc(label)}</span><span class="r">${esc(shown)}</span></button>`;
  }).join("");
}

function callDirect() {
  const d = app.direct;
  const words = d.words.map(t => parseWord(t, SIGNED[d.name]));
  if (words.some(w => w === null)) {
    d.outcome = { name: d.name, error: "a field does not hold a word", words: [] };
  } else {
    try {
      const r = app.calls[d.name](words);
      d.outcome = { name: d.name, words: r.words, source: r.source };
    } catch (e) {
      d.outcome = { name: d.name, error: e.message, words: [] };
    }
    const status = Number(d.outcome.words[0]);
    const names = SIGNED[d.name] ? CHECK_STATUS : RATE_STATUS;
    app.directLog.push({ t: app.sim.s.t, kind: "experiment", call: d.name, source: d.outcome.source,
      inputs: `Direct call with [${words.join(", ")}]`, result: `${names[status] ?? status} · ${d.outcome.words.join(", ")}`,
      theorem: status === 0 ? { rate: "rate_sound", short: "short_sound", check: "check_sound", checkWscc: "checkWscc_sound_dc" }[d.name]
        : d.name === "checkWscc" ? "checkWscc_iff" : `${d.name}With_iff` });
    app.dirty = true;
  }
  renderCall();
}

function fuzzDirect() {
  const d = app.direct;
  const cases = inputs(d.name, 1000, app.fuzzSeed++);
  const r = compare(cases, ws => app.calls[d.name](ws).words, REFERENCE[d.name]);
  const names = SIGNED[d.name] ? CHECK_STATUS : RATE_STATUS;
  const counts = [...r.statuses].sort((a, b) => Number(a[0] - b[0])).map(([k, v]) => `${names[Number(k)]} ${v}`).join(" · ");
  const against = app.calls.module(d.name) ? "differences from the reference model" : "differences (the module did not load, so both sides are the reference model)";
  $("fuzz-result").innerHTML = `${esc(counts)}<br>${r.traps.length} traps · ${r.differences.length} ${against}${r.differences.length ? `<br><span class="mono">${esc(r.differences[0].words.join(","))}: ${r.differences[0].got} against ${r.differences[0].want}</span>` : ""}`;
}

// Rendering and controls

function render() {
  if (!app.dirty) return;
  app.dirty = false;
  document.body.classList.toggle("experiments", app.view === "experiments");
  renderHeader();
  renderBanner();
  renderMap();
  if (app.view === "console") {
    renderLine();
    renderPremises();
    renderWeather();
  } else {
    renderOperator();
    renderFaults();
    renderMonitor();
  }
  renderLog();
}

function frame(now) {
  if (app.playing) {
    const dt = ((now - app.last) / 1000) * app.speed + app.carry;
    const steps = Math.floor(dt / STEP);
    app.carry = dt - steps * STEP;
    if (steps > 0) advance(Math.min(steps, 900) * STEP);
    if (app.sim.s.t >= DAY) { app.playing = false; app.dirty = true; }
  }
  app.last = now;
  render();
  requestAnimationFrame(frame);
}

function controls() {
  $("play").onclick = () => { app.playing = !app.playing; app.carry = 0; app.dirty = true; };
  $("speed").onchange = e => { app.speed = Number(e.target.value); };
  $("back").onclick = () => {
    const t = app.sim.s.t;
    rebuild(Math.max(0, Math.ceil(t / WINDOW) * WINDOW - WINDOW));
  };
  $("forward").onclick = () => advance(Math.floor(app.sim.s.t / WINDOW) * WINDOW + WINDOW - app.sim.s.t);
  $("view").onclick = () => { app.view = app.view === "console" ? "experiments" : "console"; app.dirty = true; if (app.view === "experiments") renderCall(); };
  $("to-experiments").onclick = e => { e.preventDefault(); $("view").click(); };
  for (const [id, key] of [["t-wind", "wind"], ["t-sensors", "sensors"], ["t-static", "static"]]) {
    $(id).onchange = e => { app.toggles[key] = e.target.checked; app.dirty = true; };
  }
  $("view-map").onclick = () => { app.oneLine = false; app.dirty = true; };
  $("view-oneline").onclick = () => { app.oneLine = true; app.dirty = true; };
  $("map").onclick = e => {
    const hit = e.target.closest("[data-line]");
    if (hit) { app.selected = Number(hit.dataset.line); app.dirty = true; $("short-result").textContent = ""; }
  };
  $("stations").onclick = e => {
    const b = e.target.closest("[data-station]");
    if (b) { app.station = Number(b.dataset.station); app.dirty = true; }
  };
  $("scenario").innerHTML = SCENARIOS.map((s, i) => `<option value="${i}">${esc(s.name)}</option>`).join("");
  $("scenario").onchange = e => { app.scenario = Number(e.target.value); app.knots = stationKnots(SCENARIOS[app.scenario]); rebuild(app.sim.s.t); };
  $("reset-weather").onclick = () => { app.knots = stationKnots(SCENARIOS[app.scenario]); rebuild(app.sim.s.t); };
  $("weather").addEventListener("pointerdown", dragWeather);
  $("evaluate").onclick = evaluateShort;
  $("mode-economic").onclick = () => addEvent({ type: "operator", set: { mode: "economic" }, text: "Economic dispatch" });
  $("mode-manual").onclick = () => {
    const out = app.sim.s.out;
    addEvent({ type: "operator", set: { mode: "manual", birch: Math.round(out.birch / 10) * 10, cedar: Math.round(out.cedar / 5) * 5 }, text: "Manual dispatch" });
  };
  for (const id of ["birch", "cedar"]) {
    $(id).onchange = e => addEvent({ type: "operator", set: { [id]: Number(e.target.value) }, dispatch: true,
      text: `Manual dispatch: ${id === "birch" ? "Birch" : "Cedar"} ${e.target.value} MW` });
  }
  $("level").onchange = e => addEvent({ type: "operator", set: { level: Number(e.target.value) / 100 }, text: `Load level ${e.target.value} %` });
  $("spread").onchange = e => addEvent({ type: "operator", set: { spread: Number(e.target.value) }, text: `Load spread in the check ± ${Number(e.target.value) * 100} %` });
  $("clear-faults").onclick = clearFaults;
  for (const id of ["f-rate", "f-check", "f-exp"]) $(id).onchange = () => { app.dirty = true; };
  buildFaults();
  $("exports").onclick = e => {
    const b = e.target.closest("[data-export]");
    if (!b) return;
    app.direct.name = b.dataset.export;
    app.direct.words = PRESETS[app.direct.name][0][1].split(",");
    app.direct.outcome = null;
    renderCall();
  };
  $("words").addEventListener("change", e => {
    const i = e.target.dataset.word;
    if (i === undefined) return;
    app.direct.words[Number(i)] = e.target.value;
    renderCall();
  });
  $("add-word").onclick = () => { app.direct.words.push("0"); renderCall(); };
  $("remove-word").onclick = () => { app.direct.words.pop(); renderCall(); };
  $("call").onclick = callDirect;
  $("presets").onclick = e => {
    const b = e.target.closest("[data-preset]");
    if (!b) return;
    app.direct.words = PRESETS[app.direct.name][Number(b.dataset.preset)][1].split(",");
    callDirect();
  };
  $("fuzz").onclick = fuzzDirect;
}

async function start() {
  try {
    app.host = await ModuleHost.fetch(MODULE_URL);
  } catch (e) {
    app.loadError = e.message;
  }
  app.calls = new Calls(app.host, GRID9);
  app.knots = stationKnots(SCENARIOS[app.scenario]);
  provenance();
  controls();
  rebuild(Math.min(Math.floor(START / STEP) * STEP, DAY));
  if (app.view === "experiments") renderCall();
  requestAnimationFrame(frame);
}

start();
