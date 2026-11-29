// Unit tests of the console's simulation, Demos/LineRating/console/: the DC flows and the PTDFs of
// the WSCC 9-bus network, the conversion of readings to words and its rounding, the steady rating
// of IEEE 738's example, the premise monitor on constructed values, a day of each scenario without
// a fault, and the experiments of Demos/LineRating/console.md.  The runs call the reference model,
// which tests/linerating/console/module.test.mjs compares with the module.
//
//   node --test tests/linerating/console/simulation.test.mjs

import assert from "node:assert/strict";
import test from "node:test";
import { Calls } from "../../../Demos/LineRating/console/host.js";
import { BRANCHES, BUSES, flows, GRID9, LINES, PTDF, PTDF_PPM } from "../../../Demos/LineRating/console/network.js";
import { RULE } from "../../../Demos/LineRating/console/reference.js";
import { steadyRating } from "../../../Demos/LineRating/console/physics.js";
import { generator } from "../../../Demos/LineRating/console/random.js";
import { assessWords, boxOf, coolingRatio, DAY, failures, inRamp, loadsAt, PREMISES, shortFailures, Simulation, WINDOW, worstFlows } from "../../../Demos/LineRating/console/simulation.js";
import { SCENARIOS, stationKnots } from "../../../Demos/LineRating/console/weather.js";
import { celsius, ck, cms, directionWords, rateWords, SPREAD, stationBounds, wm2 } from "../../../Demos/LineRating/console/words.js";

const h = (hh, mm = 0) => hh * 3600 + mm * 60;

function run(scenario, events = [], until = DAY, extra = {}) {
  const world = { knots: stationKnots(SCENARIOS[scenario]), seed: 738, calls: new Calls(null, GRID9),
    events, exact: false, ...extra };
  return new Simulation(world).advanceTo(until).s;
}

const failed = (s, premise) => s.log.filter(e => e.kind === "premise" && e.premise === premise);
const linesOf = entries => [...new Set(entries.flatMap(e => e.lines.map(l => LINES[l].id)))].sort();

test("the DC flows of the design's dispatch", () => {
  const p = BUSES.map(() => 0);
  const at = (bus, mw) => { p[BUSES.indexOf(bus)] = mw; };
  at(2, 370); at(3, 275); at(5, -330); at(6, -240); at(8, -275);
  const f = Object.fromEntries(flows(PTDF, p).map((x, i) => [BRANCHES[i].id, Math.round(x * 10) / 10]));
  assert.deepEqual(f, { "4-5": 125.6, "4-6": 74.4, "5-7": -204.4, "6-9": -165.6, "7-8": 165.6,
    "8-9": -109.4, "1-4": 200, "2-7": 370, "3-9": 275 });
});

test("the PTDFs in ppm equal the design's table", () => {
  const table = [
    [-638660, -384841, 0, -875147, -135135, -638660, -532902, -384841],
    [-361340, -615159, 0, -124853, -864865, -361340, -467098, -615159],
    [-638660, -384841, 0, 124853, -135135, -638660, -532902, -384841],
    [-361340, -615159, 0, -124853, 135135, -361340, -467098, -615159],
    [361340, -384841, 0, 124853, -135135, 361340, -532902, -384841],
    [361340, -384841, 0, 124853, -135135, 361340, 467098, -384841],
    Array(8).fill(-1000000),
    [1000000, 0, 0, 0, 0, 0, 0, 0],
    [0, 1000000, 0, 0, 0, 0, 0, 0],
  ];
  assert.deepEqual(PTDF_PPM.map(r => r.map(Number)), table);
  PTDF.forEach((row, l) => row.forEach((x, k) => assert.ok(Math.abs(x * 1e6 - table[l][k]) <= 0.5)));
  assert.equal(GRID9.length, 3 + 9 * 8);
  assert.deepEqual(GRID9.slice(0, 3), [1n, 9n, 8n]);
});

test("each conversion rounds in the direction that keeps the bound", () => {
  assert.equal(ck(60, true), 33315);
  assert.equal(ck(60, false), 33315);
  assert.equal(ck(37.234, true), 31039);
  assert.equal(ck(37.234, false), 31038);
  assert.equal(cms(0.619), 61);
  assert.equal(cms(-0.3), 0);
  assert.equal(wm2(820.01), 821);
  const rng = generator(1);
  for (let i = 0; i < 10000; i++) {
    const c = -40 + 140 * rng.float();
    assert.ok(celsius(ck(c, true)) >= c - 1e-9 && celsius(ck(c, false)) <= c + 1e-9);
    const v = 6 * rng.float();
    assert.ok(cms(v) / 100 <= v);
    const g = 1100 * rng.float();
    assert.ok(wm2(g) >= g);
  }
  const readings = { ambient: [36.1, 36.4], wind: [1.15, 1.3], from: [296, 301], irradiance: [700, 760] };
  const forecast = { ambient: [36.2, 36.8], wind: [1.0, 1.2], from: [246, 297], irradiance: [620, 760] };
  const b = stationBounds(readings, forecast, SPREAD.normal);
  assert.ok(Math.abs(b.ambient[0] - (36.1 - 0.8)) < 1e-9 && Math.abs(b.ambient[1] - (36.8 + 0.8)) < 1e-9);
  assert.ok(Math.abs(b.wind - 0.6) < 1e-9);
  assert.ok(Math.abs(b.irradiance - 760 * 1.03 * 1.05) < 1e-9);
  assert.deepEqual(b.from, [226, 321]);
  assert.deepEqual(directionWords(b), [2260, 950]);
  assert.deepEqual(rateWords(900, 59.25, b, 4), [3n, 900n, 33310n, 30845n, 31075n, 60n, 822n, 2260n, 950n, 4n]);
});

test("the heat balance gives the standard's rating of 1,025 A", () => {
  const w = { ambient: 40, wind: 0.61, phi: 90, irradiance: 0, elevation: 0 };
  assert.equal(Math.round(steadyRating(100, w, 22.44)), 1025);
});

test("the premise monitor names each failed premise on constructed values", () => {
  const words = [3n, 0n, 33315n, 30815n, 31315n, 61n, 1000n, 3500n, 400n, 4n];
  const base = { start: 59.99, ambient: 36, wind: 0.62, irradiance: 999, current: 778, vpf: 0.97,
    cooling: 1.01, direction: 10, inBox: true, open: null };
  const fails = v => Object.entries(failures(words, 778, { ...base, ...v }))
    .filter(([, f]) => f).map(([id]) => id);
  assert.deepEqual(fails({}), []);
  assert.deepEqual(fails({ start: null }), []);
  assert.deepEqual(fails({ start: 60.01 }), ["start"]);
  assert.deepEqual(fails({ ambient: 34.99 }), ["ambient"]);
  assert.deepEqual(fails({ ambient: 40.01 }), ["ambient"]);
  assert.deepEqual(fails({ wind: 0.6099 }), ["wind"]);
  assert.deepEqual(fails({ irradiance: 1000.5 }), ["irradiance"]);
  assert.deepEqual(fails({ cooling: 0.99 }), ["cooling"]);
  assert.deepEqual(fails({ direction: 350 }), []);
  assert.deepEqual(fails({ direction: 30 }), []);
  assert.deepEqual(fails({ direction: 30.1 }), ["direction"]);
  assert.deepEqual(fails({ direction: 349.9 }), ["direction"]);
  assert.deepEqual(fails({ direction: null }), []);
  assert.deepEqual(fails({ current: 778.1 }), ["carries"]);
  assert.deepEqual(fails({ vpf: 0.9 }), ["kappa"]);
  assert.deepEqual(fails({ inBox: false }), ["box"]);
  assert.deepEqual(fails({ open: "5-7" }), ["ptdf"]);
  const air = (wind, phi, elevation) => ({ ambient: 30, wind, phi, irradiance: 0, elevation });
  for (const v of [0, 0.3, 0.61, 1, 1.5, 2, 3, 5]) {
    for (const phi of [0, 10, 30, 45, 60, 90]) assert.ok(coolingRatio(air(v, phi, 0), phi) >= 1, `${v} m/s, ${phi}°`);
    assert.ok(coolingRatio(air(v, 90, 0), 0) >= 1);
  }
  assert.ok(coolingRatio(air(0.3, 0, 2000), 0) < 1);
  assert.ok(coolingRatio(air(1, 0, 0), 60) < 1);
});

const DESIGN = PREMISES.filter(p => !["carries", "box"].includes(p.id)).map(p => p.id);


for (const [i, scenario] of SCENARIOS.entries()) {
  test(`${scenario.name}: a day without a fault`, async t => {
    const s = run(i);
    await t.test("no conductor exceeds T_max", () => {
      assert.deepEqual(s.log.filter(e => e.kind === "monitor").map(e => e.inputs), []);
    });
    await t.test("no premise fails other than Carries and the box", () => {
      for (const id of DESIGN) assert.deepEqual(linesOf(failed(s, id)), [], id);
    });
    await t.test("Carries fails only in windows without a secure dispatch", () => {
      const bad = failed(s, "carries").filter(e =>
        e.lines.some(l => s.records[l].findLast(r => r.window <= e.t).secure));
      assert.deepEqual(bad.map(e => e.t), []);
    });
    await t.test("no premise fails", () => {
      assert.deepEqual(PREMISES.filter(p => failed(s, p.id).length).map(p => p.id), []);
    });
  });
}

const worst = (check, id) => worstFlows(check.box)[BRANCHES.findIndex(b => b.id === id)];
const rating78 = (s, t) => s.records[4].findLast(r => r.window <= t).rating.rating;

test("the experiments of the design break their premises", async t => {
  const plain = run(0, [], h(17, 15));
  await t.test("Hollis WX direction feed wrong, +90 degrees at 16:44 and at 19:44", () => {
    const late = run(0, [{ t: h(16, 44) + 10, type: "fault", set: { direction: 90 }, text: "" }], h(17, 30));
    assert.deepEqual(linesOf(failed(late, "direction")), ["7-8"]);
    assert.equal(failed(late, "direction")[0].t, h(17));
    assert.equal(rating78(late, h(17, 15)), rating78(run(0, [], h(17, 30)), h(17, 15)));
    assert.ok(Number(late.records[4].find(r => r.window === h(17, 15)).rating.words[5]) < 50);
    const day = run(0);
    const s = run(0, [{ t: h(19, 44) + 10, type: "fault", set: { direction: 90 }, text: "" }]);
    assert.equal(failed(s, "direction")[0].t, h(20));
    assert.match(failed(s, "direction")[0].inputs, /^7-8: Wind direction in the interval$/);
    const sent = r => Number(r.records[4].find(x => x.window === h(20)).rating.words[7]);
    const shift = (((sent(s) - sent(day) - 900) % 3600) + 3600) % 3600;
    assert.ok(shift <= 20 || shift >= 3580, `${sent(s)} ${sent(day)}`);
    assert.ok(rating78(s, h(20)) > rating78(day, h(20)) + 200);
    const current = Math.max(...s.history.current[4].slice(h(20) / 10, h(21) / 10));
    assert.ok(current > Math.max(...day.records[4].filter(r => r.window >= h(20) && r.window < h(21)).map(r => r.rating.rating)));
    assert.deepEqual(s.log.filter(e => e.kind === "monitor"), []);
  });
  await t.test("anemometer bias +1.0 m/s at 16:00", () => {
    const s = run(0, [{ t: h(16), type: "fault", set: { anemometer: 1 }, text: "" }], h(17, 15));
    assert.deepEqual(linesOf(failed(s, "wind")), ["7-8"]);
    assert.ok(rating78(s, h(17)) > rating78(plain, h(17)));
  });
  await t.test("thermometer bias -5 C at 15:00", () => {
    const s = run(0, [{ t: h(15), type: "fault", set: { thermometer: -5 }, text: "" }], h(17, 15));
    assert.deepEqual(linesOf(failed(s, "ambient")), ["7-8"]);
    assert.ok(rating78(s, h(17)) > rating78(plain, h(17)));
  });
  await t.test("monitor bias -10 C on 7-8", () => {
    const s = run(0, [{ t: h(15), type: "fault", set: { monitor: -10, monitorLine: "7-8" }, text: "" }], h(17, 15));
    assert.deepEqual(linesOf(failed(s, "start")), ["7-8"]);
  });
  await t.test("forecast spread none", () => {
    const s = run(0, [{ t: 0, type: "fault", set: { spread: "none" }, text: "" }]);
    assert.ok(failed(s, "wind").length > 0);
    assert.deepEqual(s.log.filter(e => e.kind === "monitor"), []);
  });
  await t.test("dispatch past the check, Birch 450 MW at 16:45", () => {
    const s = run(0, [{ t: h(16, 44), type: "fault", set: { pastCheck: true }, text: "" },
      { t: h(16, 45), type: "operator", set: { mode: "manual", birch: 450, cedar: 195 },
        dispatch: true, text: "" }], h(17, 15));
    const check = s.log.find(e => e.kind === "check" && e.t === h(16, 45));
    assert.deepEqual([check.status, check.resultWords[1], check.resultWords[26]], [6, 2n, 5n]);
    assert.ok(worst(check, "7-8") > check.limits[4] / 1000);
    assert.ok(linesOf(failed(s, "carries")).includes("7-8"));
    assert.ok(s.history.current[4][h(17, 10) / 10] > rating78(s, h(17)) + 50);
  });
  await t.test("voltage sag 0.90 per unit at Hollis", () => {
    const s = run(0, [{ t: h(16), type: "fault", set: { sag: 0.9 }, text: "" }], h(17, 15));
    assert.deepEqual(linesOf(failed(s, "kappa")), ["7-8", "8-9"]);
    const ratio = s.history.current[4][h(17) / 10] / plain.history.current[4][h(17) / 10];
    assert.ok(Math.abs(ratio - 1 / 0.9) < 0.01, `${ratio}`);
  });
  await t.test("elevation 2,000 m", () => {
    const s = run(0, [{ t: h(12), type: "fault", set: { elevation: true }, text: "" }]);
    assert.ok(failed(s, "cooling").length > 0);
    assert.deepEqual(s.records[4].map(r => r.rating.rating), run(0).records[4].map(r => r.rating.rating));
  });
  await t.test("open 5-7 at 16:00", () => {
    const s = run(0, [{ t: h(16), type: "fault", set: { open: "5-7" }, text: "" }], h(17, 15));
    assert.deepEqual(linesOf(failed(s, "ptdf")), LINES.map(l => l.id).sort());
    assert.ok(failed(s, "carries").length > 0);
    assert.ok(s.log.some(e => e.kind === "monitor"));
    assert.ok(s.history.current[2].slice(h(16) / 10 + 1, h(17) / 10).every(x => x === 0));
  });
});

test("the loads at the peak are the design's", () => {
  assert.deepEqual(loadsAt(h(16), 1), [330, 240, 275]);
});

test("the assessments at 05:55 send the window's words, and the module's rule converts the ratings", () => {
  const s = run(0, [], h(6));
  const at = s.log.filter(e => e.kind === "check" && e.t === h(5, 55));
  assert.match(at[0].inputs, /^Economic dispatch for 06:00–06:15, \d+ candidates?: Birch/);
  assert.equal(at[0].words.length, 77);
  const rated = when => s.log.find(e => e.kind === "rate" && e.inputs.startsWith(when)).ratings;
  const provisional = rated("Provisional ratings from the forecast for 06:00");
  assert.deepEqual(at[0].words.slice(1, 61), provisional.flatMap(r => r.words));
  provisional.forEach((r, l) => {
    assert.equal(r.limit, Math.floor(r.rating * 215718267 / 1e6) - 68);
    assert.equal(at[0].resultWords[5 + 4 * l], BigInt(r.limit));
  });
  const inW = at.find(e => e.inputs.startsWith("The same schedule"));
  assert.deepEqual(inW.words.slice(1, 61), rated("Ratings in force for 05:45").flatMap(r => r.words));
});

test("the first candidate at 05:55 passes without curtailment exactly when T1's limit in the rule holds its box", () => {
  const s = run(0, [], h(6));
  const mean = [0, 300, 600, 900].map(d => loadsAt(h(6) + d, 1).reduce((a, b) => a + b, 0)).reduce((a, b) => a + b) / 4;
  const peak = loadsAt(h(6, 15), 1).reduce((a, b) => a + b, 0);
  const sched = Simulation.candidates(mean)[0];
  assert.deepEqual([sched.birch, Math.round(sched.alder * 1e6) / 1e6], [310, 200]);
  const words = assessWords([], boxOf({ birch: [sched.birch], cedar: [sched.cedar] }, h(6), h(6, 15), 1, 0.02))
    .slice(1).map(w => BigInt.asIntN(64, w));
  const t1 = -words.filter((_, i) => i % 2 === 0).reduce((a, b) => a + b, 0n);
  assert.equal(t1, 237747n);
  const terms = 200 + 2 * 10 + 0.02 * peak + (peak - mean);
  assert.ok(Math.abs(terms * 1000 - Number(t1)) <= 4, `${terms}`);
  const chosen = s.log.find(e => e.kind === "check" && e.t === h(5, 55));
  assert.equal(/^Economic dispatch for 06:00–06:15, 1 candidate: Birch 310 MW/.test(chosen.inputs), t1 <= RULE[3]);
  assert.equal(s.log.some(e => e.call === "curtailment" && e.t === h(5, 55)), t1 > RULE[3]);
});

test("under the redispatch rule, the box premise fails only without an accepted check or for a ramp at a window's start", () => {
  const s = run(0);
  const failing = s.records.flat().filter(r => r.boxLeft);
  const reasons = new Set(failing.map(r => r.boxLeft.reason));
  assert.ok([...reasons].every(x => ["a ramp that leaves every accepted box", "no accepted check"].includes(x)), [...reasons].join(", "));
  for (const r of failing.filter(x => x.boxLeft.reason !== "no accepted check")) {
    assert.equal(r.boxLeft.t, r.window);
    assert.ok(r.boxOut <= 6, `${r.boxOut}`);
    const old = s.log.find(e => e.kind === "check" && e.t === r.window && e.inputs.startsWith("Schedule"));
    assert.equal(old.status, 6);
  }
  assert.ok(s.records[0].filter(r => r.boxLeft).every(r => r.window >= h(11) && r.window < h(19)));
  const covered = s.log.filter(e => e.call === "dispatch" && /between two accepted boxes/.test(e.result));
  assert.ok(covered.length > 20);
  for (const e of covered) {
    const checks = s.log.filter(x => x.kind === "check" && x.t === e.t);
    assert.match(checks.at(-1).inputs, /which it passes as well, so it ramps now$|^Redispatch chosen at /);
    assert.ok(checks.slice(-2).every(x => x.status === 0));
  }
  const pending = new Set(s.records.flat().filter(r => r.boxRamp !== undefined).map(r => r.window));
  assert.ok(pending.size > 20);
  assert.ok(s.log.filter(e => e.call === "dispatch" && /leaves/.test(e.result)).every(e => e.t % WINDOW === 0));
});

test("a redispatch that passes only the next window's check ramps at that window's start", () => {
  const world = { knots: stationKnots(SCENARIOS[0]), seed: 738, calls: new Calls(null, GRID9), events: [], exact: false };
  const sim = new Simulation(world);
  while (sim.s.t < h(18, 40)) sim.step();
  sim.s.inForce = sim.s.inForce.map(r => ({ ...r, words: r.words.map((w, i) => (i === 2 ? 37415n : w)) }));
  const start = Math.max(Math.round(sim.s.shed * 100) - 1, 0);
  sim.advanceTo(h(18, 40));
  const s = sim.s;
  const plan = s.log.filter(e => e.kind === "check" && e.t === h(18, 40)).at(-1);
  assert.match(plan.inputs, /so it ramps at 18:45$/);
  const levels = [...Array(16 - start).keys()].map(i => start + i);
  const tried = levels.map(x => Simulation.candidates([0, 300, 600, 900]
    .map(d => loadsAt(h(18, 45) + d, 1 - x / 100).reduce((a, b) => a + b, 0)).reduce((a, b) => a + b) / 4).length);
  assert.equal(Number(/(\d+) candidates/.exec(plan.inputs)[1]), tried.reduce((a, b) => a + b));
  assert.ok(s.pending);
  const target = { ...s.pending };
  sim.advanceTo(h(18, 45));
  const chosen = s.log.find(e => e.kind === "check" && e.t === h(18, 45) && e.inputs.startsWith("Redispatch chosen at 18:40"));
  assert.equal(chosen.status, 0);
  assert.deepEqual(s.ramp.to, target);
  assert.equal(s.ramp.t0, h(18, 45));
  const ramp = s.log.find(e => e.call === "dispatch" && e.t === h(18, 45));
  assert.match(ramp.result, /^(ramp between two accepted boxes|the ramp stays inside the new accepted box)$/);
});

test("a redispatch at once after the window's check rejects the schedule fails the box premise for its ramp", () => {
  const s = run(0, [{ t: h(8, 14) + 50, type: "operator", set: { level: 1.1 }, text: "" }], h(8, 20));
  assert.equal(s.log.find(e => e.kind === "check" && e.t === h(8, 15) && e.inputs.startsWith("Schedule")).status, 6);
  assert.equal(s.log.find(e => e.call === "dispatch" && e.t === h(8, 15)).result, "the ramp leaves every accepted box");
  const rec = s.records[4].find(r => r.window === h(8, 15));
  assert.equal(rec.boxLeft.reason, "a ramp that leaves every accepted box");
  assert.ok([2, 3].includes(rec.boxLeft.bus));
  assert.ok(rec.boxOut <= 6, `${rec.boxOut}`);
  assert.equal(s.records[4].find(r => r.window === h(8)).boxLeft.reason, "an injection outside the accepted box");
});

const shortEvent = (t, line, current) => ({ t, after: true, type: "operator", short: { line, current }, text: "" });

test("a short-term current without a fault keeps the conductor at or below T_max", () => {
  const s = run(0, [shortEvent(h(16, 45), "7-8", 1500)], h(17));
  const rec = s.records[4].find(r => r.window === h(16, 45));
  const entry = s.log.find(e => e.kind === "short");
  assert.equal(entry.resultWords[0], 0n);
  const until = Number(entry.resultWords[2]);
  assert.equal(rec.short.until, until);
  const steps = [];
  for (let t = h(16, 45); t + 10 <= until; t += 10) steps.push(s.history.current[4][t / 10]);
  assert.ok(steps.length > 10 && steps.every(x => x === 1500));
  assert.notEqual(s.history.current[4][Math.ceil(until / 10) + 1], 1500);
  const temps = Array.from(s.history.temp[4].slice(h(16, 45) / 10, until / 10 + 1));
  assert.ok(Math.max(...temps) <= 100, `${Math.max(...temps)}`);
  assert.ok(Math.max(...temps) > temps[0] + 5);
  assert.deepEqual(shortFailures(rec, until), []);
  assert.notEqual(rec.fail.carries, undefined);
  assert.deepEqual(s.log.filter(e => e.kind === "monitor"), []);
});

test("a monitor bias of -10 C lets a short-term current run the conductor past T_max", () => {
  const s = run(0, [
    { t: h(16, 44), type: "fault", set: { pastCheck: true }, text: "" },
    { t: h(16, 45), type: "operator", set: { mode: "manual", birch: 450, cedar: 195 }, dispatch: true, text: "" },
    { t: h(17, 10), type: "fault", set: { monitor: -10, monitorLine: "7-8" }, text: "" },
    shortEvent(h(17, 15), "7-8", 1500)], h(17, 30));
  const rec = s.records[4].find(r => r.window === h(17, 15));
  assert.ok(rec.tStart > 90 && rec.tStart < 100, `${rec.tStart}`);
  assert.ok(rec.tStart * 100 + 27315 > Number(rec.rating.words[2]));
  const entry = s.log.find(e => e.kind === "short");
  assert.equal(entry.resultWords[0], 0n);
  const until = Number(entry.resultWords[2]);
  const passed = s.log.find(e => e.kind === "monitor" && e.line === 4 && e.t > h(17, 15));
  assert.ok(passed && passed.t <= until, `${passed?.t} ${until}`);
  assert.match(passed.theorem, /start.* of short_sound failed/);
  assert.deepEqual(shortFailures(rec, until), ["start"]);
});

test("the ramp test follows inRamp_iff: one mu for every bus", () => {
  const b1 = { lo: [300, 100, -330], hi: [320, 120, -320] };
  const b2 = { lo: [280, 120, -330], hi: [300, 140, -320] };
  assert.ok(inRamp(b1, b2, [310, 110, -325]));
  assert.ok(inRamp(b1, b2, [290, 130, -325]));
  assert.ok(inRamp(b1, b2, [300, 120, -325]));
  assert.ok(!inRamp(b1, b2, [318, 138, -325]));
  assert.ok(!inRamp(b1, b2, [275, 120, -325]));
  assert.ok(inRamp(b1, b1, [305, 105, -321]));
  assert.ok(!inRamp(b1, b1, [305, 105, -319]));
});

test("a second ramp in one window fails the box premise", () => {
  const base = run(0, [], h(3));
  const { birch, cedar } = base.out;
  const s = run(0, [
    { t: h(3) + 30, type: "operator", set: { mode: "manual", birch, cedar }, text: "" },
    { t: h(3, 2), type: "operator", set: { birch: birch - 20, cedar: cedar + 20 }, dispatch: true, text: "" },
    { t: h(3, 6), type: "operator", set: { birch: birch - 40, cedar: cedar + 40 }, dispatch: true, text: "" }], h(3, 15));
  const ramps = s.log.filter(e => e.call === "dispatch" && e.t >= h(3) && e.t < h(3, 15));
  assert.deepEqual(ramps.map(e => e.result), ["ramp between two accepted boxes", "ramp between two accepted boxes"]);
  const rec = s.records[4].find(r => r.window === h(3));
  assert.ok(rec.boxRamp > h(3, 2) && rec.boxRamp <= h(3, 3), `${rec.boxRamp}`);
  assert.deepEqual([rec.boxLeft.t, rec.boxLeft.reason], [h(3, 6), "a second ramp in the window"]);
  const next = run(0, [
    { t: h(3) + 30, type: "operator", set: { mode: "manual", birch, cedar }, text: "" },
    { t: h(3, 2), type: "operator", set: { birch: birch - 20, cedar: cedar + 20 }, dispatch: true, text: "" }], h(3, 15));
  const one = next.records[4].find(r => r.window === h(3));
  assert.ok(one.boxRamp > h(3, 2) && one.boxRamp <= h(3, 3), `${one.boxRamp}`);
  assert.equal(one.boxLeft, undefined);
  assert.equal(one.fail.box, undefined);
});

test("the dispatcher raises Alder and sheds load when no schedule passes", () => {
  const world = { knots: stationKnots(SCENARIOS[0]), seed: 738, calls: new Calls(null, GRID9), events: [], exact: false };
  const sim = new Simulation(world).advanceTo(DAY);
  const s = sim.s;
  assert.ok(s.log.some(e => e.kind === "check" && e.status === 0 && /Alder 2[1-5]0 MW/.test(e.inputs)));
  const changes = s.log.filter(e => e.call === "curtailment").map(e => ({ t: e.t, shed: Number(/: (\d+) %/.exec(e.inputs)[1]), up: /^Shed/.test(e.inputs) }));
  assert.ok(changes.length > 0);
  assert.ok(changes.every(c => c.shed <= 15));
  let level = 0;
  for (const c of changes) {
    if (!c.up) assert.equal(c.shed, level - 1);
    else assert.ok(c.shed > level);
    level = c.shed;
  }
  assert.equal(level, 0);
  assert.equal(s.shed, 0);
  const early = s.log.find(e => e.call === "curtailment" && /linearly over 60 s/.test(e.inputs));
  const to = Number(/: (\d+) %/.exec(early.inputs)[1]) / 100;
  const from = new Simulation(world).advanceTo(early.t - 10).s.shed;
  const half = new Simulation(world).advanceTo(early.t + 30);
  assert.deepEqual(half.plant().loads.map(x => x.toFixed(6)),
    loadsAt(early.t + 30, 1 - (from + to) / 2).map(x => x.toFixed(6)));
  assert.equal(new Simulation(world).advanceTo(early.t + 60).s.shed, to);
  const restore = s.log.find(e => e.call === "curtailment" && /^Restore/.test(e.inputs));
  const w = restore.t + 300;
  const value = Number(/: (\d+) %/.exec(restore.inputs)[1]);
  assert.equal(Math.round(new Simulation(world).advanceTo(w).s.shed * 100), value);
  assert.equal(Math.round(new Simulation(world).advanceTo(w - 10).s.shed * 100), value + 1);
});

test("a schedule that needs curtailment at once sheds it over the generators' ramp", () => {
  const s = run(0, [], h(12, 45));
  const plan = s.log.find(e => e.kind === "check" && e.t === h(12, 40) && e.inputs.startsWith("The same schedule"));
  assert.match(plan.inputs, /so it ramps now$/);
  assert.equal(plan.status, 0);
  const shed = s.log.find(e => e.call === "curtailment" && e.t === h(12, 40));
  assert.match(shed.inputs, /shed from 12:40:00, linearly over 60 s with the generators' ramp$/);
  const rec = s.records[4].find(r => r.window === h(12, 30));
  assert.ok(rec.boxRamp !== undefined && rec.boxLeft === undefined);
});
