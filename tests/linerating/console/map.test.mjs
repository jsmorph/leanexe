// Tests of the console's map and one-line diagram, Demos/LineRating/console/map.js: the one-line
// diagram connects each branch of the grid table between its two buses and places the generators
// and loads at their sites' buses, and both views colour and label each line the same way.
//
//   node --test tests/linerating/console/map.test.mjs

import assert from "node:assert/strict";
import test from "node:test";
import { COLOURS, mapSvg, ONE_LINE, oneLinePath, oneLineSvg } from "../../../Demos/LineRating/console/map.js";
import { BRANCHES, LINES, SITES } from "../../../Demos/LineRating/console/network.js";

const model = {
  lines: [
    { current: 400, rating: 800, temp: 60, hot: false, open: false },
    { current: 680, rating: 800, temp: 70, hot: false, open: false },
    { current: 790, rating: 800, temp: 80, hot: false, open: false },
    { current: 900, rating: 800, temp: 101.5, hot: true, open: false },
    { current: 535, rating: 836, temp: 60.4, hot: false, open: false },
    { current: 0, rating: null, temp: 40, hot: false, open: true },
  ],
  selected: 4,
  sites: {
    alder: [["Alder GS", " · buses 1, 4 · slack"], "267 MW · T1 267/250 MVA"],
    birch: [["Birch GS", " · buses 2, 7"], "280 MW", "T2 280/450 MVA"],
    cedar: [["Cedar GS", " · 3, 9"], "298 MW", "T3 298/325 MVA"],
    elm: [["Elm Grove", " · bus 5"], "load 330 MW"],
    fairview: [["Fairview", " · bus 6"], "load 240 MW"],
    hollis: [["Hollis", " · bus 8"], "load 275 MW"],
  },
  stations: [{ ambient: 36, wind: 1, from: 240 }, { ambient: 37, wind: 1.6, from: 250 }, { ambient: 37, wind: 1.2, from: 245 }],
  transformers: { T1: "T1 267/250 MVA", T2: "T2 280/450 MVA", T3: "T3 298/325 MVA" },
  description: "Map of the WSCC 9-bus network.",
  wind: true, sensors: true, static: false,
};

test("the one-line diagram connects each branch between its buses", () => {
  for (const bus of [1, 2, 3, 4, 5, 6, 7, 8, 9]) assert.ok(ONE_LINE.buses[bus], `bus ${bus}`);
  for (const b of BRANCHES) {
    const [start, end] = oneLinePath(b);
    assert.deepEqual(start, [ONE_LINE.buses[b.from].x, ONE_LINE.buses[b.from].y], b.id);
    assert.deepEqual(end, [ONE_LINE.buses[b.to].x, ONE_LINE.buses[b.to].y], b.id);
  }
  for (const s of SITES) {
    const placed = s.kind === "generator" ? ONE_LINE.generators[s.buses[0]] : ONE_LINE.loads[s.buses[0]];
    assert.equal(placed?.site, s.id, s.name);
  }
});

test("the one-line diagram draws the buses, transformers, sites, and lines", () => {
  const svg = oneLineSvg(model);
  for (const bus of [1, 2, 3, 4, 5, 6, 7, 8, 9]) assert.ok(svg.includes(`>Bus ${bus}<`), `bus ${bus}`);
  for (const t of Object.values(model.transformers)) assert.ok(svg.includes(t), t);
  for (const s of SITES) assert.ok(svg.includes(s.name), s.name);
  for (let l = 0; l < LINES.length; l++) assert.ok(svg.includes(`data-line="${l}"`), LINES[l].id);
  assert.ok(svg.includes("7-8 Birch–Hollis · selected"));
  assert.ok(svg.startsWith('<svg viewBox="0 0 820 560" role="img" aria-label="One-line diagram of'));
});

const strokes = svg => Object.fromEntries([...svg.matchAll(/stroke="(#[0-9a-f]{6})" stroke-width="\d"[^>]*data-stroke="(\d)"/g)]
  .map(([, colour, l]) => [l, colour]));
const labels = svg => [...svg.matchAll(/class="map-label mono">([^<]*)</g)].map(m => m[1]);

test("the map and the one-line diagram colour and label each line the same way", () => {
  const map = mapSvg(model);
  const one = oneLineSvg(model);
  assert.deepEqual(strokes(map), strokes(one));
  assert.deepEqual(strokes(one), { 0: COLOURS.low, 1: COLOURS.high, 2: COLOURS.over, 3: COLOURS.over,
    4: COLOURS.low, 5: COLOURS.over });
  assert.deepEqual(labels(map), labels(one));
  assert.ok(labels(one).includes("4-5 · 400 / 800 A · 50 %"));
  assert.ok(labels(one).includes("8-9 · 0 / no rating A"));
  assert.equal((one.match(/stroke="#f4c7c7" stroke-width="16"/g) ?? []).length, 1);
});
