// Compares the console's reference model, Demos/LineRating/console/reference.js, with the Python
// mirror tests/linerating/ieee738.py on the inputs of `tests/linerating/linerating.py cases
// --random 500`, which tests/linerating/console/cases.py prints with the mirror's results, and
// on the presets of the console's design.  The WSCC table is the page's, which
// Demos/LineRating/console/network.js computes from the reactances, and the conversion rule is the
// reference model's copy of the module's.
//
//   node --test tests/linerating/console/reference.test.mjs

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import path from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";
import { GRID9 } from "../../../Demos/LineRating/console/network.js";
import { assessWith, attack, checkWith, GRID4, LINE, rateWith, RULE, shortWith } from "../../../Demos/LineRating/console/reference.js";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../../..");

function mirror() {
  const out = spawnSync("uv", ["run", "tests/linerating/console/cases.py", "--random", "500"],
    { cwd: root, encoding: "utf8", maxBuffer: 1 << 26 });
  if (out.error) throw out.error;
  if (out.status !== 0) throw Error(`cases.py exited with ${out.status}: ${out.stderr}`);
  return JSON.parse(out.stdout);
}

const big = ws => ws.map(BigInt);
const data = mirror();

test("the tables equal the mirror's", () => {
  assert.deepEqual(LINE, big(data.line));
  assert.deepEqual(GRID4, big(data.grid));
  assert.deepEqual(GRID9, big(data.wscc));
  assert.deepEqual(RULE, big(data.rule));
});

test("the least attack angle agrees with the mirror", () => {
  const differences = data.attack.filter(([a, s, w, want]) =>
    attack([0n, 0n, 0n, 0n, 0n, 0n, 0n, 0n, 0n, 1n, BigInt(a)], [0n, 0n, 0n, 0n, 0n, 0n, 0n, BigInt(s), BigInt(w), 0n]) !== BigInt(want));
  assert.ok(data.attack.length > 1000);
  assert.deepEqual(differences, []);
});

const PROGRAMS = {
  rate: ws => rateWith(LINE, ws),
  short: ws => shortWith(LINE, ws),
  check: ws => checkWith(GRID4, ws),
  checkWscc: ws => checkWith(GRID9, ws),
  assess: ws => assessWith(LINE, GRID9, RULE, ws),
};

for (const [name, program] of Object.entries(PROGRAMS)) {
  test(`${name} agrees with the mirror on every case of linerating.py cases`, () => {
    const differences = [];
    for (const [words, want] of data[name]) {
      const got = program(big(words));
      if (got.join(",") !== want.join(",")) differences.push(`${words}: ${got} against ${want}`);
    }
    assert.ok(data[name].length > 500, `${data[name].length} cases`);
    assert.deepEqual(differences, []);
  });
}

test("the presets of the design give the design's results", () => {
  const ws = text => text.split(",").map(BigInt);
  const base = "3,0,33315,30815,31315,61,1000,0,3600,4";
  const rate = text => rateWith(LINE, ws(text));
  assert.deepEqual(rate(base), [0n, 778n, 900n]);
  assert.equal(rate("3,0,33315,31315,30815,61,1000,0,3600,4")[0], 4n);
  assert.equal(rate("3,0,33315,30815,32815,61,1000,0,3600,4")[0], 5n);
  assert.equal(rate("3,0,37415,30815,31315,61,1000,0,3600,4")[0], 6n);
  assert.equal(rate("2,0,33315,30815,31315,61,1000,0,3600,4")[0], 2n);
  assert.equal(rate("3,0,33315,30815,31315,61,1000,0,3600")[0], 1n);
  assert.equal(rate("3,0,18446744073709551615,30815,31315,61,1000,0,3600,4")[0], 3n);
  assert.equal(rate("3,1099511627776,33315,30815,31315,61,1000,0,3600,4")[0], 3n);
  assert.equal(rate("3,0,33315,30815,31315,61,1000,3600,0,4")[0], 3n);
  assert.equal(rate("3,0,33315,30815,31315,61,1000,0,3601,4")[0], 3n);
  assert.deepEqual(rate("3,60300,34315,30875,31055,60,709,3110,500,4"), [0n, 959n, 61200n]);
  assert.deepEqual(rate("3,60300,34315,30875,31055,60,709,2210,500,4"), [0n, 843n, 61200n]);
  assert.equal(rate("3,60300,34315,30875,31055,60,709,3110,500,6")[0], 8n);
  assert.deepEqual(rate("3,60300,34315,30875,31055,60,709,3110,500,1"), [0n, 975n, 61200n]);
  assert.equal(shortWith(LINE, ws(`${base},16384`))[0], 3n);
  assert.deepEqual(shortWith(LINE, ws("3,0,37315,30815,31315,61,1000,0,3600,4,1300")), [0n, 0n, 0n]);
});
