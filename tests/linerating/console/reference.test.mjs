// Compares the console's reference model, Demos/LineRating/console/reference.js, with the Python
// mirror tests/linerating/ieee738.py on the inputs of `tests/linerating/linerating.py cases
// --random 500`, which tests/linerating/console/cases.py prints with the mirror's results, and
// on the presets of the console's design.
//
//   node --test tests/linerating/console/reference.test.mjs

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import path from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";
import { checkWith, GRID4, LINE, rateWith, shortWith } from "../../../Demos/LineRating/console/reference.js";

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
});

for (const [name, program, table] of [["rate", rateWith, LINE], ["short", shortWith, LINE],
                                      ["check", checkWith, GRID4]]) {
  test(`${name} agrees with the mirror on every case of linerating.py cases`, () => {
    const differences = [];
    for (const [words, want] of data[name]) {
      const got = program(table, big(words));
      if (got.join(",") !== want.join(",")) differences.push(`${words}: ${got} against ${want}`);
    }
    assert.ok(data[name].length > 500, `${data[name].length} cases`);
    assert.deepEqual(differences, []);
  });
}

test("the presets of the design give the design's results", () => {
  const base = [1n, 0n, 33315n, 30815n, 31315n, 61n, 1000n];
  const rate = ws => rateWith(LINE, ws);
  assert.deepEqual(rate(base), [0n, 778n, 900n]);
  assert.equal(rate([1n, 0n, 33315n, 31315n, 30815n, 61n, 1000n])[0], 4n);
  assert.equal(rate([1n, 0n, 33315n, 30815n, 32815n, 61n, 1000n])[0], 5n);
  assert.equal(rate([1n, 0n, 37415n, 30815n, 31315n, 61n, 1000n])[0], 6n);
  assert.equal(rate([2n, ...base.slice(1)])[0], 2n);
  assert.equal(rate(base.slice(0, 6))[0], 1n);
  assert.equal(rate([1n, 0n, 2n ** 64n - 1n, 30815n, 31315n, 61n, 1000n])[0], 3n);
  assert.equal(rate([1n, 2n ** 40n, 33315n, 30815n, 31315n, 61n, 1000n])[0], 3n);
  assert.equal(shortWith(LINE, [...base, 16384n])[0], 3n);
  assert.deepEqual(shortWith(LINE, [1n, 0n, 37315n, 30815n, 31315n, 61n, 1000n, 1300n]),
    [0n, 0n, 0n]);
});
