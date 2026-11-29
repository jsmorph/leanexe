// Compares the module build/verified/linerating.wasm, called through the console's host
// Demos/LineRating/console/host.js, with the reference model Demos/LineRating/console/reference.js
// on the inputs of `tests/linerating/linerating.py cases --random 500` and on 20,000 inputs of the
// console's fuzzing for each export, `checkWscc` and `assess` under the page's WSCC table and
// `assess` under the reference model's copy of the rule, whose transformer limits a test compares
// with the module's at each limit.  LINERATING_WASM names another module file.
//
//   node --test tests/linerating/console/module.test.mjs

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, readFileSync } from "node:fs";
import path from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";
import { compare, inputs } from "../../../Demos/LineRating/console/fuzz.js";
import { ModuleHost, WSCC_EXPORT } from "../../../Demos/LineRating/console/host.js";
import { GRID9 } from "../../../Demos/LineRating/console/network.js";
import { assessWith, checkWith, GRID4, LINE, rateWith, RULE, shortWith } from "../../../Demos/LineRating/console/reference.js";

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "../../..");
const file = process.env.LINERATING_WASM ?? path.join(root, "build/verified/linerating.wasm");
if (!existsSync(file)) throw Error(`${file} is missing: copy or emit the module first`);
const bytes = new Uint8Array(readFileSync(file));
const host = await ModuleHost.fromBytes(bytes, file);

const REFERENCE = {
  rate: ws => rateWith(LINE, ws),
  short: ws => shortWith(LINE, ws),
  check: ws => checkWith(GRID4, ws),
  [WSCC_EXPORT]: ws => checkWith(GRID9, ws),
  assess: ws => assessWith(LINE, GRID9, RULE, ws),
};

function cases() {
  const out = spawnSync("uv", ["run", "tests/linerating/console/cases.py", "--random", "500"],
    { cwd: root, encoding: "utf8", maxBuffer: 1 << 26 });
  if (out.error) throw out.error;
  if (out.status !== 0) throw Error(`cases.py exited with ${out.status}: ${out.stderr}`);
  return JSON.parse(out.stdout);
}

test("the host's SHA-256 equals node:crypto's", () => {
  assert.equal(host.info.sha256, createHash("sha256").update(bytes).digest("hex"));
});

test("the module has the exports of c3a857277 and the input layout of version 3", () => {
  for (const name of ["alloc", "release", "rate", "short", "check", WSCC_EXPORT, "assess"]) assert.ok(host.has(name), name);
  assert.equal(host.rateLayout, 3);
});

const data = cases();
for (const name of ["rate", "short", "check", WSCC_EXPORT, "assess"]) {
  test(`${name}: the module agrees with the reference model on linerating.py cases`, () => {
    const result = compare(data[name].map(([ws]) => ws.map(BigInt)), ws => host.call(name, ws),
      REFERENCE[name]);
    assert.deepEqual(result.traps, []);
    assert.deepEqual(result.differences, []);
  });

  test(`${name}: the module agrees with the reference model on 20,000 fuzzed inputs`, () => {
    const result = compare(inputs(name, 20000, 738), ws => host.call(name, ws), REFERENCE[name]);
    assert.deepEqual(result.traps, []);
    assert.deepEqual(result.differences, []);
    assert.ok((result.statuses.get(0n) ?? 0) > 400, "accepted results");
  });
}

test("the module's transformer limits are those of the reference model's rule", () => {
  const cold = [3n, 0n, 29315n, 27315n, 27815n, 300n, 300n, 0n, 3600n];
  const lines = [0, 1, 2, 3, 4, 5].flatMap(l => [...cold, BigInt(l)]);
  const transfers = [[[4, -1]], [[2, 1], [7, -1]], [[3, 1], [9, -1]]];
  transfers.forEach((transfer, i) => {
    const limit = RULE[3 + i];
    for (const [kw, status] of [[limit, 0n], [limit + 1n, 6n]]) {
      const box = Array(16).fill(0n);
      for (const [bus, sign] of transfer) box[2 * (bus - 2)] = box[2 * (bus - 2) + 1] = BigInt.asUintN(64, kw * BigInt(sign));
      const got = host.call("assess", [1n, ...lines, ...box]);
      assert.deepEqual([got[0], got[1]], status === 0n ? [0n, 0n] : [6n, BigInt(6 + i)], `${i} ${kw}`);
      assert.deepEqual(got, REFERENCE.assess([1n, ...lines, ...box]));
    }
  });
});

test("the host releases every block it allocates", () => {
  assert.equal(host.x.allocCount.value, host.x.freeCount.value);
  assert.ok(host.x.allocCount.value > 80000n);
});
