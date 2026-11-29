// Random inputs for the exports `rate`, `short`, `check`, `checkWscc`, and `assess`, input layout
// version 3 for `rate` and `short`, and their comparison with the reference model.  An input
// either has a length drawn from the lengths near the export's and words drawn from the full
// range, small values, values near the bounds of the programs' range checks, and values near 2^64,
// or is a valid input in which, with probability 1/2, one word takes such a value, so that
// accepted results also occur.

import { generator } from "./random.js";

const BOUNDS = [1800n, 3600n, 1n << 11n, 1n << 14n, 1n << 16n, 1n << 24n, 1n << 40n, 1n << 63n];
const WORD = 1n << 64n;

function anyWord(rng) {
  switch (rng.int(0, 3)) {
    case 0: return rng.u64();
    case 1: return BigInt(rng.int(0, 100));
    case 2: return BigInt.asUintN(64, rng.pick(BOUNDS) * BigInt(rng.pick([1, -1])) +
      BigInt(rng.int(-2, 2)));
    default: return WORD - 1n - BigInt(rng.int(0, 100));
  }
}

function validRate(rng) {
  const a = rng.int(22000, 34000);
  const b = rng.int(22000, 34000);
  return [3n, BigInt(rng.int(0, 2 ** 30)), BigInt(rng.int(22000, 38000)), BigInt(Math.min(a, b)),
    BigInt(Math.max(a, b)), BigInt(rng.int(0, 700)), BigInt(rng.int(0, 2048)),
    BigInt(rng.int(0, 3599)), BigInt(rng.pick([0, rng.int(0, 900), rng.int(0, 3600), 3600])),
    BigInt(rng.pick([0, 1, 2, 3, 4, 5, 5, 6]))];
}

function validCheck(rng) {
  const words = [1n];
  for (let k = 0; k < 3; k++) {
    const a = rng.int(-700000, 700000);
    const b = rng.int(-700000, 700000);
    words.push(BigInt.asUintN(64, BigInt(Math.min(a, b))), BigInt.asUintN(64, BigInt(Math.max(a, b))));
  }
  for (let l = 0; l < 5; l++) words.push(BigInt(rng.int(0, 1000000)));
  return words;
}

function validWscc(rng) {
  const words = [1n];
  for (let k = 0; k < 8; k++) {
    const a = rng.int(-200000, 200000);
    const b = rng.int(-200000, 200000);
    words.push(BigInt.asUintN(64, BigInt(Math.min(a, b))), BigInt.asUintN(64, BigInt(Math.max(a, b))));
  }
  for (let l = 0; l < 9; l++) words.push(BigInt(rng.int(0, 3000000)));
  return words;
}

/** The injections in MW at the buses 2 to 9 of the console's design dispatch at the peak. */
const DISPATCH = [370, 275, 0, -330, -240, 0, -275, 0];

/** An input of `assess`: six rating inputs, each naming its line with probability 0.98, in the
ranges of `assess_cases` of tests/linerating/linerating.py, and a box near the design's dispatch
at a load level from 50 % to 100 %. */
function validAssess(rng) {
  const words = [1n];
  for (let l = 0; l < 6; l++) {
    const a = rng.int(26000, 32400);
    words.push(3n, BigInt(rng.int(0, 2 ** 30)), BigInt(rng.int(28000, 37320)), BigInt(a),
      BigInt(a + rng.int(0, 500)), BigInt(rng.int(0, 600)), BigInt(rng.int(0, 1200)),
      BigInt(rng.int(0, 3599)), BigInt(rng.int(0, 3600)), BigInt(rng.float() < 0.98 ? l : rng.int(0, 7)));
  }
  const level = 0.5 + 0.5 * rng.float();
  for (const p of DISPATCH) {
    const lo = Math.round(p * 1000 * level) + rng.int(-30000, 20000);
    words.push(BigInt.asUintN(64, BigInt(lo)), BigInt.asUintN(64, BigInt(lo + rng.int(0, 20000))));
  }
  return words;
}

const VALID = {
  rate: validRate,
  short: rng => [...validRate(rng), BigInt(rng.int(0, 16383))],
  check: validCheck,
  checkWscc: validWscc,
  assess: validAssess,
};

const LENGTHS = { rate: [0, 1, 9, 10, 11], short: [0, 1, 10, 11, 12], check: [0, 1, 11, 12, 13],
  checkWscc: [0, 1, 25, 26, 27], assess: [0, 1, 76, 77, 78] };

/** `n` random inputs of the export `name` from the seed `seed`. */
export function inputs(name, n, seed) {
  const rng = generator(seed);
  const out = [];
  for (let i = 0; i < n; i++) {
    if (rng.float() < 0.5) {
      const words = Array.from({ length: rng.pick(LENGTHS[name]) }, () => anyWord(rng));
      if (words.length > 0 && rng.float() < 0.5) words[0] = 1n;
      out.push(words);
    } else {
      const words = VALID[name](rng);
      if (rng.float() < 0.5) words[rng.int(0, words.length - 1)] = anyWord(rng);
      out.push(words);
    }
  }
  return out;
}

/** Calls `call` and `reference` on each input and counts the statuses, the traps, and the
differences; `call` throws on a trap. */
export function compare(inputs, call, reference) {
  const statuses = new Map();
  const differences = [];
  const traps = [];
  for (const words of inputs) {
    let got;
    try {
      got = call(words);
    } catch (e) {
      traps.push({ words, error: e.message });
      continue;
    }
    const want = reference(words);
    statuses.set(got[0], (statuses.get(got[0]) ?? 0) + 1);
    if (got.join(",") !== want.join(",")) differences.push({ words, got, want });
  }
  return { statuses, differences, traps };
}
