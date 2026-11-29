// The programs `rateWith` and `shortWith` of Demos/LineRating/Program.lean and `checkWith` of
// Demos/LineRating/NetworkProgram.lean, restated over BigInt words with the programs' arithmetic:
// UInt64 operations wrap modulo 2^64, and the check's Int64 operations wrap to signed 64-bit
// values.  Each function returns the result tuple that the module's export returns, as BigInt
// words.  tests/linerating/console/reference.test.mjs compares them with `rate_words`,
// `short_words`, and `check_words` of tests/linerating/ieee738.py.

export const RATE_STATUS = ["accepted", "length", "version", "range", "order", "ambient", "hot",
  "noRating"];
export const CHECK_STATUS = ["accepted", "length", "version", "range", "order", "overload"];

/** The profile table of the test line, `line` of Demos/LineRating/Line.lean. */
export const LINE = [1n, 37315n, 93905n, 22512n, 23315n, 32315n, 900n, 13000000000n, 8n,
  0n, 13225606n, 30n, 13225606n, 61n, 13225606n, 100n, 13257742n,
  150n, 13599149n, 200n, 14801857n, 300n, 17610905n, 500n, 22276301n];

/** The grid table of the four-bus test network, `grid` of Demos/LineRating/NetworkGrid.lean. */
export const GRID4 = [1n, 5n, 3n,
  18446744073708926616n, 18446744073709301616n, 18446744073709426616n,
  375000n, 18446744073709301616n, 18446744073709426616n,
  125000n, 250000n, 18446744073709176616n,
  125000n, 250000n, 625000n,
  18446744073709301616n, 18446744073709051616n, 18446744073709301616n];

const u64 = x => BigInt.asUintN(64, x);
const i64 = x => BigInt.asIntN(64, x);
const max = (a, b) => (a > b ? a : b);
const min = (a, b) => (a < b ? a : b);

/** `xs[i]!`: the word at index `i`, or 0 outside the array. */
const word = (xs, i) => xs[Number(i)] ?? 0n;

const TIME_BOUND = 1n << 40n;
const TEMP_BOUND = 1n << 16n;
const IRR_BOUND = 1n << 11n;
const CURRENT_BOUND = 1n << 14n;
const BOX_BOUND = 1n << 24n;

function rangeOk(xs) {
  return word(xs, 1) < TIME_BOUND && word(xs, 2) <= TEMP_BOUND && word(xs, 3) <= TEMP_BOUND &&
    word(xs, 4) <= TEMP_BOUND && word(xs, 5) <= TEMP_BOUND && word(xs, 6) <= IRR_BOUND;
}

function ambientOk(line, xs) {
  return word(line, 4) <= word(xs, 3) && word(xs, 4) <= word(line, 5);
}

/** The largest coefficient of the entries whose speed is at most `v`, or 0. */
export function coolCoeff(line, v) {
  let h = 0n;
  for (let j = 0n; j < word(line, 8); j++) {
    if (word(line, 9n + 2n * j) <= v) h = max(h, word(line, 10n + 2n * j));
  }
  return h;
}

const heatOut = (line, xs) => u64(coolCoeff(line, word(xs, 5)) * u64(word(line, 1) - word(xs, 4)));
const solarIn = (line, xs) => u64(1000n * word(line, 3) * word(xs, 6));
const passes = (line, solar, out, i) => u64(i * i * word(line, 2) + solar) < out;

function search(line, solar, out) {
  let lo = 0n;
  let hi = CURRENT_BOUND;
  for (let n = 0; n < 14; n++) {
    const mid = (lo + hi) / 2n;
    if (passes(line, solar, out, mid)) lo = mid;
    else hi = mid;
  }
  return lo;
}

/** `rateWith line xs`: status, rating in A, and expiry in s. */
export function rateWith(line, xs) {
  if (xs.length !== 7) return [1n, 0n, 0n];
  if (word(xs, 0) !== 1n) return [2n, 0n, 0n];
  if (!rangeOk(xs)) return [3n, 0n, 0n];
  if (!(word(xs, 3) <= word(xs, 4))) return [4n, 0n, 0n];
  if (!ambientOk(line, xs)) return [5n, 0n, 0n];
  if (!(word(xs, 2) <= word(line, 1))) return [6n, 0n, 0n];
  const solar = solarIn(line, xs);
  const out = heatOut(line, xs);
  if (!passes(line, solar, out, 0n)) return [7n, 0n, 0n];
  return [0n, search(line, solar, out), u64(word(xs, 1) + word(line, 6))];
}

function duration(line, xs, i) {
  const heat = u64(i * i * word(line, 2) + solarIn(line, xs));
  const budget = u64(word(line, 7) * u64(word(line, 1) - max(word(xs, 2), word(xs, 4))));
  if (budget === 0n) return 0n;
  if (heat === 0n) return word(line, 6);
  return min(word(line, 6), (budget - 1n) / heat);
}

/** `shortWith line xs`: status, duration in s, and end in s. */
export function shortWith(line, xs) {
  if (xs.length !== 8) return [1n, 0n, 0n];
  if (word(xs, 0) !== 1n) return [2n, 0n, 0n];
  if (!(rangeOk(xs) && word(xs, 7) < CURRENT_BOUND)) return [3n, 0n, 0n];
  if (!(word(xs, 3) <= word(xs, 4))) return [4n, 0n, 0n];
  if (!ambientOk(line, xs)) return [5n, 0n, 0n];
  if (!(word(xs, 2) <= word(line, 1))) return [6n, 0n, 0n];
  const d = duration(line, xs, word(xs, 7));
  return [0n, d, u64(word(xs, 1) + d)];
}

const injLow = (xs, k) => i64(word(xs, 1n + 2n * k));
const injHigh = (xs, k) => i64(word(xs, 2n + 2n * k));
const limitOf = (grid, xs, l) => word(xs, 1n + 2n * word(grid, 2) + l);
const ptdf = (grid, l, k) => i64(word(grid, 3n + l * word(grid, 2) + k));

function lineOk(grid, xs, l) {
  let lo = 0n;
  let hi = 0n;
  for (let k = 0n; k < word(grid, 2); k++) {
    const a = i64(ptdf(grid, l, k) * injLow(xs, k));
    const b = i64(ptdf(grid, l, k) * injHigh(xs, k));
    lo = i64(lo + min(a, b));
    hi = i64(hi + max(a, b));
  }
  const lim = i64(i64(limitOf(grid, xs, l)) * 1000000n);
  return i64(-lim) <= lo && hi <= lim;
}

/** `checkWith grid xs`: status and the least overloaded line. */
export function checkWith(grid, xs) {
  const lines = word(grid, 1);
  const buses = word(grid, 2);
  if (BigInt(xs.length) !== u64(1n + 2n * buses + lines)) return [1n, 0n];
  if (word(xs, 0) !== 1n) return [2n, 0n];
  let ok = true;
  for (let k = 0n; k < buses; k++) {
    ok = ok && -BOX_BOUND <= injLow(xs, k) && injHigh(xs, k) <= BOX_BOUND;
  }
  for (let l = 0n; l < lines; l++) ok = ok && limitOf(grid, xs, l) <= BOX_BOUND;
  if (!ok) return [3n, 0n];
  for (let k = 0n; k < buses; k++) {
    if (!(injLow(xs, k) <= injHigh(xs, k))) return [4n, 0n];
  }
  for (let l = 0n; l < lines; l++) {
    if (!lineOk(grid, xs, l)) return [5n, l];
  }
  return [0n, 0n];
}
