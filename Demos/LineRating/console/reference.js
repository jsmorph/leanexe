// The programs `rateWith` and `shortWith` of Demos/LineRating/Program.lean, input layout version
// 3, `checkWith` of Demos/LineRating/NetworkProgram.lean, and `assessWith` of
// Demos/LineRating/AssessProgram.lean, restated over BigInt words with the programs' arithmetic:
// UInt64 operations wrap modulo 2^64, and the check's Int64 operations wrap to signed 64-bit
// values.  Each function returns the result tuple that the module's export returns, as BigInt
// words.  tests/linerating/console/reference.test.mjs compares them with `rate_words`,
// `short_words`, `check_words`, `assess_words`, and `attack` of tests/linerating/ieee738.py.

export const RATE_STATUS = ["accepted", "length", "version", "range", "order", "ambient", "hot",
  "noRating", "line"];
export const CHECK_STATUS = ["accepted", "length", "version", "range", "order", "overload"];
export const ASSESS_STATUS = ["accepted", "length", "version", "rating", "index", "saturated", "check"];

/** The profile table of the test lines, `line` of Demos/LineRating/Line.lean, layout version 3:
the header with the number of entries in word 8 and the number of lines in word 9, 182 entries of
wind speed, least attack angle, and cooling coefficient, and the azimuths of the six lines'
critical spans, 4–5, 4–6, 5–7, 6–9, 7–8, and 8–9, in tenths of a degree. */
export const LINE = [3n, 37315n, 93905n, 22512n, 23315n, 32315n, 900n, 13000000000n, 182n, 6n,
  0n, 0n, 13225606n,  30n, 0n, 13225606n,  50n, 0n, 13225606n,  50n, 100n, 13225606n,
  50n, 200n, 13474156n,  50n, 300n, 13700771n,  50n, 400n, 14631993n,  50n, 500n, 15312096n,
  50n, 600n, 15747354n,  50n, 700n, 16042071n,  50n, 800n, 16334185n,  50n, 900n, 16773358n,
  60n, 0n, 13225606n,  60n, 100n, 13303535n,  60n, 200n, 13601249n,  60n, 300n, 14534418n,
  60n, 400n, 15607879n,  60n, 500n, 16354159n,  60n, 600n, 16831771n,  60n, 700n, 17155165n,
  60n, 800n, 17475703n,  60n, 900n, 17957610n,  70n, 0n, 13225606n,  70n, 100n, 13419884n,
  70n, 200n, 13841514n,  70n, 300n, 15347024n,  70n, 400n, 16508316n,  70n, 500n, 17315658n,
  70n, 600n, 17832347n,  70n, 700n, 18182202n,  70n, 800n, 18528966n,  70n, 900n, 19050304n,
  80n, 0n, 13225606n,  80n, 100n, 13510255n,  80n, 200n, 14493756n,  80n, 300n, 16105554n,
  80n, 400n, 17348833n,  80n, 500n, 18213172n,  80n, 600n, 18766340n,  80n, 700n, 19140894n,
  80n, 800n, 19512140n,  80n, 900n, 20070283n,  90n, 0n, 13225606n,  90n, 100n, 13593787n,
  90n, 200n, 15107894n,  90n, 300n, 16819771n,  90n, 400n, 18140247n,  90n, 500n, 19058255n,
  90n, 600n, 19645769n,  90n, 700n, 20043580n,  90n, 800n, 20437877n,  90n, 900n, 21030676n,
  100n, 0n, 13257742n,  100n, 100n, 13683556n,  100n, 200n, 15692694n,  100n, 300n, 17499868n,
  100n, 400n, 18893853n,  100n, 500n, 19862965n,  100n, 600n, 20483186n,  100n, 700n, 20903142n,
  100n, 800n, 21319389n,  100n, 900n, 21945188n,  110n, 0n, 13337592n,  110n, 100n, 14103064n,
  110n, 200n, 16345361n,  110n, 300n, 18258893n,  110n, 400n, 19734918n,  110n, 500n, 20761064n,
  110n, 600n, 21417787n,  110n, 700n, 21862459n,  110n, 800n, 22303203n,  110n, 900n, 22965832n,
  120n, 0n, 13403003n,  120n, 100n, 14612213n,  120n, 200n, 16974683n,  120n, 300n, 18990768n,
  120n, 400n, 20545899n,  120n, 500n, 21627040n,  120n, 600n, 22318959n,  120n, 700n, 22787463n,
  120n, 800n, 23251827n,  120n, 900n, 23949970n,  130n, 0n, 13471914n,  130n, 100n, 15104648n,
  130n, 200n, 17583345n,  130n, 300n, 19698617n,  130n, 400n, 21330256n,  130n, 500n, 22464587n,
  130n, 600n, 23190546n,  130n, 700n, 23682099n,  130n, 800n, 24169310n,  130n, 900n, 24901799n,
  140n, 0n, 13535192n,  140n, 100n, 15582144n,  140n, 200n, 18173543n,  140n, 300n, 20384992n,
  140n, 400n, 22090819n,  140n, 500n, 23276726n,  140n, 600n, 24035693n,  140n, 700n, 24549596n,
  140n, 800n, 25058959n,  140n, 900n, 25824754n,  150n, 0n, 13599149n,  150n, 100n, 16046177n,
  150n, 200n, 18747100n,  150n, 300n, 21052014n,  150n, 400n, 22829938n,  150n, 500n, 24065966n,
  150n, 600n, 24857011n,  150n, 700n, 25392634n,  150n, 800n, 25923525n,  150n, 900n, 26721685n,
  160n, 0n, 13669215n,  160n, 100n, 16497988n,  160n, 200n, 19305551n,  160n, 300n, 21701470n,
  160n, 400n, 23549590n,  160n, 500n, 24834420n,  160n, 600n, 25656697n,  160n, 700n, 26213468n,
  160n, 800n, 26765320n,  160n, 900n, 27594993n,  170n, 0n, 13854291n,  170n, 100n, 16938636n,
  170n, 200n, 19850203n,  170n, 300n, 22334877n,  170n, 400n, 24251460n,  170n, 500n, 25583886n,
  170n, 600n, 26436624n,  170n, 700n, 27014020n,  170n, 800n, 27586315n,  170n, 900n, 28446723n,
  180n, 0n, 14177072n,  180n, 100n, 17369029n,  180n, 200n, 20382181n,  180n, 300n, 22953545n,
  180n, 400n, 24936997n,  180n, 500n, 26315911n,  180n, 600n, 27198401n,  180n, 700n, 27795942n,
  180n, 800n, 28388205n,  180n, 900n, 29278632n,  190n, 0n, 14492754n,  190n, 100n, 17789958n,
  190n, 200n, 20902460n,  190n, 300n, 23558608n,  190n, 400n, 25607459n,  190n, 500n, 27031839n,
  190n, 600n, 27943426n,  190n, 700n, 28560670n,  190n, 800n, 29172460n,  190n, 900n, 30092248n,
  200n, 0n, 14801857n,  200n, 100n, 18202113n,  200n, 200n, 21411894n,  200n, 300n, 24151058n,
  200n, 400n, 26263945n,  200n, 500n, 27732843n,  200n, 600n, 28672922n,  200n, 700n, 29309458n,
  200n, 800n, 29940369n,  200n, 900n, 30888904n,  300n, 0n, 17610905n,  300n, 100n, 21947675n,
  300n, 200n, 26041509n,  300n, 300n, 29535106n,  300n, 400n, 32229933n,  300n, 500n, 34103402n,
  300n, 600n, 35302402n,  300n, 700n, 36114254n,  300n, 800n, 36918935n,  300n, 900n, 38128719n,
  500n, 0n, 22276301n,  500n, 100n, 28168475n,  500n, 200n, 33730584n,  500n, 300n, 38477178n,
  500n, 400n, 42138519n,  500n, 500n, 44683917n,  500n, 600n, 46312945n,  500n, 700n, 47415972n,
  500n, 800n, 48509255n,  500n, 900n, 50152935n,
  1170n, 670n, 1640n, 130n, 770n, 1050n];

/** The grid table of the four-bus test network, `grid` of Demos/LineRating/NetworkGrid.lean. */
export const GRID4 = [1n, 5n, 3n,
  18446744073708926616n, 18446744073709301616n, 18446744073709426616n,
  375000n, 18446744073709301616n, 18446744073709426616n,
  125000n, 250000n, 18446744073709176616n,
  125000n, 250000n, 625000n,
  18446744073709301616n, 18446744073709051616n, 18446744073709301616n];

/** The WSCC grid's conversion rule, `wsccRule` of Demos/LineRating/AssessRule.lean: the layout
version 1, the factor in mW per A, the margin in kW, and the limits in kW of the transformers 1–4,
2–7, and 3–9, the grid's lines 6, 7, and 8. */
export const RULE = [1n, 215718267n, 68n, 261182n, 451182n, 332432n];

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
const DIR_BOUND = 3600n;

function rangeOk(xs) {
  return word(xs, 1) < TIME_BOUND && word(xs, 2) <= TEMP_BOUND && word(xs, 3) <= TEMP_BOUND &&
    word(xs, 4) <= TEMP_BOUND && word(xs, 5) <= TEMP_BOUND && word(xs, 6) <= IRR_BOUND &&
    word(xs, 7) < DIR_BOUND && word(xs, 8) <= DIR_BOUND;
}

function ambientOk(line, xs) {
  return word(line, 4) <= word(xs, 3) && word(xs, 4) <= word(line, 5);
}

/** The azimuth of the critical span of the line that input word 9 names. */
const lineAzimuth = (line, xs) => word(line, 10n + 3n * word(line, 8) + word(xs, 9));

/** The least attack angle, in tenths of a degree, of the direction interval of `xs` against the
axis of the critical span of the line that word 9 names. */
export function attack(line, xs) {
  const d = u64(lineAzimuth(line, xs) + 3600n - word(xs, 7)) % 1800n;
  return d <= word(xs, 8) ? 0n : min(1800n - d, d - word(xs, 8));
}

/** The largest coefficient of the entries whose speed is at most `v` and whose angle is at most
`phi`, or 0. */
export function coolCoeff(line, v, phi) {
  let h = 0n;
  for (let j = 0n; j < word(line, 8); j++) {
    if (word(line, 10n + 3n * j) <= v && word(line, 11n + 3n * j) <= phi) h = max(h, word(line, 12n + 3n * j));
  }
  return h;
}

const heatOut = (line, xs) =>
  u64(coolCoeff(line, word(xs, 5), attack(line, xs)) * u64(word(line, 1) - word(xs, 4)));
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
  if (xs.length !== 10) return [1n, 0n, 0n];
  if (word(xs, 0) !== 3n) return [2n, 0n, 0n];
  if (!rangeOk(xs)) return [3n, 0n, 0n];
  if (!(word(xs, 9) < word(line, 9))) return [8n, 0n, 0n];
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
  if (xs.length !== 11) return [1n, 0n, 0n];
  if (word(xs, 0) !== 3n) return [2n, 0n, 0n];
  if (!(rangeOk(xs) && word(xs, 10) < CURRENT_BOUND)) return [3n, 0n, 0n];
  if (!(word(xs, 9) < word(line, 9))) return [8n, 0n, 0n];
  if (!(word(xs, 3) <= word(xs, 4))) return [4n, 0n, 0n];
  if (!ambientOk(line, xs)) return [5n, 0n, 0n];
  if (!(word(xs, 2) <= word(line, 1))) return [6n, 0n, 0n];
  const d = duration(line, xs, word(xs, 10));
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

/** The power in kW of a rating of `r` A at the rule's factor, rounded down. */
const ratedPower = (rule, r) => u64(r * word(rule, 1)) / 1000000n;

/** The limit in kW of a rating of `r` A: its power less the rule's margin, or 0 below the margin. */
const convertLimit = (rule, r) => (ratedPower(rule, r) < word(rule, 2) ? 0n : ratedPower(rule, r) - word(rule, 2));

/** `assessWith line grid rule xs`: the status and a line, each line's rating status, rating,
expiry, and limit, and the network check's status and line, 28 words.  A line's fault is a
rejected rating, status `rating`, an input that names another line, `index`, or a power below the
margin, `saturated`, and the status names the least line with a fault, or else the check's result. */
export function assessWith(line, grid, rule, xs) {
  const reject = s => [s, 0n, ...Array(6).fill([s, 0n, 0n, 0n]).flat(), s, 0n];
  if (xs.length !== 77) return reject(1n);
  if (word(xs, 0) !== 1n) return reject(2n);
  const named = l => word(xs, 10 + 10 * l) === BigInt(l);
  const lines = [0, 1, 2, 3, 4, 5].map(l => {
    const [status, rating, expiry] = rateWith(line, xs.slice(1 + 10 * l, 11 + 10 * l));
    return [status, rating, expiry, named(l) ? convertLimit(rule, rating) : 0n];
  });
  const check = checkWith(grid, [1n, ...xs.slice(61, 77), ...lines.map(r => r[3]),
    word(rule, 3), word(rule, 4), word(rule, 5)]);
  let head = check[0] === 0n ? [0n, 0n] : [6n, check[1]];
  for (let l = 5; l >= 0; l--) {
    const [status, rating] = lines[l];
    if (status !== 0n) head = [3n, BigInt(l)];
    else if (!named(l)) head = [4n, BigInt(l)];
    else if (ratedPower(rule, rating) < word(rule, 2)) head = [5n, BigInt(l)];
  }
  return [...head, ...lines.flat(), ...check];
}
