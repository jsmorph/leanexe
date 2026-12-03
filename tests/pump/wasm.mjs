// Check that the emitted kernel supplies narrow, accepted bounds on the actual demo replays.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const { instance } = await WebAssembly.instantiate(readFileSync(process.argv[2]));
const { alloc, memory, posterior } = instance.exports;
const ptr = alloc(72n);
const view = new DataView(memory.buffer);
view.setBigUint64(Number(ptr), 8n, true);

function bounds(histogram) {
  histogram.forEach((count, index) => {
    view.setBigInt64(Number(ptr) + 8 * (index + 1), BigInt(count), true);
  });
  const [status, lo, hi] = posterior(ptr);
  assert.equal(status, 0n);
  assert.ok(Number.isFinite(lo) && Number.isFinite(hi) && lo <= hi);
  return [lo, hi];
}

// Return the endpoint in units of the least subnormal. These examples are nonnegative.
function scaledValue(x) {
  const bits = new DataView(new ArrayBuffer(8));
  bits.setFloat64(0, x);
  const word = bits.getBigUint64(0);
  const exponent = Number((word >> 52n) & 2047n);
  const fraction = word & ((1n << 52n) - 1n);
  assert.equal(word >> 63n, 0n);
  return exponent ? ((1n << 52n) + fraction) << BigInt(exponent - 1) : fraction;
}

function check(histogram, n, d, digits) {
  const [lo, hi] = bounds(histogram).map(scaledValue);
  const target = n << 1074n;
  assert.ok(lo * d <= target && target <= hi * d);
  const rounded = x => Number((10000n * x + (1n << 1073n)) >> 1074n);
  if (digits === null) assert.ok(rounded(lo) < rounded(hi));
  else assert.deepEqual([rounded(lo), rounded(hi)], [digits, digits]);
}

check([0, 0, 0, 0, 0, 0, 0, 0], 1n, 10n, 1000);
check([0, 0, 0, 0, 1, 0, 0, 0], 2n, 11n, 1818);
check([0, 0, 0, 0, 1, 0, 0, 1], 8n, 11n, 7273);
check([1, 0, 0, 0, 1, 0, 0, 1], 2n, 5n, 4000);
check([1, 1, 0, 0, 0, 0, 0, 1], 5n, 32n, null);
check([36, 0, 0, 0, 0, 0, 0, 20], 12n ** 20n, 12n ** 20n + 9n * 4n ** 36n, 827);
console.log("Wasm posterior bounds enclose all six exact references.");
