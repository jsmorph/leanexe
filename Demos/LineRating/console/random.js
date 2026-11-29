// Seeded pseudo-random numbers for the simulation's noise and the fuzzing of the module: Mulberry32
// for sequences, and a hash of integer coordinates for values that depend only on the seed and the
// time, so that a rerun from midnight reproduces every value.

/** A generator of 32-bit words from the seed `seed`. */
export function generator(seed) {
  let s = seed >>> 0;
  const u32 = () => {
    s = (s + 0x6d2b79f5) >>> 0;
    let t = s;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return (t ^ (t >>> 14)) >>> 0;
  };
  return {
    u32,
    /** A float in [0, 1). */
    float: () => u32() / 2 ** 32,
    /** An integer in [a, b]. */
    int: (a, b) => a + Math.floor((u32() / 2 ** 32) * (b - a + 1)),
    /** A BigInt in [0, 2^64). */
    u64: () => (BigInt(u32()) << 32n) | BigInt(u32()),
    pick: xs => xs[Math.floor((u32() / 2 ** 32) * xs.length)],
  };
}

/** A float in [-1, 1] that depends only on the integers `a`, `b`, and `c`. */
export function hash(a, b, c) {
  let h = Math.imul(a ^ 0x9e3779b9, 0x85ebca6b) ^ Math.imul(b + 0x632be5ab, 0xc2b2ae35) ^
    Math.imul(c + 0x27d4eb2f, 0x165667b1);
  h = Math.imul(h ^ (h >>> 16), 0x85ebca6b);
  h = Math.imul(h ^ (h >>> 13), 0xc2b2ae35);
  h ^= h >>> 16;
  return (h >>> 0) / 2 ** 31 - 1;
}

/** Noise in [-1, 1] at time `t`, s: the linear interpolation of `hash(seed, stream, n)` at knots
every `period` seconds. */
export function noise(seed, stream, period, t) {
  const n = Math.floor(t / period);
  const f = t / period - n;
  return (1 - f) * hash(seed, stream, n) + f * hash(seed, stream, n + 1);
}
