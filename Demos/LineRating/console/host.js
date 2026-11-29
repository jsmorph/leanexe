// The page's host of linerating.wasm, with the call convention of tools/wasmtime-host.c: an array
// argument is a block from `alloc` that holds the length at offset 0 and the words at offsets 8,
// 16, and onward, little-endian; the export takes the block's address as an i64 and returns its
// tuple, which JavaScript receives as an array of BigInt.  The call borrows the block, and the
// host releases it after the call.
//
// `Calls` routes each of the page's calls to the module when the module has the export, and
// otherwise to the reference model of reference.js, and labels every result with its source.  The
// module of a2cf4ac04 exports `rate`, `short`, and `check` of the four-bus test grid.  When a
// module exports the WSCC 9-bus check as `WSCC_EXPORT`, the network check goes to the module.
// When its `rate` accepts the input layout of version 2, `rateLayout` is 2.

import { checkWith, GRID4, LINE, rateWith, shortWith } from "./reference.js";
import { sha256 } from "./sha256.js";

/** The export name of the WSCC 9-bus check that the branch fix/linerating-grid adds. */
export const WSCC_EXPORT = "checkWscc";

export class ModuleHost {
  static async fetch(url) {
    const response = await fetch(url, { cache: "no-store" });
    if (!response.ok) throw Error(`${url}: HTTP ${response.status} ${response.statusText}`);
    return ModuleHost.fromBytes(new Uint8Array(await response.arrayBuffer()), url);
  }

  static async fromBytes(bytes, url) {
    const { instance } = await WebAssembly.instantiate(bytes);
    return new ModuleHost(instance.exports, { url, name: url.split("/").pop(), size: bytes.length,
      sha256: sha256(bytes) });
  }

  constructor(exports, info) {
    this.x = exports;
    this.info = info;
    this.rateLayout = this.has("rate") &&
      this.call("rate", [2n, 0n, 33315n, 30815n, 31315n, 61n, 1000n, 0n, 3600n])[0] === 0n ? 2 : 1;
  }

  has(name) {
    return typeof this.x[name] === "function";
  }

  /** The result words of the export `name` called with the array `words` of BigInt. */
  call(name, words) {
    const ptr = this.x.alloc(BigInt(8 + 8 * words.length));
    try {
      const view = new DataView(this.x.memory.buffer);
      const at = Number(ptr);
      view.setBigUint64(at, BigInt(words.length), true);
      words.forEach((w, i) => view.setBigUint64(at + 8 + 8 * i, BigInt.asUintN(64, w), true));
      return Array.from(this.x[name](ptr));
    } finally {
      this.x.release(ptr);
    }
  }
}

export class Calls {
  /** `host` is a ModuleHost, or null when the module did not load; `grid9` is the WSCC 9-bus
  grid table that the reference model uses until the module exports `WSCC_EXPORT`. */
  constructor(host, grid9) {
    this.host = host;
    this.grid9 = grid9;
  }

  run(name, words, reference) {
    if (this.host?.has(name)) return { words: this.host.call(name, words), source: "module" };
    return { words: reference(words), source: "reference" };
  }

  rate(words) {
    return this.run("rate", words, ws => rateWith(LINE, ws));
  }

  short(words) {
    return this.run("short", words, ws => shortWith(LINE, ws));
  }

  check(words) {
    return this.run("check", words, ws => checkWith(GRID4, ws));
  }

  checkWscc(words) {
    return this.run(WSCC_EXPORT, words, ws => checkWith(this.grid9, ws));
  }

  /** The source of each call: "module" or "reference". */
  sources() {
    const of = name => (this.host?.has(name) ? "module" : "reference");
    return { rate: of("rate"), short: of("short"), check: of("check"), wscc: of(WSCC_EXPORT) };
  }
}
