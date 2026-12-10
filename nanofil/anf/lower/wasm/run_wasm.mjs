#!/usr/bin/env node
// Run a .wasm module emitted by `anf-lower --wasm` and write its
// `list Byte.byte` output to stdout (matching `driver.c`).
//
// Environment variables:
//   ANF_SLAB     arena slab size in 32-bit words (default 2^25 = 128 MiB)
//   ANF_NURSERY  nursery size in 32-bit words    (default 2^20 = 4 MiB)
import fs from "node:fs";
import { AnfWasmRuntime, DEFAULT_SLAB_WORDS, DEFAULT_NURSERY_WORDS } from "./anf_wasm_rt.mjs";

const wasmPath = process.argv[2];
if (!wasmPath) {
  process.stderr.write("usage: run_wasm.mjs FILE.wasm\n");
  process.exit(2);
}

const envWords = (name, dflt) => {
  const s = process.env[name];
  if (!s) return dflt;
  const v = Number(s);
  if (!Number.isFinite(v) || v <= 0) {
    throw new Error(`anf-wasm: invalid ${name}=${s}`);
  }
  return v >>> 0;
};

const bytes = fs.readFileSync(wasmPath);
const rt = new AnfWasmRuntime({
  slabWords: envWords("ANF_SLAB", DEFAULT_SLAB_WORDS),
  nurseryWords: envWords("ANF_NURSERY", DEFAULT_NURSERY_WORDS),
});

const instance = await rt.instantiate(bytes);
const res = instance.exports.anf_main();
const out = rt.decodeByteList(res);
process.stdout.write(out);
process.stderr.write(
  `anf: ${rt.gcCount} minor collections, ${rt.promotedWords} words promoted, max_root_sp ${rt.maxRootSp}\n`
);
