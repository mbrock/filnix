#!/usr/bin/env node
// Run the full Gallina compiler backend compiled to WebAssembly (`backend.wasm`)
// on an IR file, matching `nanofil/anf/backend/driver.c`.
//
// Usage: run_backend_wasm.mjs BACKEND.wasm CMD FILE.ir
//   CMD: compile | compile-promoted | compile-allocated | shared-allocated | object-allocated | regex
import fs from "node:fs";
import { AnfWasmRuntime, DEFAULT_SLAB_WORDS, DEFAULT_NURSERY_WORDS } from "./anf_wasm_rt.mjs";

const CMDS = [
  "compile",
  "compile-promoted",
  "compile-allocated",
  "shared-allocated",
  "object-allocated",
  "regex",
];

const [wasmPath, cmdName, irPath] = process.argv.slice(2);
const cmd = CMDS.indexOf(cmdName);
if (!wasmPath || cmd < 0 || !irPath) {
  process.stderr.write(
    `usage: run_backend_wasm.mjs BACKEND.wasm <${CMDS.join("|")}> FILE.ir\n`
  );
  process.exit(2);
}

const envWords = (name, dflt) => {
  const s = process.env[name];
  return s ? Number(s) >>> 0 : dflt;
};

const wasmBytes = fs.readFileSync(wasmPath);
const text = fs.readFileSync(irPath);

const rt = new AnfWasmRuntime({
  slabWords: envWords("ANF_SLAB", DEFAULT_SLAB_WORDS),
  nurseryWords: envWords("ANF_NURSERY", DEFAULT_NURSERY_WORDS),
});

const t0 = performance.now();
const instance = await rt.instantiate(wasmBytes);
const tInst = performance.now();

rt.hostRootPush(instance.exports.anf_main() >>> 0);

const piece = envWords("ANF_PIECE", 1 << 20);
rt.hostRootPush(1); // ANF_IMM(0) = nil
for (let end = text.length; end > 0; ) {
  const start = Math.floor((end - 1) / piece) * piece;
  const s = rt.bytesFromBuf(text, start, end);
  const l = rt.hostRootPop();
  rt.hostRootPush(s);
  rt.hostRootPush(l);
  rt.hostRootPush(rt.allocPairFromRoots(0));
  end = start;
}

const input = rt.hostRootPop();
rt.hostRootPush(((cmd << 1) | 1) >>> 0);
rt.hostRootPush(input);
const args = rt.allocPairFromRoots(0);
const clo = rt.hostRootPop();

let out = rt.applyClosure(instance, clo, args);
const ab = rt.arenaWordBase;
while ((rt.u32[ab + (out >>> 1)] & 0xff) === 1) {
  for (let ps = rt.u32[ab + (out >>> 1) + 1]; (ps & 1) === 0; ps = rt.u32[ab + (ps >>> 1) + 2]) {
    const b = rt.stringBytes(rt.u32[ab + (ps >>> 1) + 1]);
    if (b.length > 0) process.stdout.write(b);
  }
  out = rt.applyClosure(instance, rt.u32[ab + (out >>> 1) + 2], 1);
}

const code = rt.u32[ab + (out >>> 1) + 1] >>> 1;
if (code !== 0) {
  const msg = Buffer.from(rt.stringBytes(rt.u32[ab + (out >>> 1) + 2])).toString("utf8");
  process.stderr.write(`nanofil-backend: ${msg}\n`);
}
const tDone = performance.now();
if (process.env.ANF_STATS) {
  process.stderr.write(
    `anf-wasm: inst ${(tInst - t0).toFixed(1)} ms, run ${(tDone - tInst).toFixed(1)} ms, ` +
      `${rt.gcCount} minor GCs, ${rt.promotedWords} words promoted, major ${rt.majorIdx} words\n`
  );
}
process.exit(code);
