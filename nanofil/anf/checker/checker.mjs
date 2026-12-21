// Loads checker.wasm, the compiled Front.v, and calls its `run`.
// The page and test.mjs both use this file, so the test covers the
// calling convention as well as the module.
import { AnfWasmRuntime } from "./anf_wasm_rt.mjs";

// The checker recurses along its input, on the engine's own stack, so a
// text of some thousand characters overflows it. No verdict is given then.
const outOfRoom = (e) => e instanceof RangeError || e.name === "InternalError"
  || /^anf-wasm: .*(exhausted|overflow)/.test(e.message);

// module: a Response (or a promise of one), or the module's bytes.
// Returns judge(careful, statement, proof), which gives Front.v's answer.
export async function loadChecker(module) {
  const rt = new AnfWasmRuntime({
    slabWords: 1 << 21, // 8 MiB
    nurseryWords: 1 << 17, // 512 KiB
  });
  const instance = module instanceof Uint8Array
    ? await rt.instantiate(module)
    : await rt.instantiateStreaming(module);
  const encoder = new TextEncoder(), decoder = new TextDecoder();
  return (careful, statement, proof) => {
    const clean = (s) => s.replaceAll("\u0001", " ");
    const bytes = encoder.encode((careful ? "1" : "0") + clean(statement) + "\u0001" + clean(proof));
    rt.reset();
    try {
      rt.hostRootPush(instance.exports.anf_main() >>> 0);
      const input = rt.bytesFromBuf(bytes, 0, bytes.length);
      const out = rt.applyClosure(instance, rt.hostRootPop(), input);
      return JSON.parse(decoder.decode(rt.stringBytes(out)));
    } catch (e) {
      if (!outOfRoom(e)) throw e;
      return { verdict: "unreadable", message: "This is too long for the page: it ran out of room before the checker reached a verdict." };
    }
  };
}
