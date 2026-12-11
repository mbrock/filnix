// nanofil in a Web Worker: SWI-Prolog (swipl-wasm) with nanofil's
// sources, the frozen preprocessor profile and the headers (fs.json, from
// build.sh) in its file system, plus the verified Gallina compiler backend
// (backend.wasm, CertiRocq -O 3 -> SfiWasm.v) running directly in WebAssembly.
//
// Messages:
//   in:  {source, passes, gallinaCmd}  compile source through Prolog + Gallina Wasm
//        {gallinaOnly, cmd}            re-run Gallina Wasm backend on last checked IR
//        {ask, goal, input}            a question about the last compile (play_view.pl)
//   out: {type: "ready", ms, mb}       once loaded
//        {type: "result", html, ms, mb, gallina} | {type: "error", message}
//        {type: "gallina", gallina}
//        {type: "answer", ask, value}  the goal's bindings, or null
importScripts("swipl/swipl-web.js");

// Emscripten keeps its memory private; catch it as it is made.
let memory = null;
for (const name of ["instantiate", "instantiateStreaming"]) {
  const orig = WebAssembly[name];
  WebAssembly[name] = async (...args) => {
    const r = await orig.apply(WebAssembly, args);
    for (const v of Object.values((r.instance ?? r).exports)) if (v instanceof WebAssembly.Memory) memory = v;
    return r;
  };
}
const mb = () => (memory ? memory.buffer.byteLength / 2 ** 20 : 0);

const GALLINA_CMDS = ["compile", "compile-promoted", "compile-allocated"];
const encoder = new TextEncoder();
const decoder = new TextDecoder("utf-8", { fatal: false });

// Load the verified Gallina backend Wasm module in parallel with SWI-Prolog.
// A browser without WebAssembly tail calls degrades cleanly: Prolog still works.
const gallinaReady = (async () => {
  const t0 = performance.now();
  const { AnfWasmRuntime } = await import("./anf_wasm_rt.mjs");
  const rt = new AnfWasmRuntime({
    slabWords: 1 << 23,    // 32 MiB slab (8M words)
    nurseryWords: 1 << 19, // 2 MiB nursery (512K words)
  });
  const instance = await rt.instantiateStreaming(fetch("backend.wasm"));
  return { rt, instance, loadMs: performance.now() - t0 };
})().catch((e) => ({ error: String(e?.message ?? e) }));

async function runGallina(irText, cmdName = "compile-allocated") {
  const g = await gallinaReady;
  if (g.error) return { ok: false, unsupported: true, cmd: cmdName, error: g.error };
  const cmd = GALLINA_CMDS.indexOf(cmdName);
  if (cmd < 0) return { ok: false, cmd: cmdName, error: `unknown backend mode: ${cmdName}` };

  const { rt, instance } = g;
  const t0 = performance.now();
  try {
    rt.reset();
    const bytes = encoder.encode(irText);
    rt.hostRootPush(instance.exports.anf_main() >>> 0);

    const piece = 1 << 20;
    rt.hostRootPush(1); // ANF_IMM(0) = nil
    for (let end = bytes.length; end > 0; ) {
      const start = Math.floor((end - 1) / piece) * piece;
      const s = rt.bytesFromBuf(bytes, start, end);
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
    const chunks = [];
    while ((rt.u32[ab + (out >>> 1)] & 0xff) === 1) {
      for (let ps = rt.u32[ab + (out >>> 1) + 1]; (ps & 1) === 0; ps = rt.u32[ab + (ps >>> 1) + 2]) {
        const b = rt.stringBytes(rt.u32[ab + (ps >>> 1) + 1]);
        if (b.length > 0) chunks.push(decoder.decode(b));
      }
      out = rt.applyClosure(instance, rt.u32[ab + (out >>> 1) + 2], 1);
    }

    const code = rt.u32[ab + (out >>> 1) + 1] >>> 1;
    const errMsg = code !== 0 ? decoder.decode(rt.stringBytes(rt.u32[ab + (out >>> 1) + 2])) : "";
    const asm = chunks.join("");
    const lines = asm ? asm.split("\n").length - (asm.endsWith("\n") ? 1 : 0) : 0;
    return {
      ok: code === 0,
      cmd: cmdName,
      asm,
      code,
      error: errMsg,
      ms: performance.now() - t0,
      gcCount: rt.gcCount,
      promotedWords: rt.promotedWords,
      lines,
    };
  } catch (e) {
    return {
      ok: false,
      cmd: cmdName,
      asm: "",
      code: 1,
      error: String(e?.message ?? e),
      ms: performance.now() - t0,
      gcCount: rt.gcCount,
      promotedWords: rt.promotedWords,
      lines: 0,
    };
  }
}

let log = [];
let lastIrText = "";
const ready = (async () => {
  const t0 = performance.now();
  const [swipl, files] = await Promise.all([
    SWIPL({
      arguments: ["-q"],
      locateFile: (p) => "swipl/" + p,
      print: (s) => log.push(s),
      printErr: (s) => log.push(s),
    }),
    fetch("fs.json").then((r) => r.json()),
  ]);
  const FS = swipl.FS;
  for (const [path, text] of Object.entries(files)) {
    const dir = path.slice(0, path.lastIndexOf("/"));
    FS.mkdirTree(dir);
    FS.writeFile(path, text);
  }
  FS.mkdirTree("/work");
  const r = swipl.prolog.query("working_directory(_, '/nanofil/src/'), consult(load_swi)").once();
  if (r.error) throw new Error("loading nanofil: " + JSON.stringify(r) + "\n" + log.join("\n"));
  postMessage({ type: "ready", ms: performance.now() - t0, mb: mb() });
  return swipl;
})();
ready.catch((e) => postMessage({ type: "error", message: String(e.stack ?? e) }));

// swipl-wasm turns dicts into objects and strings into String objects;
// JSON makes them plain for postMessage.
const plain = (v) => JSON.parse(JSON.stringify(v, (k, x) => (typeof x === "bigint" ? Number(x) : x)));

onmessage = async ({ data: { source, passes, gallinaCmd, gallinaOnly, cmd, ask, goal, input } }) => {
  if (ask !== undefined) {
    const swipl = await ready;
    let value = null;
    try {
      const r = swipl.prolog.query(goal, input).once();
      if (r?.$tag === "bindings") value = plain(r);
    } catch {}
    return postMessage({ type: "answer", ask, value });
  }
  if (gallinaOnly) {
    const gallina = lastIrText ? await runGallina(lastIrText, cmd || "compile-allocated") : null;
    return postMessage({ type: "gallina", gallina });
  }
  try {
    const swipl = await ready;
    swipl.FS.writeFile("/work/input.c", source);
    log = [];
    const t0 = performance.now();
    const r = swipl.prolog.query("play_html('/work/input.c', passes(Passes), Html)", { Passes: passes }).once();
    const ms = performance.now() - t0;
    // A solution is {$tag: "bindings", Html}; Html is a Prolog string object.
    if (r?.$tag !== "bindings") {
      lastIrText = "";
      postMessage({ type: "error", message: JSON.stringify(r) + "\n" + log.join("\n") });
    } else {
      const irRes = swipl.prolog.query("play_view:play_ir_text(IR)").once();
      lastIrText = irRes?.$tag === "bindings" ? String(irRes.IR) : "";
      const gallina = lastIrText ? await runGallina(lastIrText, gallinaCmd || "compile-allocated") : null;
      postMessage({ type: "result", html: String(r.Html), ms, mb: mb(), gallina });
    }
  } catch (e) {
    postMessage({ type: "error", message: String(e.stack ?? e) + "\n" + log.join("\n") });
  }
};
