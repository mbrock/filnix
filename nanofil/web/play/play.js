// The playground page: send the source to the worker and put each
// section of the article it returns into its place (data-slot).
import { editor, mark, link, count } from "./editor.js";
import { gloss, highlightValues } from "./ir.js";

const $ = (id) => document.getElementById(id);
const worker = new Worker(new URL("./worker.js", import.meta.url));
const fmt = (ms) => (ms < 1000 ? `${ms.toFixed(0)} ms` : `${(ms / 1000).toFixed(2)} s`);
const state = (s) => (document.body.dataset.state = s);

// The source, in a CodeMirror editor (editor/editor.js). Each example
// keeps its own state, so edits survive a look at another; one that
// differs from its file is marked in the menu and can be reverted.
const ed = editor($("code"), { run: () => $("run").disabled || compile(), update: changed, hover: symbol });
const source = ed.view;
const files = new Map(); // name -> the example's text
const states = new Map(); // name -> its editor state
let current = null;

async function open(name) {
  if (!files.has(name)) {
    const text = await (await fetch(new URL(`examples/${name}.c`, import.meta.url), { cache: "no-cache" })).text();
    files.set(name, text);
    states.set(name, ed.state(text));
  }
  if (current) states.set(current, source.state);
  current = name;
  $("example").value = name;
  source.setState(states.get(name));
  changed();
}

function changed() {
  const doc = source.state.doc;
  const edited = current && doc.toString() !== files.get(current);
  $("revert").hidden = !edited;
  const option = $("example").selectedOptions[0];
  if (option) option.textContent = `${current === "linked" ? linked.get("name") ?? "linked.c" : option.value + ".c"}${edited ? " •" : ""}`;
  const head = source.state.selection.main.head;
  const line = doc.lineAt(head);
  $("pos").textContent = `${line.number}:${head - line.from + 1}`;
  follow(line.number);
}

// Questions about the last compile, answered by Prolog in the worker
// (play_view.pl): ask(goal, input) is a promise of the goal's bindings,
// or null if it fails.
const asked = new Map();
let asks = 0;
const ask = (goal, input) =>
  new Promise((resolve) => {
    asked.set(++asks, resolve);
    worker.postMessage({ ask: asks, goal, input });
  });

// The file's top-level items and their lines, from play_outline/1. The
// item the cursor is in is "here" in the C and IR panes, and an item
// under the pointer in either pane tints its lines in the editor.
//
// IR rows carry a data-line only when sidecar provenance identifies one
// source line (also after -O). Ambiguous rows do not pretend to have one.
let outline = [];
let here = null;
let atLine = 0;
const itemAt = (n) => outline.find((o) => o.from <= n && n <= o.to);
function follow(n) {
  if (n !== atLine) {
    atLine = n;
    for (const el of document.querySelectorAll(".goal.at")) el.classList.remove("at");
    for (const el of document.querySelectorAll(`.pane .goal[data-line="${n}"]`)) el.classList.add("at");
    document.querySelector(`[data-slot="${tab}"] .goal[data-line="${n}"]`)?.scrollIntoView({ block: "nearest", behavior: "smooth" });
  }
  const item = itemAt(n) ?? null;
  if (item?.name === here?.name && item?.from === here?.from) return;
  here = item;
  for (const el of document.querySelectorAll(".here")) el.classList.remove("here");
  if (!item) return;
  for (const ir of document.querySelectorAll(`details.clause[data-name="${CSS.escape(item.name)}"]`)) ir.classList.add("here");
  document.querySelector(`[data-slot="c"] [data-line="${item.from}"]`)?.classList.add("here");
  const pane = document.querySelector(`[data-slot="${tab}"] .here`);
  pane?.scrollIntoView({ block: "nearest", behavior: "smooth" });
}
function lines(el) {
  const row = el.closest(".goal, .source-hint");
  if (row) {
    const n = +row.dataset.line;
    if (!n) return null;
    // An earlier stage can still contain lines optimized out of checked IR.
    if (!outline.lines) outline.lines = new Map();
    if (!outline.lines.has(n)) outline.lines.set(n, { from: n, to: n });
    return outline.lines.get(n);
  }
  const ir = el.closest("details.clause[data-name]");
  if (ir) return outline.find((o) => o.name === ir.dataset.name);
  const c = el.closest(".clause.item[data-line]");
  return c && itemAt(+c.dataset.line);
}
let linkedTo = null;
document.querySelector(".panes").addEventListener("pointerover", (e) => {
  const item = lines(e.target) ?? null;
  if (item === linkedTo) return;
  linkedTo = item;
  link(source, item?.from ?? 0, item?.to ?? 0);
});
document.querySelector(".panes").addEventListener("pointerleave", () => {
  linkedTo = null;
  link(source, 0, 0);
});
// C items, unambiguous IR rows, and sparse C hints navigate to their line.
document.querySelector(".panes").addEventListener("click", (e) => {
  const c = e.target.closest(".clause.item[data-line], .goal[data-line], .source-hint[data-line]");
  if (!c) return;
  const line = source.state.doc.line(Math.min(+c.dataset.line, source.state.doc.lines));
  source.dispatch({ selection: { anchor: line.from }, scrollIntoView: true });
  source.focus();
});

// What the editor shows over an identifier: play_symbol/2's answer.
async function symbol(name) {
  const r = await ask("play_view:play_symbol(Name, Info)", { Name: name });
  if (!r) return null;
  const i = r.Info;
  const dom = document.createElement("div");
  dom.className = "symbol";
  const facts = [i.kind, i.sig, i.size !== undefined && `${i.size} bytes`, i.linkage,
    i.blocks !== undefined && `${i.blocks} blocks, ${i.insts} instructions`,
    i.calls !== undefined && `${i.calls} call${i.calls === 1 ? "" : "s"}`,
    i.line && `line ${i.line}`].filter(Boolean);
  dom.innerHTML = (i.html ? `<div class="head">${i.html}</div>` : "") + `<div class="facts"></div>`;
  dom.lastChild.textContent = facts.join(" · ");
  return dom;
}

// A C fence that compiles alone (web/c/c_draw.pl) links here with its
// source in the address: #src=BASE64URL&name=FILE, and &ir=FUNCTION when
// one of its names is clicked, to open that function's IR once compiled;
// a ```c -O fence adds &O, which ticks -O for that first compile.
const linked = new URLSearchParams(location.hash.startsWith("#src=") ? location.hash.slice(1) : "");
let irFocus = linked.get("ir");
if (linked.has("src")) {
  const b64 = linked.get("src").replace(/-/g, "+").replace(/_/g, "/");
  const text = new TextDecoder().decode(Uint8Array.from(atob(b64), (c) => c.charCodeAt(0)));
  const name = linked.get("name") ?? "linked.c";
  const key = "linked";
  files.set(key, text);
  states.set(key, ed.state(text));
  const option = document.createElement("option");
  option.value = key;
  option.textContent = name;
  $("example").prepend(option);
}
// After the module has run: a linked file is already in files, and open()
// would otherwise reach follow() before tab is declared.
const opened = Promise.resolve()
  .then(() => open(linked.has("src") ? "linked" : location.hash.slice(1) || "hello"))
  .catch(() => open("hello"));
$("example").onchange = async () => {
  await open($("example").value);
  history.replaceState(null, "", "#" + current);
  if (!$("run").disabled) compile();
  source.focus();
};
$("revert").onclick = () => {
  states.set(current, ed.state(files.get(current)));
  source.setState(states.get(current));
  changed();
  if (!$("run").disabled) compile();
  source.focus();
};
if (/Mac|iP(hone|ad)/.test(navigator.platform)) $("keys").textContent = "⌘ ↵";

// -O is the shortcut for every pass and the check passes, as nanofil -O
// --inline=none selects them. A partial selection is mixed; changing
// either control takes effect on Compile, just as the old -O did.
const passInputs = [...$("passes").querySelectorAll("input")];
const optInputs = [...passInputs, $("check-passes")];
$("opt").onchange = () => {
  for (const input of optInputs) input.checked = $("opt").checked;
  $("opt").indeterminate = false;
};
$("passes").onchange = $("checks").onchange = () => {
  const n = optInputs.filter((input) => input.checked).length;
  $("opt").checked = n === optInputs.length;
  $("opt").indeterminate = n > 0 && n < optInputs.length;
};
if (linked.has("O")) {
  $("opt").checked = true;
  $("opt").onchange();
}

// Tabs: each pass's output (play_view.pl's pipeline, which replaces the
// bar's buttons on every compile). The one chosen stays chosen across
// compiles; if its pass is no longer selected, the checked IR shows instead.
// The Filnix array example links straight to the Rocq backend's output.
let tab = linked.get("view") === "rocq" ? "gallina" : "ir";
const tabs = () => $("tabs").querySelectorAll("button[data-tab]");
const has = (name) => document.querySelector(`[data-slot="${name}"]`)?.hasChildNodes();
function show(name) {
  tab = name;
  for (const b of tabs()) b.classList.toggle("selected", b.dataset.tab === name);
  const bar = $("tabs"), sel = bar.querySelector(".selected");
  if (sel) bar.scrollLeft = Math.max(0, sel.offsetLeft - bar.offsetLeft - bar.clientWidth / 2 + sel.offsetWidth / 2);
  for (const p of document.querySelectorAll(".pane")) p.hidden = p.dataset.slot !== name;
}
$("tabs").onclick = (e) => {
  const b = e.target.closest("button[data-tab]");
  if (b && !b.disabled) show(b.dataset.tab);
};
show(tab);
const irTabs = ["lowered", ...passInputs.map((input) => input.value), "ir", "checks"];

// A link to an IR item (from Data or Symbols) opens the IR tab there.
document.addEventListener("click", (e) => {
  const a = e.target.closest('a[href^="#ir-"]');
  if (!a) return;
  e.preventDefault();
  if (!irTabs.includes(tab)) show("ir");
  const name = decodeURIComponent(a.hash.slice(4));
  const el = document.querySelector(`[data-slot="${tab}"] details.clause[data-name="${CSS.escape(name)}"]`);
  if (el) {
    el.open = true;
    el.scrollIntoView({ block: "start", behavior: "smooth" });
  }
});

// Shared with the workbench; raw data-tmp identities never come from text.
highlightValues(document.querySelector(".panes"));

let gallinaCmd = "compile-allocated";

function renderGallina(g) {
  const slot = document.querySelector('[data-slot="gallina"]');
  slot.innerHTML = "";
  if (!g) return;

  // Insert or update the Rocq assembly step in the pipeline tab bar (before "text").
  const bar = $("tabs");
  const asText = bar.querySelector('button[data-tab="irtext"]');
  let step = bar.querySelector(".pass.gallina-step");
  let btn = bar.querySelector('button[data-tab="gallina"]');
  if (!step) {
    step = document.createElement("span");
    step.className = "pass gallina-step";
    step.title = "The Rocq backend runs in WebAssembly and emits x86-64 assembly.";
    step.innerHTML = `<span class="arrow">→</span><span class="pname">gallina wasm</span><span class="ptime"></span>`;
    btn = document.createElement("button");
    btn.dataset.tab = "gallina";
    btn.textContent = "Rocq assembly";
    if (asText) {
      bar.insertBefore(step, asText);
      bar.insertBefore(btn, asText);
    } else {
      bar.append(step, btn);
    }
  }
  step.classList.toggle("bad", !g.ok && !g.unsupported);
  step.classList.toggle("none", Boolean(g.unsupported));
  step.querySelector(".ptime").textContent = g.ms !== undefined ? fmt(g.ms) : "";
  btn.disabled = Boolean(g.unsupported);
  if (g.unsupported) btn.title = `Unavailable: ${g.error}`;
  else btn.removeAttribute("title");

  const header = document.createElement("div");
  header.className = "gallina-bar";
  const select = document.createElement("select");
  select.setAttribute("aria-label", "Rocq backend mode");
  for (const [val, label] of [
    ["compile-allocated", "compile-allocated (Regs.v)"],
    ["compile-promoted", "compile-promoted"],
    ["compile", "compile (unallocated)"],
  ]) {
    const opt = document.createElement("option");
    opt.value = val;
    opt.textContent = label;
    opt.selected = val === g.cmd;
    select.append(opt);
  }
  select.onchange = () => {
    gallinaCmd = select.value;
    select.disabled = true;
    worker.postMessage({ gallinaOnly: true, cmd: gallinaCmd });
  };

  const meta = document.createElement("span");
  meta.className = "gallina-meta";
  if (g.unsupported) {
    meta.textContent = `WebAssembly backend unavailable: ${g.error}`;
  } else if (g.ok) {
    meta.textContent = `${fmt(g.ms)} · ${g.gcCount} minor GC${g.gcCount === 1 ? "" : "s"} · ${g.lines} lines · CertiRocq -O 3 → SfiWasm.v`;
  } else {
    meta.textContent = `${fmt(g.ms)} · rejected (exit ${g.code})`;
  }
  header.append(select, meta);
  slot.append(header);

  const pre = document.createElement("pre");
  pre.className = g.ok ? "text gallina-asm" : "why";
  pre.textContent = g.ok ? g.asm : (g.error || "Rocq backend failed");
  slot.append(pre);

  // Add or update the gallina_wasm stage row in the stages dropdown.
  const tbody = document.querySelector('[data-slot="stages"] table.stages tbody')
    ?? document.querySelector('[data-slot="stages"] table.stages');
  if (tbody && g.ms !== undefined) {
    let row = tbody.querySelector("tr.gallina-stage");
    if (!row) {
      row = document.createElement("tr");
      row.className = "gallina-stage";
      const total = tbody.querySelector("tr.total");
      if (total) tbody.insertBefore(row, total);
      else tbody.append(row);
    }
    row.classList.toggle("bad", !g.ok);
    row.innerHTML = `<td class="name">gallina_wasm</td><td class="time"></td>`;
    row.lastChild.textContent = fmt(g.ms);
  }
}

function compile() {
  $("run").disabled = true;
  state("busy");
  worker.postMessage({ source: source.state.doc.toString(),
    passes: optInputs.filter((input) => input.checked).map((input) => input.value),
    gallinaCmd });
}

worker.onmessage = ({ data }) => {
  $("run").disabled = false;
  if (data.type === "ready") return opened.then(compile);
  if (data.type === "answer") {
    asked.get(data.ask)?.(data.value);
    return asked.delete(data.ask);
  }
  if (data.type === "gallina") {
    renderGallina(data.gallina);
    show(tab);
    return;
  }
  const slots = document.querySelectorAll("[data-slot]");
  for (const s of slots) s.innerHTML = "";
  if (data.type === "result") {
    const article = document.createElement("article");
    article.innerHTML = data.html.replaceAll("/work/input.c:", "line ");
    const failed = article.querySelector("#failure .name")?.textContent;
    mark(source, +(article.querySelector("#failure .why")?.textContent.match(/^line (\d+)/)?.[1] ?? 0));
    for (const sec of article.querySelectorAll("section[id]")) {
      const slot = document.querySelector(`[data-slot="${sec.id}"]`);
      if (slot) slot.append(...sec.childNodes);
    }
    for (const t of irTabs) gloss(document.querySelector(`[data-slot="${t}"]`));
    renderGallina(data.gallina);
    $("status").textContent = failed ?? fmt(data.ms);
    $("memory").textContent = `${fmt(data.ms)} · ${data.mb.toFixed(0)} MB`;
    for (const b of tabs()) {
      if (b.dataset.tab !== "gallina") b.disabled = !has(b.dataset.tab);
    }
    if (tab === "gallina" && data.gallina?.unsupported) tab = "ir";
    show(has(tab) ? tab : has("ir") ? "ir" : [...tabs()].findLast((b) => !b.disabled)?.dataset.tab ?? "c");
    state(failed ? "failed" : "ok");
    if (irFocus && !failed) {
      // The module the backend compiles: after the check passes, if they ran.
      const t = has("checks") ? "checks" : "ir";
      show(t);
      const el = document.querySelector(`[data-slot="${t}"] details.clause[data-name="${CSS.escape(irFocus)}"]`);
      if (el) {
        el.open = true;
        el.scrollIntoView({ block: "start" });
      }
      irFocus = null;
    }
    Promise.all([ask("play_view:play_outline(O)"), ask("play_view:play_lines(C)")]).then(([r, c]) => {
      outline = r?.O ?? [];
      // One item per line, so the same line is the same object to hover.
      outline.lines = new Map((c?.C ?? []).map((l) => [l.line, { from: l.line, to: l.line }]));
      count(source, c?.C ?? []);
      here = null;
      atLine = 0;
      follow(source.state.doc.lineAt(source.state.selection.main.head).number);
    });
  } else {
    $("status").textContent = "error";
    const pre = document.createElement("pre");
    pre.className = "why";
    pre.textContent = data.message;
    document.querySelector('[data-slot="failure"]').append(pre);
    state("failed");
  }
};

$("form").onsubmit = (e) => {
  e.preventDefault();
  compile();
};
// Ctrl/Cmd+Enter compiles from anywhere on the page, not only the editor.
document.addEventListener("keydown", (e) => {
  if (e.key === "Enter" && (e.ctrlKey || e.metaKey) && !e.defaultPrevented && !$("run").disabled) {
    e.preventDefault();
    compile();
  }
});
