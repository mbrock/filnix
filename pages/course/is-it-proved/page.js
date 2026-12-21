// The page Is it proved?: asks checker.wasm (nanofil/anf/checker/Front.v)
// about what the reader typed and draws its answer. Every verdict and
// every statement in the tree comes from the module. If the module cannot
// run, the page says so and judges nothing.
import { loadChecker } from "./checker.mjs";

const $ = (id) => document.getElementById(id);
const LIAR = "(fun (x : False) => x) (fun (a : A) => a)";
const EXAMPLES = [
  ["Identity", "A -> A", "fun (a : A) => a"],
  ["Chain", "(A -> B) -> (B -> C) -> A -> C", "fun (f : A -> B) (g : B -> C) (a : A) => g (f a)"],
  ["Contraposition", "(A -> B) -> (B -> False) -> A -> False",
    "fun (f : A -> B) (nb : B -> False) (a : A) => nb (f a)"],
  ["A mistake", "(A -> B) -> B -> A", "fun (f : A -> B) (b : B) => f b"],
  ["Prove False", "False", LIAR],
];
// [statement, proof, whether a checker should accept it]
const TESTS = [
  [EXAMPLES[0][1], EXAMPLES[0][2], true],
  [EXAMPLES[1][1], EXAMPLES[1][2], true],
  [EXAMPLES[3][1], EXAMPLES[3][2], false],
  ["B", "fun (x : A) => x x", false],
  ["False", LIAR, false],
];
let judge = null, careful = true;

// Drawing. h("i.x", child...) makes an element; strings become text.
function h(tag, ...children) {
  const [name, ...classes] = tag.split(".");
  const el = document.createElement(name);
  if (classes.length) el.className = classes.join(" ");
  el.append(...children);
  return el;
}
const paren = (yes, nodes) => (yes ? [h("span.p", ...nodes)] : nodes);
const colon = () => h("span.colon", " : ");
const equal = (a, b) => JSON.stringify(a) === JSON.stringify(b);

function statement(a, left) {
  if (!Array.isArray(a)) return [a === "False" ? h("b", a) : a];
  return paren(left, [...statement(a[0], true), " → ", ...statement(a[1])]);
}
function term(p, inside) {
  if ("var" in p) return [h("i", p.var)];
  if ("use" in p) return paren(inside, [...term(p.use, "fun" in p.use), " ", ...term(p.on, true)]);
  const names = [];
  for (; "fun" in p; p = p.body) names.push(" ", h("i", p.fun));
  return paren(inside, ["λ", ...names, ". ", ...term(p)]);
}
function tree(p) {
  const says = p.proves
    ? h("span", ...term(p), colon(), ...statement(p.proves))
    : h("span.no", ...term(p), " proves nothing");
  if ("var" in p) return h("div", says);
  const above = "fun" in p ? [tree(p.body)] : [tree(p.use), tree(p.on)];
  if ("use" in p && p.use.proves && p.on.proves) {
    const [needed, got] = [p.use.proves, p.on.proves];
    if (!Array.isArray(needed)) above.push(h("span.no", ...statement(needed), " is not an implication"));
    else if (!equal(needed[0], got))
      above.push(h(p.proves ? "span.gone" : "span.no", ...statement(got), " = ", ...statement(needed[0])));
  }
  const bar = h("div.bar", "fun" in p ? h("small", "assume ", h("i", p.fun)) : h("small", "use"));
  return h("div.step", h("div.above", ...above), bar, h("div.below", says));
}

function ask() {
  if (!judge) return;
  const out = $("verdict");
  let r;
  try {
    r = judge(careful, $("goal").value, $("proof").value);
  } catch (e) {
    $("tree").replaceChildren();
    out.className = "verdict no";
    out.textContent = `The checker stopped without an answer (${e.message ?? e}).`;
    return;
  }
  $("tree").replaceChildren(...(r.proof ? [h("div.tree", tree(r.proof))] : []));
  const absurd = r.verdict === "accepted" && r.goal === "False";
  out.className = `verdict ${r.verdict === "accepted" && !absurd ? "yes" : "no"}`;
  out.textContent = absurd
    ? "Accepted: ⊢ False. The checker now accepts a proof of anything, so its acceptance means nothing."
    : r.message;
}

function runTests() {
  if (!judge) return;
  let right = 0;
  $("tests").replaceChildren(...TESTS.map(([goal, proof, should]) => {
    const r = judge(careful, goal, proof), accepted = r.verdict === "accepted";
    const ok = accepted === should;
    if (ok) right++;
    return h("li", h(ok ? "b.yes" : "b.no", ok ? "✓" : "✗"),
      h("span", ...term(r.proof), colon(), ...statement(r.goal)),
      h("span", (accepted ? "accepted" : "rejected") + (ok ? "" : ", wrongly")));
  }));
  $("score").textContent = `${right} of ${TESTS.length} examples come out right`;
  $("score").className = right < TESTS.length ? "no" : "";
}

// In the drawn code, the comparison that the careless checker skips.
const comparison = (() => {
  const code = document.querySelector('[data-name="check"]');
  const found = [...(code?.querySelectorAll(".c.app") ?? [])]
    .find((e) => e.textContent.replace(/\s+/g, "") === "sameAA′");
  if (!found) return null;
  const mark = h("span");
  found.replaceWith(mark);
  mark.append(found);
  return mark;
})();

function setCareful(yes) {
  careful = yes;
  for (const b of [$("skip"), $("skip2")]) {
    b.setAttribute("aria-pressed", String(!careful));
    b.textContent = careful ? "Skip the comparison" : "Put the comparison back";
  }
  for (const e of document.querySelectorAll("[data-when]")) e.hidden = (e.dataset.when === "careful") !== careful;
  comparison?.classList.toggle("gone", !careful);
  runTests();
  ask();
}

$("stroke").onclick = () => {
  const off = $("top").classList.toggle("off");
  $("stroke").setAttribute("aria-pressed", String(off));
  $("stroke").textContent = off ? "Put the judgment back" : "Take away the judgment";
  document.querySelector("#caption [data-on]").hidden = off;
  document.querySelector("#caption [data-off]").hidden = !off;
};
$("skip").onclick = $("skip2").onclick = () => setCareful(!careful);
$("goal").oninput = $("proof").oninput = ask;

const load = ([, goal, proof]) => { $("goal").value = goal; $("proof").value = proof; ask(); };
$("examples").replaceChildren(...EXAMPLES.map((e) => {
  const b = h("button", e[0]);
  b.onclick = () => load(e);
  return b;
}));
load(EXAMPLES[1]);

try {
  const module = await fetch(new URL("checker.wasm", import.meta.url));
  if (!module.ok) throw new Error(`checker.wasm: HTTP ${module.status}`);
  judge = await loadChecker(module);
  runTests();
  ask();
} catch (e) {
  $("verdict").className = "verdict no";
  $("verdict").textContent =
    `The checker could not start, so this page cannot judge anything. (${e.message ?? e})`;
}
