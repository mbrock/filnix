// The paper wheels in The wheel. Each ring is a letter, 1 at the top when
// its sentence is true. The rim has one lamp for every position, in the
// order in which `positions` in Wheel.v visits them, with the first
// letter's true half first, and it turns with the rings so that the lamp
// of the present position is at the top.
const LETTERS = [
  ["p", "the bell rings", "the bell does not ring"],
  ["q", "the dog barks", "the dog does not bark"],
  ["r", "the baby wakes", "the baby does not wake"],
  ["s", "the nurse sings", "the nurse does not sing"],
  ["t", "the parrot joins in", "the parrot does not join in"],
  ["u", "the neighbour knocks", "the neighbour does not knock"],
];
const PACE = { 8: 560, 16: 380, 32: 260, 64: 190 }; // milliseconds a position
const NUMBER = { 3: "three", 4: "four", 5: "five", 6: "six" };
const still = matchMedia("(prefers-reduced-motion: reduce)");
const $ = (id) => document.getElementById(id);
const svg = $("dial"), says = $("says"), count = $("count");

let n = 3, back = false, on = [], tried = new Map(), angles = [], rim = 0, timer = 0;

const total = () => 2 ** n;
const index = (v) => v.reduce((i, b) => i * 2 + (b ? 0 : 1), 0);
const place = (i) => Array.from({ length: n }, (_, k) => !((i >> (n - 1 - k)) & 1));
const agreed = (v) => v.slice(1).every((b, k) => !v[k] || b);
const follows = (v) => (back ? !v[n - 1] || v[0] : !v[0] || v[n - 1]);
const holds = (v) => !agreed(v) || follows(v);
const failures = () => [...tried].filter(([, ok]) => !ok).length;
const capital = (s) => s[0].toUpperCase() + s.slice(1);

function make(tag, props = {}, ...children) {
  const e = document.createElementNS("http://www.w3.org/2000/svg", tag);
  for (const [k, v] of Object.entries(props)) e.setAttribute(k, v);
  e.append(...children);
  return e;
}
function el(tag, props = {}, ...children) {
  const e = Object.assign(document.createElement(tag), props);
  e.append(...children);
  return e;
}
const at = (r, a) => `${(r * Math.sin(a)).toFixed(2)} ${(-r * Math.cos(a)).toFixed(2)}`;
const band = (out, into, a, b) => `M${at(out, a)}A${out} ${out} 0 0 1 ${at(out, b)}L${at(into, b)}A${into} ${into} 0 0 0 ${at(into, a)}Z`;

// Draw the paper for n letters. turn() then moves it.
function build() {
  const thick = 138 / n, size = Math.min(27, thick * 0.72), step = (2 * Math.PI) / total();
  const lamps = make("g", { class: "rim" });
  for (let i = 0; i < total(); i++) {
    const a = i * step, gap = Math.min(0.02, step * 0.09);
    const mark = make("g", { transform: `rotate(${(a * 180) / Math.PI}) translate(0 -188)`, class: "cross" }, make("path", { d: "M-5 -5L5 5M5 -5L-5 5" }));
    lamps.append(make("g", { class: "lamp" }, make("path", { d: band(201, 175, a - step / 2 + gap, a + step / 2 - gap) }), mark));
  }
  const rings = LETTERS.slice(0, n).map(([name, yes], k) => {
    const out = 170 - k * thick, into = out - thick, mid = -(out + into) / 2 + size * 0.35;
    const text = (digit) => { const t = make("text", { y: mid, "font-size": size }, make("tspan", { "font-style": "italic" })); t.firstChild.textContent = name; t.append(` ${digit}`); return t; };
    const g = make("g", { class: "ring" },
      make("path", { class: "one", d: band(out, into, -Math.PI / 2, Math.PI / 2) }), make("path", { class: "zero", d: band(out, into, Math.PI / 2, 1.5 * Math.PI) }),
      text(1), make("g", { transform: "rotate(180)", class: "dark" }, text(0)));
    g.addEventListener("click", () => flip(k));
    g.append(make("title"));
    g.lastChild.textContent = `Turn the ring for “${yes}”`;
    return g;
  });
  svg.replaceChildren(lamps, ...rings, make("circle", { r: 32, class: "hub" }), make("circle", { r: 4, class: "pin" }),
    make("path", { class: "read", d: "M-27 -171V-31M27 -171V-31" }), make("path", { class: "point", d: "M0 -203L-7 -216H7Z" }));

  $("letters").replaceChildren(...LETTERS.slice(0, n).map(([name], k) => {
    const b = el("button", { type: "button", onclick: () => flip(k) }, el("i", { textContent: name }), el("b"), el("span"));
    return b;
  }));
  const said = (a, b) => `If ${LETTERS[a][1]}, ${LETTERS[b][1]}.`;
  const lines = Array.from({ length: n - 1 }, (_, k) => el("li", {}, el("span", { textContent: said(k, k + 1) }), el("b")));
  const [a, b] = back ? [n - 1, 0] : [0, n - 1];
  $("claim").replaceChildren(...lines, el("li", { className: "so" }, el("span", { textContent: `So: ${said(a, b).replace("If", "if")}` }), el("b")));
  $("more").disabled = n === LETTERS.length;
  $("less").disabled = n === 3;
  $("forth").setAttribute("aria-pressed", String(!back));
  $("back").setAttribute("aria-pressed", String(back));
}

// Show the present position, and light its lamp.
function show() {
  const here = index(on), ok = holds(on);
  tried.set(here, ok);
  const goal = (-here * 360) / total();
  rim += ((((goal - rim) % 360) + 540) % 360) - 180;
  svg.querySelector(".rim").style.transform = `rotate(${rim}deg)`;
  svg.querySelectorAll(".ring").forEach((g, k) => {
    if (((angles[k] / 180) % 2 === 0) !== on[k]) angles[k] += 180;
    g.style.transform = `rotate(${angles[k]}deg)`;
  });
  svg.querySelectorAll(".lamp").forEach((g, i) => g.setAttribute("class", `lamp${tried.has(i) ? (tried.get(i) ? " lit" : " out") : ""}`));
  [...$("letters").children].forEach((b, k) => {
    b.children[1].textContent = on[k] ? "1" : "0";
    b.children[2].textContent = capital(LETTERS[k][on[k] ? 1 : 2]) + ".";
    b.classList.toggle("zero", !on[k]);
  });
  const lines = [...$("claim").children];
  lines.forEach((li, k) => {
    const t = k < n - 1 ? !on[k] || on[k + 1] : follows(on);
    li.lastChild.textContent = t ? "1" : "0";
    li.lastChild.setAttribute("aria-label", t ? "true here" : "false here");
    li.classList.toggle("zero", !t);
  });
  const bad = failures();
  count.textContent = `Tried ${tried.size} of ${total()} positions. Held at ${tried.size - bad}, failed at ${bad}.`;
  svg.setAttribute("aria-label", `${capital(NUMBER[n])} paper rings, reading ${on.map((b, k) => `${LETTERS[k][0]} ${b ? 1 : 0}`).join(", ")}. The claim ${ok ? "holds" : "fails"} at this position.`);
  return ok;
}

const wrong = () => (back ? `${LETTERS[n - 1][1]} and ${LETTERS[0][2]}` : `${LETTERS[0][1]} and ${LETTERS[n - 1][2]}`);
function tell() {
  const ok = holds(on), bad = failures(), full = tried.size === total();
  says.className = `verdict ${ok ? "" : "no"}`;
  if (!ok) says.textContent = `The claim fails here. Every sentence they agreed on is true, and yet ${wrong()}. One such position settles the dispute against it.`;
  else if (full && !bad) says.textContent = `That was the last of the ${total()} positions, and the claim held at every one. The dispute is settled, and the claim is right.`;
  else {
    const why = agreed(on) ? "The claim holds here." : "The claim holds here, because something they agreed on is false, and it promises nothing about that case.";
    says.textContent = bad ? `${why} But you have already found a position where it fails, and one is enough.`
      : `${why} You have tried ${tried.size} of ${total()} positions, so nothing is settled yet.`;
  }
}

function halt() {
  clearTimeout(timer);
  timer = 0;
  $("run").textContent = "Turn through them all";
  svg.classList.remove("running");
}
function flip(k) {
  halt();
  on[k] = !on[k];
  show();
  tell();
}
function fresh(text) {
  halt();
  tried = new Map();
  on = Array(n).fill(true);
  angles = Array(n).fill(0);
  rim = 0;
  build();
  show();
  says.className = "verdict";
  says.textContent = text;
}
function finish() {
  halt();
  const bad = failures();
  if (bad) {
    // Leave the wheel at a failure, so that there is something to point at.
    on = place(Math.min(...[...tried].filter(([, ok]) => !ok).map(([i]) => i)));
    show();
  }
  says.className = `verdict ${bad ? "no" : "yes"}`;
  says.textContent = bad
    ? `Settled. The claim held at ${total() - bad} positions and failed at ${bad}, so it is not always true. The wheel has stopped at one of the failures, where ${wrong()}.`
    : `Settled. All ${total()} positions have been tried and the claim held at every one, so it is always true. Whoever doubted it can turn the wheel again.`;
}
$("run").onclick = () => {
  if (timer) {
    halt();
    says.textContent = `You stopped the wheel after ${tried.size} of ${total()} positions.`;
    return;
  }
  tried = new Map();
  says.className = "verdict";
  says.textContent = `The wheel is turning through ${total()} positions.`;
  if (still.matches) {
    for (let i = 0; i < total(); i++) tried.set(i, holds(place(i)));
    on = place(total() - 1);
    show();
    finish();
    return;
  }
  $("run").textContent = "Stop";
  svg.classList.add("running");
  svg.style.setProperty("--turn", `${PACE[total()] * 0.8}ms`);
  let i = 0;
  const step = () => {
    if (i === total()) { finish(); return; }
    on = place(i++);
    show();
    timer = setTimeout(step, PACE[total()]);
  };
  step();
};
$("more").onclick = () => {
  n++;
  fresh(`There is a ring for ${LETTERS[n - 1][0]} now, and the claim has a longer chain. There were ${total() / 2} positions and there are ${total()}.`);
  if ($("more").disabled) $("less").focus();
};
$("less").onclick = () => {
  n--;
  fresh(`One ring is gone, and the ${total() * 2} positions have become ${total()}.`);
  if ($("less").disabled) $("more").focus();
};
const START = "Every ring shows 1, and the claim holds. Turn some rings yourself and see whether it always does.";
$("forth").onclick = () => { back = false; fresh(START); };
$("back").onclick = () => { back = true; fresh(START); };
back = true;
fresh(START);
