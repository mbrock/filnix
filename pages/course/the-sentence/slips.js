// The slips and the machine in The sentence. A slip says that the slip in
// its photograph, or that one completed with a photograph of itself, is or
// is never printed. The machine is the one in Sentence.v (prints_it and
// turns_down), so page_machine_is_truthful is about what happens here.
const DEEPEST = 3;
const empty = () => ({ never: false, completed: false, shown: null });
const complete = (s) => ({ ...s, shown: s });
const spokenOf = (s) => (s.completed ? complete(s.shown) : s.shown);
const same = (a, b) => a === b || (!!a && !!b && a.never === b.never && a.completed === b.completed && same(a.shown, b.shown));
const depth = (s) => (s.shown ? 1 + depth(s.shown) : 0);

// "printed", "down", or "open" when the machine never gets to either. The
// slip it asks about next is smaller, or speaks of itself for ever.
function outcome(s) {
  if (!s.shown) return "down";
  const about = spokenOf(s);
  if (same(about, s)) return "open";
  const other = outcome(about);
  return other === "open" ? "open" : (other === "printed") !== s.never ? "printed" : "down";
}

let slip = empty();
const tried = [];
const $ = (id) => document.getElementById(id);
function el(tag, props = {}, ...children) {
  const e = Object.assign(document.createElement(tag), props);
  e.append(...children);
  return e;
}
const words = (s) => `The slip in this photograph${s.completed ? ", completed with a photograph of itself," : ""} is ${s.never ? "never printed" : "printed"}.`;
function view(s, cls = "") {
  return el("div", { className: `slip ${cls}` }, el("p", { textContent: words(s) }),
    el("div", { className: s.shown ? "photo" : "photo blank" }, s.shown ? view(s.shown) : "no photograph"));
}

function verdict(s, how) {
  if (!s.shown) return "The machine turns it down. The frame is empty, so the slip does not speak of anything.";
  const self = same(spokenOf(s), s);
  if (how === "printed") return s.never
    ? "The machine prints it, and it is true. It speaks of a slip that the machine has turned down."
    : "The machine prints it, and it is true. It speaks of a slip that the machine has printed.";
  if (how === "down") return s.never
    ? "The machine turns it down, because it is false. The slip it speaks of has been printed."
    : "The machine turns it down, because it is false. The slip it speaks of has been turned down and will never be printed.";
  if (self && s.never) return "You have found it. The slip it speaks of is this very slip. If the machine printed it, it would be false, and this machine prints nothing false. So it is never printed, which is exactly what it says, and it is true.";
  if (self) return "This slip says of itself that it is printed. The machine finds no reason to print it and none to turn it down, so it never prints it. The slip is false.";
  if (s.never) return "This one is true, and the machine never prints it. It speaks of a slip that speaks of itself, and the machine never finishes with that one. Can you also make a true one that speaks of itself?";
  return "This one is false, but the machine never gets as far as turning it down. It speaks of a slip that speaks of itself, and the machine never finishes with that one.";
}
const LABEL = { printed: "Printed", down: "Turned down", open: "Neither" };

function draw() {
  $("yours").replaceChildren(view(slip, "mine"));
  $("other").replaceChildren(slip.shown ? view(spokenOf(slip)) : el("p", { className: "nothing", textContent: "The frame is empty, so your slip does not speak of anything yet." }));
  for (const b of document.querySelectorAll("[data-set]")) {
    const [key, value] = b.dataset.set.split("=");
    b.setAttribute("aria-pressed", String(slip[key] === (value === "true")));
  }
  $("tried").replaceChildren(...tried.map(({ s, how }) => el("li", { className: how }, el("b", { textContent: LABEL[how] }), view(s))));
  $("history").hidden = !tried.length;
}
function change(next, told) {
  slip = next;
  $("force").hidden = true;
  $("says").textContent = told;
  draw();
}

for (const b of document.querySelectorAll("[data-set]")) b.onclick = () => {
  const [key, value] = b.dataset.set.split("=");
  const next = { ...slip, [key]: value === "true" };
  change(next, `Your slip now says: “${words(next)}”`);
};
$("photograph").onclick = () => {
  if (depth(slip) >= DEEPEST) { $("says").textContent = "The photograph would be too small to read. Take the photograph out and begin again."; return; }
  change(complete(slip), "You have photographed the slip and put the photograph in the frame of a new slip with the same words. You can still change the words of the new one.");
};
$("clear").onclick = () => change({ ...slip, shown: null }, "The frame is empty again.");
$("give").onclick = () => {
  const how = outcome(slip), found = how === "open" && slip.never && same(spokenOf(slip), slip);
  $("says").textContent = verdict(slip, how);
  $("force").hidden = !found;
  if (!tried.some(({ s }) => same(s, slip))) { tried.unshift({ s: slip, how }); tried.length = Math.min(tried.length, 6); }
  draw();
};
$("force").onclick = () => {
  $("says").textContent = "Suppose somebody sets the type by hand and prints it. Now the slip has been printed, and it says that it never is. The machine has printed something false, so it is not the truthful machine any more.";
};
$("show").onclick = () => change(complete({ never: true, completed: true, shown: null }),
  "Here is one. Compare your slip with the slip it speaks of, and then give it to the machine.");
draw();
