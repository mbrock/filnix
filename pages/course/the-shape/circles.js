// The three circles of The shape. A world is a set of inhabited regions,
// kept as eight bits, and the reader looks for one where the premises are
// true and the conclusion is false. tryAll does what `test` does in
// Shape.v, and test_decides_validity says that this settles the matter.
const NOUNS = {
  letters: [["A", "an A"], ["B", "a B"], ["C", "a C"]],
  owls: [["owls", "an owl"], ["birds", "a bird"], ["night hunters", "a night hunter"]],
  hens: [["hens", "a hen"], ["birds", "a bird"], ["night hunters", "a night hunter"]],
  aristotle: [["kinds of ignorance", "a kind of ignorance"], ["states of mind", "a state of mind"], ["good things", "a good thing"]],
};
const KINDS = { all: "All", no: "No", some: "Some", notall: "Not all" };
const FORMS = { tempting: ["all", "some", "some"], barbara: ["all", "all", "all"], celarent: ["all", "no", "no"], darii: ["some", "all", "some"], barbari: ["all", "all", "some"] };
const PLACES = [[0, 1], [1, 2], [0, 2]]; // subject and predicate of each sentence
const $ = (id) => document.getElementById(id);
const svg = $("circles"), says = $("says"), nouns = $("nouns"), forms = [...document.querySelectorAll("[data-form]")];
let kinds = [...FORMS.tempting], set = "owls", world = (1 << 7) | (1 << 2);

// Region r lies inside circle t when bit t of r is set.
const regions = [...Array(8).keys()], within = (r, t) => (r >> t) & 1;
const true_ = (kind, [s, p], w) => {
  const both = regions.some((r) => (w >> r) & 1 && within(r, s) && within(r, p));
  const only = regions.some((r) => (w >> r) & 1 && within(r, s) && !within(r, p));
  return { all: !only, no: !both, some: both, notall: only }[kind];
};
const truths = (w) => kinds.map((k, i) => true_(k, PLACES[i], w));
const many = (t) => NOUNS[set][t][0], one = (t) => NOUNS[set][t][1];
const sentence = (i) => `${KINDS[kinds[i]]} ${many(PLACES[i][0])} are ${many(PLACES[i][1])}`;
const list = (words, last) => (words.length < 2 ? words.join("") : `${words.slice(0, -1).join(", ")} ${last} ${words[words.length - 1]}`);
function named(r) {
  const yes = [0, 1, 2].filter((t) => within(r, t)).map(one), no = [0, 1, 2].filter((t) => !within(r, t)).map(one);
  if (!yes.length) return `something that is not ${list(no, "or")}`;
  return `${yes.length > 1 ? "something that is " : ""}${list(yes, "and")}${no.length ? `${yes.length > 1 ? " but" : " that is"} not ${list(no, "or")}` : ""}`;
}
function why(i) {
  const [s, p] = PLACES[i], k = kinds[i];
  if (k === "all") return `there is ${one(s)} that is not ${one(p)}`;
  if (k === "no") return `there is ${one(s)} that is ${one(p)}`;
  if (k === "some") return `nothing here is both ${one(s)} and ${one(p)}`;
  return `no region here holds ${one(s)} that is not ${one(p)}`;
}

function judge(before = "") {
  const [p, q, c] = truths(world);
  let text;
  if (!p || !q) {
    const i = p ? 1 : 0;
    text = `“${sentence(i)}” is false here, because ${why(i)}. A world where a premise is false cannot count against the argument.`;
  } else if (c) text = "Both premises are true here, and the conclusion is true as well. This world does not count against the argument.";
  else text = `You found one. Both premises are true here and the conclusion is false, because ${why(2)}. The form is not valid.`;
  const empty = [0, 1].find((i) => ["all", "no"].includes(kinds[i]) && !regions.some((r) => (world >> r) & 1 && within(r, PLACES[i][0])));
  if (p && q && empty !== undefined) text += ` There is nothing here for “${sentence(empty)}” to be wrong about, so it counts as true.`;
  says.textContent = before + text;
  says.className = `verdict${p && q && !c ? " yes" : ""}`;
}

// The regions as paths, from the points where the circles cross.
const R = 104, O = [[152, 146], [268, 146], [210, 246.5]];
function cross(i, j, k, out) { // where circles i and j meet, outside or inside circle k
  const [a, b] = [O[i], O[j]], m = [(a[0] + b[0]) / 2, (a[1] + b[1]) / 2], dx = b[0] - a[0], dy = b[1] - a[1], D = Math.hypot(dx, dy), h = Math.sqrt(R * R - (D * D) / 4);
  const two = [1, -1].map((s) => [m[0] - (s * dy * h) / D, m[1] + (s * dx * h) / D]);
  return two.find((q) => (Math.hypot(q[0] - O[k][0], q[1] - O[k][1]) > R) === out);
}
const path = (start, ...arcs) => {
  let from = start, s = `M${start}`;
  for (const [i, to, large = 0] of arcs) {
    const turn = (from[0] - O[i][0]) * (to[1] - O[i][1]) - (from[1] - O[i][1]) * (to[0] - O[i][0]) > 0;
    s += `A${R} ${R} 0 ${large} ${Number(turn !== Boolean(large))} ${to}`;
    from = to;
  }
  return `${s}Z`;
};
function shape(r) {
  const on = [0, 1, 2].filter((t) => within(r, t)), off = [0, 1, 2].filter((t) => !within(r, t));
  if (on.length === 3) return path(cross(0, 1, 2, false), [1, cross(1, 2, 0, false)], [2, cross(0, 2, 1, false)], [0, cross(0, 1, 2, false)]);
  if (on.length === 2) { const [i, j] = on, k = off[0], tip = cross(i, j, k, true); return path(tip, [i, cross(i, k, j, false)], [k, cross(j, k, i, false)], [j, tip]); }
  if (on.length === 1) { const i = on[0], [j, k] = off, a = cross(i, j, k, true), b = cross(i, k, j, true); return path(a, [j, cross(j, k, i, false)], [k, b], [i, a, 1]); }
  return "M8 8H412V382H8Z";
}
const middle = [[42, 352], [96, 118], [324, 118], [210, 118], [210, 304], [151, 212], [269, 212], [210, 180]];
const make = (tag, props, ...kids) => {
  const e = document.createElementNS("http://www.w3.org/2000/svg", tag);
  for (const [k, v] of Object.entries(props)) e.setAttribute(k, v);
  e.append(...kids);
  return e;
};
const spots = regions.map((r) => {
  const [x, y] = middle[r];
  const g = make("g", { class: "place", role: "button", tabindex: "0" }, make("path", { d: shape(r) }), make("path", { class: "thing", d: `M${x - 11} ${y}L${x} ${y - 12}L${x + 11} ${y}L${x} ${y + 12}Z` }));
  g.onclick = () => {
    world ^= 1 << r;
    draw();
    judge((world >> r) & 1 ? `Now there is ${named(r)}. ` : `Now there is no longer ${named(r)}. `);
  };
  g.onkeydown = (e) => { if (e.key === "Enter" || e.key === " ") { e.preventDefault(); g.onclick(); } };
  return g;
});
const labels = [[14, 36, "start"], [406, 36, "end"], [210, 374, "middle"]].map(([x, y, a]) => make("text", { x, y, "text-anchor": a, "aria-hidden": "true" }));
svg.append(...spots, ...O.map(([cx, cy]) => make("circle", { cx, cy, r: R })), ...labels);

function draw() {
  spots.forEach((g, r) => {
    const on = (world >> r) & 1;
    g.setAttribute("aria-pressed", String(Boolean(on)));
    g.setAttribute("aria-label", `There is ${named(r)}`);
  });
  labels.forEach((l, t) => { l.textContent = many(t); });
  const now = truths(world);
  document.querySelectorAll("[data-line]").forEach((line, i) => {
    line.querySelector("select").value = kinds[i];
    line.querySelector(".rest").textContent = `${many(PLACES[i][0])} are ${many(PLACES[i][1])}.`;
    const mark = line.querySelector(".mark");
    mark.textContent = now[i] ? "true" : "false";
    mark.className = `mark ${now[i] ? "" : "no"}`;
  });
  forms.forEach((b) => b.setAttribute("aria-pressed", String(FORMS[b.dataset.form].every((k, i) => k === kinds[i]))));
}
document.querySelectorAll("[data-line] select").forEach((s, i) => {
  s.onchange = () => { kinds[i] = s.value; draw(); judge(); };
});
forms.forEach((b) => { b.onclick = () => { kinds = [...FORMS[b.dataset.form]]; draw(); judge(); }; });
nouns.onchange = () => { set = nouns.value; draw(); judge("The nouns are new and the world is the same. "); };
$("all").onclick = () => {
  const fair = [...Array(256).keys()].filter((w) => truths(w).slice(0, 2).every(Boolean)), bad = fair.filter((w) => !truths(w)[2]);
  const count = fair.length === 1 ? "1 makes" : `${fair.length} make`;
  // Prefer to show a world with something inside each circle, if there is one.
  const size = (w) => regions.filter((r) => (w >> r) & 1).length;
  const full = bad.filter((w) => [0, 1, 2].every((t) => regions.some((r) => (w >> r) & 1 && within(r, t))));
  if (bad.length) { world = (full.length ? full : bad).reduce((a, b) => (size(b) < size(a) ? b : a)); draw(); }
  says.textContent = `Of the 256 ways to fill the eight regions, ${count} both premises true. ${bad.length
    ? `In ${bad.length} of those the conclusion is false, so the form is not valid. The diagram now shows one.`
    : "The conclusion is true in every one of them, so the form is valid."}`;
  says.className = "verdict yes";
};
draw();
judge();
