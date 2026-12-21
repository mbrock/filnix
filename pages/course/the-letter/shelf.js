// The shelf of catalogues in The letter. The reader ticks what each
// catalogue lists. The wanted catalogue is the flipped diagonal, and it
// differs from every row at that row's own column
// (every_row_differs_at_itself in Russell.v).
const NAMES = ["Birds", "Maps", "Sermons", "Songs", "Rarities", "Catalogues"];
const WANTED = "The wanted one";
const ticks = NAMES.map((_, r) => NAMES.map((_, c) => (r === 5) || (r === 4 && c === 0) || (r === 1 && c === 1)));
let onShelf = false, own = null; // whether the wanted catalogue lists itself
const table = document.getElementById("shelf"), says = document.getElementById("says"), put = document.getElementById("put");

function el(tag, props = {}, ...children) {
  const e = Object.assign(document.createElement(tag), props);
  e.append(...children);
  return e;
}
function cell(on, label, press, cls = "") {
  const b = el("button", { type: "button", className: cls, textContent: on === null ? "?" : on ? "✓" : "", onclick: press });
  b.setAttribute("aria-label", label);
  if (on !== null) b.setAttribute("aria-pressed", String(on));
  return el("td", {}, b);
}
function draw(focus) {
  const names = onShelf ? [...NAMES, WANTED] : NAMES;
  const head = el("tr", {}, el("th", { scope: "col", textContent: "lists →" }), ...names.map((n) => el("th", { scope: "col" }, el("span", { textContent: n }))));
  const rows = NAMES.map((name, r) => el("tr", {}, el("th", { scope: "row", textContent: name }),
    ...NAMES.map((other, c) => cell(ticks[r][c], `${name} lists ${r === c ? "itself" : other}`, () => { ticks[r][c] = !ticks[r][c]; told(r, c); draw([r, c]); }, r === c ? "self" : "")),
    ...(onShelf ? [el("td", { className: "none", textContent: "·" })] : [])));
  const wanted = el("tr", { className: "wanted" }, el("th", { scope: "row", textContent: WANTED }),
    ...NAMES.map((_, i) => el("td", { textContent: ticks[i][i] ? "" : "✓" })),
    ...(onShelf ? [cell(own, "The wanted catalogue lists itself", () => { own = own === null ? true : !own; toldOwn(); draw([6, 6]); }, "self")] : []));
  table.replaceChildren(el("thead", {}, head), el("tbody", {}, ...rows, wanted));
  put.textContent = onShelf ? "Take it off the shelf" : "Put it on the shelf";
  if (focus) table.tBodies[0].rows[focus[0]].cells[focus[1] + 1].querySelector("button").focus();
}
function told(r, c) {
  const name = NAMES[r];
  says.textContent = r === c
    ? `“${name}” now ${ticks[r][r] ? "lists itself, so the wanted catalogue leaves it out" : "does not list itself, so the wanted catalogue must list it"}. The two still differ in that column.`
    : `“${name}” still differs from the wanted catalogue in its own column, whatever you do elsewhere in its row.`;
}
function toldOwn() {
  says.textContent = own
    ? "Now it lists itself. But it was to list only the catalogues that do not list themselves, so it must not list itself."
    : "Now it does not list itself. But then it is one of the catalogues it was to list, so it must list itself.";
}
put.onclick = () => {
  onShelf = !onShelf;
  own = null;
  says.textContent = onShelf
    ? "It is a catalogue in the library now, so it has a column too. Does it list itself? Click the blue question mark."
    : "The shelf is as it was. Try to make one of its rows equal to the blue one.";
  draw();
};
draw();
