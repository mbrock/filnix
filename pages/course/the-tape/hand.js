// The reader is the computer: at each step they pick the line of the table
// that fits the state and the square, and the line is obeyed for them.
import { Machine, ADD_ONE, LEFT, said, sign, showTape } from "./machine.js";

const WORDS = [[1, 0, 1, 1], [1, 1, 1], [1, 0, 0]];
const NAMES = "nought one two three four five six seven eight nine ten eleven twelve".split(" ");
const $ = (id) => document.getElementById(id);
const tape = $("tape"), mind = $("mind"), lines = $("lines"), says = $("told"), again = $("again");
let turn = 0, m, slips;

const number = () => { let n = 0; for (let i = m.low; i <= m.high; i++) if (m.tape[i] < 2) n = 2 * n + m.tape[i]; return n; };
const squares = () => (innerWidth < 620 ? 7 : 11);
function show() {
  showTape(tape, m, squares());
  mind.textContent = m.state;
}
function fresh() {
  m = new Machine(ADD_ONE, WORDS[turn % WORDS.length]);
  slips = 0;
  m.was = number();
  show();
  says.className = "verdict";
  says.textContent = `You are in state ${m.state} and you see ${said(m.seen)}. Pick the line that has both.`;
}
function pick(l) {
  if (m.stopped) { says.textContent = "The work is over: no line begins with state 2. Take another number if you like."; return; }
  const { state, seen } = m;
  if (l !== m.line) {
    slips++;
    const why = l[0] !== state && l[1] !== seen ? `is for state ${l[0]} and ${said(l[1])}`
      : l[0] !== state ? `is for state ${l[0]}` : `is for ${said(l[1])}`;
    says.className = "verdict no";
    says.textContent = `That line ${why}. You are in state ${state} and you see ${said(seen)}, so it does not apply, and nothing has changed.`;
    return;
  }
  m.run(1);
  show();
  says.className = "verdict";
  const did = `You ${l[2] === seen ? "left the square as it was" : `wrote ${said(l[2])}`} and moved ${l[3] === LEFT ? "left" : "right"}. `;
  if (!m.stopped) { says.textContent = `${did}Now you are in state ${m.state} and you see ${said(m.seen)}.`; return; }
  says.className = "verdict yes";
  says.textContent = `${did}State 2 has no lines, so you have stopped, after ${m.steps} steps${slips ? ` and ${slips} wrong ${slips === 1 ? "line" : "lines"}` : ""}. `
    + `The tape said ${NAMES[m.was]} in binary, and now it says ${NAMES[number()]}. You have added one, and no line told you so.`;
}
lines.replaceChildren(...ADD_ONE.map((l) => {
  const li = document.createElement("li"), b = document.createElement("button");
  b.type = "button";
  b.innerHTML = `<span>In state <b>${l[0]}</b>, seeing <b>${sign(l[1])}</b></span> <span>write <b>${sign(l[2])}</b>, move ${l[3] === LEFT ? "left" : "right"}, go on in state <b>${l[4]}</b></span>`;
  b.onclick = () => pick(l);
  li.append(b);
  return li;
}));
again.onclick = () => { turn++; fresh(); };
addEventListener("resize", show);
fresh();
