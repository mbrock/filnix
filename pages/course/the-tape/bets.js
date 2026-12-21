// Four machines to bet on. After the bet a machine runs at a speed that
// keeps growing, until it stops or its patience, `enough`, is used up.
import { Machine, PACER, BUSY, FIVE, HYDRA, BLANK, LEFT, sign, showTape } from "./machine.js";

const n = (x) => x.toLocaleString("en-US");
const ALL = [
  { name: "Four lines", lines: PACER, enough: 5e6,
    end: (bet) => `After ${n(5e6)} steps it is still going, and it will never stop. ${bet ? "You lost" : "You won"}, but the running does not show it, since it might have stopped at the next step. The table shows it: only a 0 would stop this machine, and no line writes a 0.` },
  { name: "Eight lines", lines: BUSY },
  { name: "Ten lines", lines: FIVE },
  { name: "Eleven lines", lines: HYDRA, enough: 5e7,
    end: () => `After ${n(5e7)} steps it is still going, and nobody can say who has won. Whether this machine ever stops is an unsolved problem.` },
];
const $ = (id) => document.getElementById(id);
const choose = $("choose"), table = $("does"), strip = $("strip"), count = $("count"), says = $("won");
const buttons = { one: $("one"), twenty: $("twenty"), yes: $("yes"), no: $("no"), reset: $("reset") };
let which, m, going = 0;

function show() {
  showTape(strip, m, innerWidth < 620 ? 11 : 21);
  count.textContent = `${n(m.steps)} ${m.steps === 1 ? "step" : "steps"}, state ${m.state}`;
  for (const td of table.querySelectorAll("td")) td.classList.toggle("now", td.dataset.at === `${m.state} ${m.seen}`);
  for (const k of ["one", "twenty", "yes", "no"]) buttons[k].disabled = !!going || m.stopped;
}
function pick(w) {
  going = 0;
  which = w;
  m = new Machine(w.lines);
  [...choose.children].forEach((b, i) => b.setAttribute("aria-pressed", String(ALL[i] === w)));
  const states = [...new Set(w.lines.map((l) => l[0]))];
  const cell = (q, s) => {
    const l = m.find[q * 3 + s];
    return `<td data-at="${q} ${s}">${l ? `${sign(l[2])}, ${l[3] === LEFT ? "left" : "right"}, ${l[4]}` : "no line"}</td>`;
  };
  table.innerHTML = `<thead><tr><th scope="col">State</th><th scope="col">seeing blank</th><th scope="col">seeing 1</th></tr></thead><tbody>${
    states.map((q) => `<tr><th scope="row">${q}</th>${cell(q, BLANK)}${cell(q, 1)}</tr>`).join("")}</tbody>`;
  says.className = "verdict";
  says.textContent = "The tape is blank. Take a few steps, read the table, and then bet.";
  show();
}
function stopped(bet) {
  says.className = `verdict ${bet === false ? "no" : "yes"}`;
  says.textContent = `It has stopped after ${n(m.steps)} steps, in state ${m.state}, with ${n(m.count(1))} ones on the tape.${
    bet === undefined ? " You saw the end before you bet." : bet ? " You won." : " You lost. It only looked as if it would go on for ever."}`;
}
function walk(k) {
  m.run(k);
  show();
  if (m.stopped) stopped();
  else says.textContent = `It has taken ${n(m.steps)} ${m.steps === 1 ? "step" : "steps"} and has not stopped. Will it?`;
}
function bet(stops) {
  const mine = ++bet.last, begun = performance.now(), from = m.steps, limit = which.enough ?? Infinity;
  going = mine;
  says.className = "verdict";
  says.textContent = `You bet that it ${stops ? "stops" : "never stops"}. It is running, faster and faster.`;
  show();
  const frame = (now) => {
    if (going !== mine) return;
    const goal = Math.min(limit, from + Math.exp(((now - begun) / 1000) * 2.3) * 3), end = performance.now() + 14;
    while (m.steps < goal && !m.stopped && performance.now() < end) m.run(Math.min(200000, Math.ceil(goal - m.steps)));
    if (m.stopped || m.steps >= limit) {
      going = 0;
      show();
      if (m.stopped) stopped(stops); else says.textContent = which.end(stops);
      return;
    }
    show();
    requestAnimationFrame(frame);
  };
  requestAnimationFrame(frame);
}
bet.last = 0;
choose.replaceChildren(...ALL.map((w) => {
  const b = Object.assign(document.createElement("button"), { type: "button", textContent: w.name });
  b.onclick = () => pick(w);
  return b;
}));
buttons.one.onclick = () => walk(1);
buttons.twenty.onclick = () => walk(20);
buttons.yes.onclick = () => bet(true);
buttons.no.onclick = () => bet(false);
buttons.reset.onclick = () => pick(which);
addEventListener("resize", () => { if (!going) show(); });
pick(ALL[0]);
