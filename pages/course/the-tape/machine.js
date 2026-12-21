// The machines of the chapter, as Tape.v defines them. A line is [state,
// seen, written, way, next], with symbols BLANK, 0 and 1, and a machine
// stops when it has no line for what it sees.
export const BLANK = 2, LEFT = -1, RIGHT = 1;
const B = BLANK, L = LEFT, R = RIGHT;

export const ADD_ONE = [[0, 0, 0, R, 0], [0, 1, 1, R, 0], [0, B, B, L, 1], [1, 1, 0, L, 1], [1, 0, 1, L, 2], [1, B, 1, L, 2]];
export const PACER = [[0, 1, 1, R, 0], [0, B, 1, L, 1], [1, 1, 1, L, 1], [1, B, 1, R, 0]];
export const BUSY = [[0, B, 1, R, 1], [0, 1, 1, L, 1], [1, B, 1, L, 0], [1, 1, B, L, 2], [2, B, 1, R, 4], [2, 1, 1, L, 3], [3, B, 1, R, 3], [3, 1, B, R, 0]];
// Marxen and Buntrock's machine, and the Antihydra (bbchallenge.org).
export const FIVE = [[0, B, 1, R, 1], [0, 1, 1, L, 2], [1, B, 1, R, 2], [1, 1, 1, R, 1], [2, B, 1, R, 3], [2, 1, B, L, 4], [3, B, 1, L, 0], [3, 1, 1, L, 3], [4, B, 1, R, 5], [4, 1, B, L, 0]];
export const HYDRA = [[0, B, 1, R, 1], [0, 1, 1, R, 0], [1, B, B, L, 2], [1, 1, 1, L, 4], [2, B, 1, L, 3], [2, 1, 1, L, 2], [3, B, 1, L, 0], [3, 1, B, L, 1], [4, B, 1, L, 5], [4, 1, 1, R, 4], [5, 1, B, R, 0]];

const SIZE = 1 << 20;

export class Machine {
  constructor(lines, word = []) {
    this.lines = lines;
    this.tape = new Uint8Array(SIZE).fill(BLANK);
    this.tape.set(word, SIZE / 2);
    Object.assign(this, { at: SIZE / 2, state: 0, steps: 0, low: SIZE / 2, high: SIZE / 2 + Math.max(0, word.length - 1) });
    this.find = Array(24).fill(null); // by state and symbol, the first line that fits
    for (const l of lines) this.find[l[0] * 3 + l[1]] ??= l;
    this.packed = Int32Array.from(this.find.flatMap((l) => (l ? [l[2], l[3], l[4] * 3] : [-1, 0, 0])));
  }
  get seen() { return this.tape[this.at]; }
  get line() { return this.find[this.state * 3 + this.seen]; }
  get stopped() { return !this.line; }
  // Up to n steps, fewer when it stops first.
  run(n) {
    const { tape, packed } = this;
    let { at, low, high } = this, q = this.state * 3, i = 0;
    for (; i < n; i++) {
      const k = (q + tape[at]) * 3, w = packed[k];
      if (w < 0 || at < 2 || at > SIZE - 3) break;
      tape[at] = w;
      at += packed[k + 1];
      q = packed[k + 2];
      if (at < low) low = at; else if (at > high) high = at;
    }
    Object.assign(this, { at, low, high, state: q / 3, steps: this.steps + i });
    return i;
  }
  count(symbol) { let n = 0; for (let i = this.low; i <= this.high; i++) if (this.tape[i] === symbol) n++; return n; }
}

export const said = (s) => (s === BLANK ? "a blank square" : `a ${s}`);
export const sign = (s) => (s === BLANK ? "blank" : String(s));

// The squares around the eye. The one it is on is marked.
export function showTape(box, m, wide) {
  const half = wide >> 1;
  box.replaceChildren(...Array.from({ length: wide }, (_, i) => {
    const s = m.tape[m.at - half + i], e = document.createElement("span");
    e.textContent = s === BLANK ? "" : s;
    if (i === half) e.className = "eye";
    return e;
  }));
  box.setAttribute("aria-label", `The tape. The eye is on ${said(m.seen)}.`);
}
