// The tape as the pictures draw it: a strip of squared paper that follows a
// curve. Each knot is [x, y, ax, ay], a point of the lower edge and the
// vector from there across the paper to the upper edge.
import { rgb, mix } from "../pastel.js";

const at = (k, t) => {
  const i = Math.min(k.length - 2, Math.floor(t)), f = t - i, a = k[i - 1] ?? k[i], b = k[i], c = k[i + 1], e = k[i + 2] ?? c;
  return b.map((_, j) => 0.5 * (2 * b[j] + (c[j] - a[j]) * f + (2 * a[j] - 5 * b[j] + 4 * c[j] - e[j]) * f * f + (3 * b[j] - a[j] - 3 * c[j] + e[j]) * f * f * f));
};

// The corners of the squares along the strip, each about as long as the
// strip is wide there times `long`.
export function squares(knots, long = 1) {
  const cuts = [at(knots, 0)];
  for (let t = 0; t < knots.length - 1; t += 0.004) {
    const p = at(knots, t), q = cuts[cuts.length - 1];
    if (Math.hypot(p[0] - q[0], p[1] - q[1]) >= Math.max(3, Math.hypot(p[2], p[3]) * long)) cuts.push(p);
  }
  return cuts.slice(1).map((b, i) => {
    const a = cuts[i];
    return [[a[0], a[1]], [b[0], b[1]], [b[0] + b[2], b[1] + b[3]], [a[0] + a[2], a[1] + a[3]]];
  });
}

// Lays the strip. `paper` and `ink` are colours or functions of the place,
// and `mark` says what is in the i-th square: 1 a stroke, 0 a dot, or nothing.
export function ribbon(d, knots, { paper, ink = "#5b4038", long = 1, mark = () => null, back = "#2a1a1c" }) {
  const all = squares(knots, long);
  for (const [a, b, c, e] of all) {
    const tall = Math.hypot(e[0] - a[0], e[1] - a[1]);
    const n = Math.max(2, Math.ceil(tall / 7)), w = (tall / n) * 1.75;
    for (let j = 0; j < n; j++) {
      const f = (j + 0.5) / n, p = [a[0] + (e[0] - a[0]) * f, a[1] + (e[1] - a[1]) * f], r = [b[0] + (c[0] - b[0]) * f, b[1] + (c[1] - b[1]) * f];
      d.line([p, r], { colour: paper, width: w, pressure: 1.35, taper: 0.02, curve: false });
    }
  }
  for (const [i, q] of all.entries()) {
    const [a, b, c, e] = q, tall = Math.hypot(e[0] - a[0], e[1] - a[1]);
    d.line([a, b], { colour: back, width: Math.max(1.5, tall * 0.07), pressure: 1, taper: 0.02, curve: false });
    if (tall > 5) d.line([b, c], { colour: ink, width: Math.max(1.4, tall * 0.055), pressure: 1, curve: false });
    const m = mark(i), x = (f, g) => [a[0] + (b[0] - a[0]) * f + (e[0] - a[0]) * g, a[1] + (b[1] - a[1]) * f + (e[1] - a[1]) * g];
    if (m === 1 && tall > 14) d.line([x(0.5, 0.24), x(0.52, 0.78)], { colour: ink, width: tall * 0.11, pressure: 1.2 });
    if (m === 0 && tall > 14) d.line([x(0.4, 0.48), x(0.62, 0.48)], { colour: ink, width: tall * 0.17, pressure: 1.2 });
  }
  return all;
}
export const pale = (light) => (x, y, r) => mix(mix(rgb("#b59a84"), rgb("#fff4d2"), light(x, y)), [1, 1, 1], r() * 0.08);

// A smooth closed outline that passes through each point once.
export const blob = (p) => {
  const n = p.length, k = [...p, ...p, ...p], out = [];
  for (let i = 0; i < n; i++) for (let t = 0; t < 1; t += 0.2) out.push(at(k, n + i + t));
  return out;
};
