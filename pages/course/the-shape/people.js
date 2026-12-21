// People in cloaks for the pictures of The shape. A person is a dark mass
// h units tall, standing at (x, foot) and facing right (dir 1) or left,
// with light on the side the scene's light comes from.
import { rgb, mix, round, clamp } from "../pastel.js";

export function cloaked(d, x, foot, h, { dir = 1, light = -1, cloth = "#4a2836", glow = "#ffb938", hair = "#2a1a1c", beard = true, bow = 0 } = {}) {
  const at = ([a, b]) => [x + a * h * dir, foot + b * h];
  const k = h / 300, dark = rgb("#1a1118"), wool = rgb(cloth), lit = rgb(glow);
  const side = (px) => clamp(0.5 + (light * (px - x)) / (h * 0.32));
  const tone = (px, py, r) => mix(mix(dark, wool, 0.12 + side(px) * 0.7), lit, clamp(side(px) - 0.8) * 1.2 + (r() - 0.5) * 0.08);
  // Feet in mid step, then the long cloak, its hem swinging a little.
  for (const [a, b] of [[-0.075, -0.004], [0.075, 0.012]]) {
    d.line([[a * 0.7, -0.12], [a, b - 0.02]].map(at), { colour: "#8a4e34", width: 12 * k, pressure: 1.3, taper: 0.02 });
    d.line([[a - 0.015, b - 0.01], [a + 0.05, b - 0.008]].map(at), { colour: "#4a2822", width: 8 * k, pressure: 1.3, taper: 0.02 });
  }
  d.fill(round([[-0.035, -0.835], [0.045, -0.825], [0.1, -0.76], [0.118, -0.6], [0.108, -0.42], [0.135, -0.2], [0.15, -0.085], [0.02, -0.065], [-0.125, -0.08], [-0.13, -0.28], [-0.15, -0.5], [-0.125, -0.7], [-0.09, -0.8]].map(at)),
    { angle: 88 - 4 * dir, width: 12 * k, length: 95 * k, pressure: 1.35, edge: 2, colour: tone });
  // The end of the cloak is thrown across the chest and over the shoulder.
  d.fill(round([[-0.09, -0.8], [0.02, -0.83], [0.1, -0.6], [0.13, -0.42], [0.09, -0.37], [-0.02, -0.55], [-0.12, -0.68]].map(at)),
    { angle: 90 - 32 * dir, width: 10 * k, length: 80 * k, pressure: 1.25, edge: 2, colour: (px, py, r) => mix(tone(px, py, r), wool, 0.42) });
  // Folds fall from the far shoulder.
  for (const [a, b, c] of [[-0.03, 0.06, 0.1], [-0.07, 0.0, 0.03], [-0.1, -0.08, -0.05]])
    d.line([[a, -0.76], [b, -0.5], [c, -0.12]].map(at), { colour: (px, py, r) => mix(tone(px, py, r), rgb("#d98a5a"), 0.3), width: 4.5 * k, pressure: 0.95 });
  // The head, a little bowed for a listener.
  const H = ([a, b]) => at([a + 0.012 + bow * (-b - 0.84) * 0.5, b + bow * 0.012]);
  const skin = (px, py, r) => mix(rgb("#8a4a34"), rgb("#f3b473"), clamp(side(px) * 0.85 + 0.12) + (r() - 0.5) * 0.12);
  d.line([[0, -0.86], [0.005, -0.8]].map(H), { colour: "#7a402f", width: 17 * k, pressure: 1.3 });
  d.fill(round([[-0.045, -0.96], [0.0, -0.995], [0.04, -0.975], [0.052, -0.935], [0.068, -0.912], [0.052, -0.9], [0.045, -0.868], [0.01, -0.85], [-0.035, -0.875]].map(H)),
    { angle: 70, width: 6.5 * k, length: 26 * k, pressure: 1.35, edge: 1, colour: skin });
  const locks = (px, py, r) => mix(rgb(hair), rgb("#c98a52"), clamp(side(px) - 0.45) * 0.7 + r() * 0.1);
  d.fill(round([[-0.05, -0.88], [-0.06, -0.94], [-0.035, -0.99], [0.01, -1.01], [0.043, -0.985], [0.01, -0.965], [-0.012, -0.93], [-0.018, -0.885]].map(H)),
    { angle: 105, width: 6 * k, length: 24 * k, pressure: 1.35, edge: 1, colour: locks });
  if (beard) d.fill(round([[0.0, -0.9], [0.045, -0.892], [0.062, -0.878], [0.06, -0.835], [0.035, -0.79], [0.012, -0.83]].map(H)),
    { angle: 96, width: 5 * k, length: 24 * k, pressure: 1.35, edge: 1, colour: locks });
  d.line([[0.03, -0.936], [0.047, -0.934]].map(H), { colour: "#2a1616", width: 3.6 * k, pressure: 1.2 });
  // The light along one edge.
  d.line([[light * dir * 0.1, -0.74], [light * dir * 0.128, -0.5], [light * dir * 0.13, -0.3], [light * dir * 0.118, -0.12]].map(at), { colour: glow, width: 5.5 * k, pressure: 1, wobble: 2 * k, taper: 0.4 });
  return at;
}

// A bare arm from the shoulder to a hand, in the same units.
export function arm(d, at, h, joints, { colour = "#c47c4e", sleeve = null } = {}) {
  const k = h / 300, p = joints.map(at);
  for (let i = 0; i < 2; i++) d.line(p, { colour, width: 13 * k, pressure: 1.35, wobble: 1.5 * k, taper: 0.05 });
  if (sleeve) d.line(p.slice(0, 2), { colour: sleeve, width: 24 * k, pressure: 1.35 });
  const [a, b] = p[p.length - 1];
  d.fill(round([[a - 8 * k, b - 6 * k], [a + 7 * k, b - 8 * k], [a + 10 * k, b + 4 * k], [a - 4 * k, b + 8 * k]]), { angle: 30, width: 6 * k, length: 14 * k, pressure: 1.35, colour });
}
