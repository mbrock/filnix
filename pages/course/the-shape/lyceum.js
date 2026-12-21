// The Lyceum near evening. A teacher walks under a colonnade with two
// listeners and stops at three niches in the wall. Nothing stands in them.
// His staff, the blue stroke, is planted before the middle one.
import { Drawing, rgb, mix, round, clamp } from "../pastel.js";
import { cloaked, arm } from "./people.js";

const SUN = rgb("#ffd21f"), CREAM = rgb("#fff3c4"), EMBER = rgb("#f08a2c");

export default function lyceum({ scale = 1 } = {}) {
  const d = new Drawing(1200, 800, { seed: 335, scale, paper: "#ecd9b4" });
  // The walk in perspective: X across, Y down from the eye, Z away.
  const VX = 330, VY = 408, F = 500;
  const P = (X, Y, Z) => [VX + (X * F) / Z, VY + (Y * F) / Z];
  const LEFT = -1.55, WALL = 2.7, FLOOR = 1.45, TOP = -1.75, END = 15;
  const far = (x, y) => clamp(1 - Math.hypot((x - VX) / 900, (y - VY) / 620));

  // Evening beyond the columns: sky, hills, a few dark trees.
  const sky = (x, y, r) => mix(mix(CREAM, SUN, clamp(Math.hypot(x - 300, y - 400) / 260)), EMBER, clamp((Math.hypot(x - 300, y - 400) - 190) / 420) + (r() < 0.1 ? 0.12 : 0));
  d.fill([[0, 0], [500, 0], [500, 480], [0, 480]], { angle: 24, width: 24, length: 170, pressure: 1.15, colour: sky });
  d.fill([[0, 0], [500, 0], [500, 420], [0, 420]], { angle: 12, width: 12, spacing: 24, length: 80, pressure: 0.7, colour: (x, y, r) => mix(sky(x, y, r), [1, 1, 0.92], 0.42) });
  d.fill([[0, 388], [70, 362], [150, 378], [240, 398], [340, 400], [500, 404], [500, 480], [0, 480]], { angle: 6, width: 13, length: 90, pressure: 1.05, colour: (x, y, r) => mix(rgb("#9b4a52"), rgb("#d9793f"), clamp(x / 420) * 0.7 + r() * 0.2) });
  for (const [x, h, w] of [[36, 120, 13], [66, 88, 10], [150, 70, 8], [212, 44, 6]])
    d.fill(round([[x - w, 424], [x - w * 0.8, 424 - h * 0.6], [x, 424 - h], [x + w * 0.8, 424 - h * 0.55], [x + w, 424]]), { angle: 86, width: 8, length: 50, pressure: 1.25, colour: (a, b, r) => mix(rgb("#33302a"), rgb("#6d4a34"), r() * 0.6) });
  d.fill([[0, 424], [380, 420], [380, 520], [0, 640]], { angle: 176, width: 16, length: 120, pressure: 1.1, colour: (x, y, r) => mix(rgb("#a8582f"), rgb("#e0983c"), clamp(x / 380) + (r() - 0.5) * 0.2) });

  // The wall, the ceiling and the floor.
  const wall = (x, y, r) => mix(mix(rgb("#4a2832"), rgb("#a8593f"), clamp(far(x, y) * 1.25 + 0.05)), rgb("#e2894a"), clamp(far(x, y) - 0.6) * 1.3 + (r() - 0.5) * 0.09);
  const wallPart = (z1, z2, y1, y2) => [P(WALL, y1, z1), P(WALL, y1, z2), P(WALL, y2, z2), P(WALL, y2, z1)];
  d.fill(wallPart(1.5, END, TOP, FLOOR), { angle: 80, width: 23, length: 150, pressure: 1.1, colour: wall });
  d.fill(wallPart(1.5, END, TOP, FLOOR), { angle: 62, width: 12, spacing: 23, length: 70, pressure: 0.62, colour: (x, y, r) => mix(wall(x, y, r), rgb("#c47b6a"), 0.3) });
  const stone = (x, y, r) => mix(rgb("#3d2530"), rgb("#a4653f"), clamp(far(x, y) * 1.15) + (r() - 0.5) * 0.1);
  d.fill([P(LEFT - 0.35, FLOOR, 1.7), P(LEFT - 0.35, FLOOR, END), P(WALL, FLOOR, END), P(WALL, FLOOR, 1.5), [1200, 800], [0, 800]], { angle: 3, width: 19, length: 170, pressure: 1.1, colour: stone });

  // Light comes between the columns, over the floor and up the wall.
  const at = [2.05, 3.0, 4.4, 6.5, 9.6, 14], slant = 0.3, thick = 0.33;
  const lit = (x, y, r) => mix(mix(SUN, EMBER, 0.3 + r() * 0.35), rgb("#b9603a"), clamp((x - 640) / 900));
  for (let i = 0; i + 1 < at.length; i++) {
    const a = at[i] + thick, b = at[i + 1], s = (z) => z - slant * (WALL - LEFT) * Math.min(1, z / 4);
    d.fill([P(LEFT, FLOOR, a), P(LEFT, FLOOR, b), P(WALL, FLOOR, Math.max(1.4, s(b))), P(WALL, FLOOR, Math.max(1.3, s(a)))], { angle: 8, width: 14, length: 110, pressure: 1.05, colour: lit });
  }

  // Three niches, and nothing in them.
  for (const [a, b] of [[1.86, 2.42], [2.95, 3.85], [4.75, 6.3]]) {
    const y1 = -0.95, y2 = 0.52;
    const [p, q, s, t] = [P(WALL, y1, a), P(WALL, y1, b), P(WALL, y2, b), P(WALL, y2, a)];
    // Inside: a dark back, a lit side, and a low plinth for whatever comes.
    d.fill([p, q, s, t], { angle: 88, width: 14, length: 90, pressure: 1.4, edge: 1, colour: (x, y, r) => mix(rgb("#1b1018"), rgb("#54293a"), clamp((y - p[1]) / (t[1] - p[1])) * 0.75 + r() * 0.15) });
    const wide = p[0] - q[0];
    const slope = (u, v) => [p[0] + (q[0] - p[0]) * u, (p[1] + (q[1] - p[1]) * u) * (1 - v) + (t[1] + (s[1] - t[1]) * u) * v];
    d.fill([slope(0, 0), slope(0.24, 0.07), slope(0.24, 0.86), slope(0, 1)], { angle: 89, width: 9, length: 90, pressure: 1.35, edge: 1, colour: (x, y, r) => mix(rgb("#ffcf55"), rgb("#d96f35"), clamp((p[0] - x) / (wide * 0.24)) * 0.7 + r() * 0.25) });
    d.fill([slope(0, 1), slope(0.24, 0.86), slope(1, 0.86), slope(1, 1)], { angle: 8, width: 8, length: 70, pressure: 1.35, edge: 1, colour: (x, y, r) => mix(rgb("#8f4738"), rgb("#e08a42"), r() * 0.8) });
    d.fill([slope(0.36, 0.82), slope(0.86, 0.82), slope(0.86, 0.94), slope(0.36, 0.94)], { angle: 6, width: 8, length: 60, pressure: 1.4, edge: 1, colour: (x, y, r) => mix(rgb("#c06a42"), rgb("#f2b45a"), clamp((x - q[0]) / wide) * 0.8 + r() * 0.15) });
    d.line([t, s], { colour: "#ffc552", width: 34 / a, pressure: 1.25, curve: false });
    d.line([p, q], { colour: "#6b3436", width: 26 / a, pressure: 1.2, curve: false });
  }

  // The roof beams.
  d.fill([P(LEFT - 0.4, TOP, 1.2), P(LEFT - 0.4, TOP, END), P(WALL, TOP, END), P(WALL, TOP, 1.2)], { angle: 4, width: 20, length: 150, pressure: 1.2, colour: (x, y, r) => mix(rgb("#22151c"), rgb("#6b3a2c"), clamp(far(x, y) * 0.9 - 0.2) + r() * 0.1) });
  for (const z of [2.1, 2.7, 3.5, 4.6, 6.2, 8.6, 12]) d.line([P(LEFT - 0.2, TOP, z), P(WALL, TOP, z)], { colour: (x, y, r) => mix(rgb("#8a4d30"), rgb("#d98a3c"), clamp(z / 12)), width: 34 / z + 2, pressure: 1.1, curve: false });

  // The columns, dark against the evening, each with a lit edge.
  for (const z of [...at].reverse()) {
    const [x, foot] = P(LEFT, FLOOR, z), [, top] = P(LEFT, TOP, z), w = (thick * F) / z / 2;
    d.fill([[x - w * 0.84, top], [x + w * 0.84, top], [x + w, foot], [x - w, foot]], { angle: 89.5, width: Math.max(4, w * 0.42), length: 150, pressure: 1.3, edge: 1,
      colour: (px, py, r) => mix(rgb("#3a222c"), rgb("#d9854a"), clamp((px - x) / w) * 0.75 + (r() - 0.5) * 0.12) });
    d.line([[x + w * 0.8, top + 3], [x + w * 0.94, foot]], { colour: "#ffcb4e", width: Math.max(2.5, w * 0.2), pressure: 1.2 });
    for (const [y, g] of [[top + w * 0.2, 1.28], [foot, 1.22]]) d.line([[x - w * g, y], [x + w * g, y]], { colour: (px, py, r) => mix(rgb("#5a3030"), rgb("#d98a4a"), r() * 0.5), width: Math.max(4, w * 0.42), pressure: 1.3, curve: false });
  }

  // The listeners, and their shadows coming toward us.
  const shadow = (x, y, s) => d.fill(round([[x - 20 * s, y - 6], [x + 14 * s, y - 10], [x + 78 * s, y + 24 * s], [x + 128 * s, y + 58 * s], [x + 84 * s, y + 62 * s], [x + 26 * s, y + 28 * s]]), { angle: 33, width: 10 * s + 3, length: 80, pressure: 1.1, colour: "#38202a" });
  shadow(425, 612, 0.8); shadow(492, 636, 0.85); shadow(628, 728, 1.35);
  const first = cloaked(d, 425, 612, 226, { cloth: "#8a4a3a", beard: false, bow: 0.35 });
  arm(d, first, 226, [[0.03, -0.66], [0.13, -0.62], [0.085, -0.83]], { colour: "#b06a46", sleeve: "#54302c" });
  cloaked(d, 492, 636, 248, { cloth: "#6a5a34", beard: false, bow: 0.1 });

  // The teacher. One hand opens toward the empty place.
  const here = cloaked(d, 622, 726, 352, { cloth: "#7a3f3c", hair: "#7d6a62" });
  arm(d, here, 352, [[0.03, -0.72], [0.13, -0.64], [0.235, -0.7]], { colour: "#d08a58", sleeve: "#4f2c30" });
  for (let i = 0; i < 7; i++) d.line([[708 + (i % 4) * 3, 436 + d.random() * 5], [708 + (i % 4) * 3, 744 + d.random() * 4]], { colour: "#1534c4", width: 9, pressure: 1.35, vary: 0.05, taper: 0.02 });
  return d;
}
