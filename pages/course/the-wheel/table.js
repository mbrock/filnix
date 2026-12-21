// A table laid for a dispute. The two chairs face each other over one
// candle and a sheet of paper, and the blue pen stands between them.
import { Drawing, rgb, mix, round, clamp } from "../pastel.js";

const FLAME = [600, 338], LAMP = rgb("#ffd21f"), DARK = rgb("#1c131a");

export default function table({ scale = 1 } = {}) {
  const d = new Drawing(1200, 800, { seed: 23, scale, paper: "#ead9b8" });
  const near = (x, y) => clamp(1 - Math.hypot(x - FLAME[0], (y - FLAME[1]) * 1.1) / 640);
  const wall = (x, y, r) => {
    const t = near(x, y) + (r() - 0.5) * 0.09;
    return t < 0.5 ? mix(DARK, rgb("#6e3232"), t / 0.5) : t < 0.82 ? mix(rgb("#6e3232"), rgb("#d9802f"), (t - 0.5) / 0.32) : mix(rgb("#d9802f"), LAMP, (t - 0.82) / 0.18);
  };
  // The wall, in strokes that go round the flame.
  for (let r = 24; r < 800; r += 15) {
    const n = Math.max(5, Math.round((2 * Math.PI * r) / 130));
    for (let i = 0, a = d.random() * 6; i < n; i++, a += (2 * Math.PI) / n) {
      const p = [0, 0.5, 1.08].map((k) => { const b = a + (k * 2 * Math.PI) / n; return [FLAME[0] + r * Math.cos(b), FLAME[1] + r * Math.sin(b)]; });
      if (p.every(([x, y]) => x < -30 || x > 1230 || y < -30 || y > 700)) continue;
      d.line(p, { colour: wall, width: 23, pressure: 1.04 });
    }
  }
  // The floor.
  d.fill([[0, 668], [1200, 668], [1210, 830], [-10, 830]], { angle: 2, width: 19, length: 190, pressure: 1.2, colour: (x, y, r) => mix(rgb("#191116"), rgb("#5a2f24"), clamp(1 - Math.abs(x - 600) / 640) * 0.7 + r() * 0.12) });

  // Beyond each chair lies its shadow, bounded by the light that just
  // passes over its back.
  const flip = (left) => ([x, y]) => (left ? [x, y] : [1200 - x, y]);
  for (const left of [true, false]) {
    const f = flip(left);
    d.fill([[222, 200], [100, 150], [-10, 104], [-10, 672], [232, 672], [226, 440]].map(f), { angle: left ? 24 : 156, width: 21, length: 170, pressure: 1.1, colour: (x, y, r) => mix(rgb("#140d14"), rgb("#33202a"), r()) });
  }

  // The chairs: high backs, the edge toward the candle lit.
  for (const left of [true, false]) {
    const f = flip(left), wood = (x, y, r) => mix(rgb("#23151a"), rgb("#6d3423"), r() * 0.45);
    const up = left ? 86 : 94;
    d.fill([[206, 226], [240, 218], [262, 560], [228, 566]].map(f), { angle: up, width: 14, length: 150, pressure: 1.35, edge: 1, colour: wood });
    d.fill(round([[202, 226], [208, 200], [232, 190], [246, 214], [242, 232]].map(f)), { angle: 30, width: 10, length: 40, pressure: 1.35, colour: wood });
    d.fill([[222, 540], [392, 540], [396, 574], [224, 578]].map(f), { angle: 1, width: 13, length: 120, pressure: 1.35, edge: 1, colour: wood });
    d.fill([[238, 516], [386, 518], [392, 542], [238, 542]].map(f), { angle: 2, width: 11, length: 90, pressure: 1.3, colour: (x, y, r) => mix(rgb("#8c2f2a"), rgb("#d8672f"), clamp(1 - Math.abs(Math.abs(x - 600) - 210) / 160) * 0.9 + (r() - 0.5) * 0.15) });
    for (const [x0, x1] of [[232, 226], [376, 384]]) d.fill([[x0 - 9, 574], [x0 + 11, 574], [x1 + 9, 738], [x1 - 9, 738]].map(f), { angle: 90, width: 10, length: 120, pressure: 1.35, edge: 1, colour: wood });
    d.line([[238, 676], [378, 676]].map(f), { colour: "#3d2020", width: 11, pressure: 1.3 });
    d.line([[245, 222], [254, 370], [265, 512]].map(f), { colour: LAMP, width: 7, pressure: 1.1 });
    d.line([[250, 517], [384, 519]].map(f), { colour: "#ffc04a", width: 6, pressure: 1 });
  }

  // The table.
  d.fill([[436, 500], [482, 500], [474, 744], [448, 744]], { angle: 89, width: 15, pressure: 1.35, colour: "#1f1418" });
  d.fill([[718, 500], [764, 500], [752, 744], [726, 744]], { angle: 89, width: 15, pressure: 1.35, colour: "#1f1418" });
  d.fill([[460, 690], [740, 690], [740, 710], [460, 710]], { angle: 0, width: 12, pressure: 1.3, colour: "#2c1a1b" });
  d.fill([[352, 470], [848, 470], [856, 510], [344, 510]], { angle: 1, width: 14, length: 150, pressure: 1.35, edge: 1, colour: (x, y, r) => mix(rgb("#6a321f"), rgb("#e39433"), clamp(1 - Math.abs(x - 600) / 250) * (y < 488 ? 1 : 0.35) + (r() - 0.5) * 0.12) });

  // Two sheets, one before each chair, with a few lines begun.
  for (const left of [true, false]) {
    const f = flip(left);
    d.fill([[424, 474], [470, 452], [560, 456], [530, 480]].map(f), { angle: left ? 4 : 176, width: 9, length: 70, pressure: 1.35, edge: 1, colour: (x, y, r) => mix(rgb("#fff6d6"), rgb("#ffdf83"), r() * 0.6) });
    for (let i = 0; i < 3; i++) d.line([[458 + i * 5 - 6 * i, 460 + i * 6], [528 - i * 9, 462 + i * 6]].map(f), { colour: "#8a5a3a", width: 2.6, pressure: 0.9 });
  }

  // The candle.
  d.fill([[572, 470], [628, 470], [620, 456], [580, 456]], { angle: 0, width: 9, pressure: 1.3, colour: "#4a2a1c" });
  d.fill([[586, 372], [614, 370], [616, 458], [584, 458]], { angle: 90, width: 9, length: 80, pressure: 1.35, edge: 1, colour: (x, y, r) => mix(rgb("#fff1c4"), rgb("#f0a848"), clamp((y - 370) / 120) + r() * 0.15) });
  for (const [w, top, c] of [[26, 296, LAMP], [20, 304, rgb("#ffe978")], [12, 318, rgb("#fffbe6")]])
    for (const s of [-1, 0, 1]) d.line([[600 + s * w * 0.32, 362], [600 + s * w * 0.42, 342], [600 + s * 2, top + Math.abs(s) * 14]], { colour: c, width: w * 0.6, pressure: 1.4, taper: 0.5, vary: 0.02 });
  d.line([[600, 372], [600, 352]], { colour: "#4a2418", width: 4, pressure: 1.2 });

  // The pen, upright in its ink, between the two of them.
  d.fill(round([[672, 474], [668, 454], [684, 446], [704, 446], [718, 454], [714, 474]]), { angle: 0, width: 8, pressure: 1.4, colour: "#1f1418" });
  for (let i = 0; i < 4; i++) d.line([[688 + i * 3, 446], [688 + i * 3, 262 - i * 5]], { colour: "#1534c4", width: 8, pressure: 1.4, vary: 0.04, taper: 0.02 });
  return d;
}
