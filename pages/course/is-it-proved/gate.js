// A hill of proofs that nobody has read, higher than a house, and one small
// lit gatehouse that every sheet has to pass. The keeper reads one sheet at
// a time. The door is blue.
import { Drawing, rgb, mix, round, clamp } from "../pastel.js";

const DARK = rgb("#1d1626"), GLOW = rgb("#ffb52e");

export default function gate({ scale = 1 } = {}) {
  const d = new Drawing(1200, 800, { seed: 2026, scale, paper: "#d8c7b0" });
  const lamp = (x, y) => clamp(1 - Math.hypot(x - 900, (y - 610) * 1.25) / 430);
  const sky = (x, y, r) => mix(mix(DARK, rgb("#7b4152"), clamp((y - 200) / 560) * 0.9 + (r() - 0.5) * 0.08), rgb("#c9713a"), lamp(x, y) ** 2 * 0.6);
  d.fill([[0, 0], [1200, 0], [1200, 720], [0, 720]], { angle: -32, width: 28, length: 200, pressure: 1, colour: sky });
  d.fill([[0, 0], [1200, 0], [1200, 560], [0, 560]], { angle: -24, width: 13, spacing: 32, length: 100, pressure: 0.6, colour: (x, y, r) => mix(sky(x, y, r), rgb("#6a4c7c"), 0.5) });
  d.fill([[0, 700], [1200, 690], [1200, 800], [0, 800]], { angle: 2, width: 22, length: 190, pressure: 1.15, colour: (x, y, r) => mix(rgb("#21161c"), rgb("#b8692c"), lamp(x, y) * 0.75 + r() * 0.07) });

  // The hill: first its dark body, then the sheets, back to front.
  const top = (x) => 705 - 590 * Math.exp(-(((x - 235) / 270) ** 2)) - 26 * Math.sin(x / 47) * Math.exp(-(((x - 235) / 300) ** 2));
  const ridge = [];
  for (let x = -10; x <= 730; x += 20) ridge.push([x, top(x)]);
  d.fill([...ridge, [730, 740], [-10, 740]], { angle: 58, width: 22, length: 130, pressure: 1.2, colour: (x, y, r) => mix(rgb("#2b2029"), rgb("#6b4a48"), r() * 0.7) });
  const sheet = (x, y, w, turn, tone, lines = 3) => {
    const c = Math.cos(turn), s = Math.sin(turn), h = w * 1.3;
    const at = (u, v) => [x + (u * w) * c - (v * h) * s, y + (u * w) * s + (v * h) * c];
    d.fill([at(-0.5, -0.5), at(0.5, -0.5), at(0.5, 0.5), at(-0.5, 0.5)], { angle: (turn * 180) / Math.PI + 88, width: Math.max(5, w * 0.24), length: 70, pressure: 1.25, edge: 1, colour: (a, b, r) => mix(tone, [0.1, 0.07, 0.1], r() * 0.16) });
    for (let i = 0; i < lines; i++) d.line([at(-0.33, -0.28 + i * 0.22), at(0.33 - d.random() * 0.25, -0.28 + i * 0.22)], { colour: mix(tone, rgb("#2a1c22"), 0.62), width: 2.6, pressure: 0.95 });
  };
  const r = d.random, sheets = [];
  for (let i = 0; i < 250; i++) {
    const x = r() * 700, h = top(x), y = h + r() ** 0.8 * (712 - h);
    if (y < 716) sheets.push([x, y]);
  }
  sheets.sort((a, b) => a[1] - b[1]);
  for (const [x, y] of sheets) {
    const near = lamp(x, y), side = clamp((x - 60) / 560);
    sheet(x, y, 34 + 20 * clamp(y / 700), (r() - 0.5) * 2.2, mix(mix(rgb("#6d5b69"), rgb("#cdb9a2"), side * 0.75 + r() * 0.22), rgb("#ffdf8e"), near * 1.3 > 1 ? 1 : near * 1.3));
  }
  // More keep falling out of the dark.
  for (const [x, y, t] of [[330, 60, 0.5], [420, 118, -0.7], [250, 34, 1.1], [505, 200, 0.3], [150, 40, -0.4], [560, 92, 0.9], [92, 104, 0.8], [610, 268, -0.5]]) sheet(x, y, 34, t, mix(rgb("#8d7a80"), rgb("#e6d3b2"), r() * 0.8), 2);

  // The gatehouse and its lamplight on the ground.
  d.fill([[800, 712], [1010, 712], [1130, 790], [690, 790]], { angle: 4, width: 15, length: 110, pressure: 1.05, colour: (x, y, q) => mix(rgb("#ffcf3a"), rgb("#d9822b"), clamp(Math.abs(x - 905) / 230) + q() * 0.12) });
  d.fill([[822, 520], [1010, 520], [1010, 712], [822, 712]], { angle: 87, width: 17, length: 110, pressure: 1.25, edge: 1, colour: (x, y, q) => mix(rgb("#2c1a20"), rgb("#6a3b2c"), q() * 0.8) });
  d.fill([[796, 526], [914, 446], [1038, 526]], { angle: 10, width: 14, length: 100, pressure: 1.25, colour: (x, y, q) => mix(rgb("#36191f"), rgb("#93432f"), q()) });
  d.fill([[882, 556], [994, 556], [994, 672], [882, 672]], { angle: 84, width: 13, length: 70, pressure: 1.35, edge: 1, colour: (x, y, q) => mix(rgb("#fff3b4"), GLOW, clamp(Math.hypot(x - 940, y - 580) / 100) * 0.8 + q() * 0.12) });
  // The keeper, bent over one sheet.
  d.fill(round([[952, 610], [976, 606], [988, 636], [990, 672], [938, 672], [944, 636]]), { angle: 78, width: 9, length: 50, pressure: 1.4, colour: (x, y, q) => mix(rgb("#170f16"), rgb("#58302c"), q() * 0.6) });
  d.fill(round([[948, 588], [962, 582], [971, 594], [964, 608], [950, 606]]), { angle: 50, width: 6, length: 16, pressure: 1.4, colour: "#c97f49" });
  d.line([[952, 582], [966, 580], [973, 592]], { colour: "#2a1a1c", width: 7, pressure: 1.35 });
  d.line([[948, 630], [930, 640], [920, 634]], { colour: "#2a171a", width: 8, pressure: 1.35 });
  d.line([[878, 674], [998, 674]], { colour: "#3a2020", width: 10, pressure: 1.4, curve: false });
  sheet(912, 634, 26, -0.25, rgb("#fffbe6"), 3);
  d.line([[938, 556], [938, 566]], { colour: "#3a2020", width: 3, pressure: 1.2 });
  d.line([[926, 570], [950, 570]], { colour: "#fffdf0", width: 11, pressure: 1.4 });

  // The people who bring the sheets, in a line from the hill.
  for (const [x, y, s] of [[640, 742, 1], [716, 738, 1.04], [782, 741, 1.02]]) {
    d.fill([[x - 13 * s, y - 40], [x + 11 * s, y - 40], [x + 16 * s, y + 6], [x + 5 * s, y + 6], [x, y - 16], [x - 8 * s, y + 8], [x - 19 * s, y + 8]], { angle: 85, width: 7, pressure: 1.35, colour: "#140d13" });
    d.fill(round([[x - 14 * s, y - 88], [x + 8 * s, y - 90], [x + 14 * s, y - 60], [x + 12 * s, y - 34], [x - 14 * s, y - 34]]), { angle: 82, width: 8, pressure: 1.35, colour: (a, b, q) => mix(rgb("#1a1118"), rgb("#6b3530"), q() * 0.5) });
    d.fill(round([[x - 7, y - 112], [x + 7, y - 114], [x + 12, y - 101], [x + 3, y - 90], [x - 8, y - 95]]), { angle: 50, width: 6, length: 16, pressure: 1.35, colour: "#a5663f" });
    d.line([[x + 13 * s, y - 86], [x + 15 * s, y - 60], [x + 13 * s, y - 38]], { colour: "#ffb52e", width: 4, pressure: 1.05 });
    for (let i = 0; i < 6; i++) d.line([[x + 14, y - 48 - i * 6], [x + 44, y - 50 - i * 6]], { colour: i % 2 ? "#ffe9b0" : "#d9b577", width: 7, pressure: 1.3 });
    d.line([[x - 2, y - 76], [x + 10, y - 50], [x + 28, y - 45]], { colour: "#2a171a", width: 8, pressure: 1.35 });
  }
  // The door.
  d.fill([[836, 556], [866, 556], [866, 712], [836, 712]], { angle: 89, width: 11, length: 170, pressure: 1.45, edge: 1, vary: 0.05, colour: "#1534c4" });
  return d;
}
