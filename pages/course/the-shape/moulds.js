// A potter's shop at night, lit by the mouth of the kiln. One mould has
// made every jar on the shelf, and each jar is of a different clay. The
// blue rod on the bench is the measure they are held against.
import { Drawing, rgb, mix, round, clamp } from "../pastel.js";

const FIRE = rgb("#ffd21f"), EMBER = rgb("#f07a26"), DARK = rgb("#1f131c");
const CLAYS = ["#c9603a", "#ead9b2", "#4b3a40", "#d99a45", "#8f8f6a", "#a33f35", "#e8b48a", "#6b4a58"].map(rgb);

export default function moulds({ scale = 1 } = {}) {
  const d = new Drawing(1200, 800, { seed: 24, scale, paper: "#e2caa4" });
  const FX = 205, FY = 505;
  const near = (x, y) => clamp(1.1 - Math.hypot((x - FX) / 960, (y - FY) / 700));
  const warm = (c, x, y, r) => mix(mix(DARK, c, clamp(0.22 + near(x, y) * 1.05)), EMBER, clamp(near(x, y) - 0.62) * 0.9 + (r() - 0.5) * 0.06);

  const wall = (x, y, r) => warm(rgb("#8a4a42"), x, y, r);
  d.fill([[0, 0], [1200, 0], [1200, 680], [0, 680]], { angle: 77, width: 26, length: 170, pressure: 1.05, colour: wall });
  d.fill([[0, 0], [1200, 0], [1200, 680], [0, 680]], { angle: 60, width: 13, spacing: 25, length: 80, pressure: 0.62, colour: (x, y, r) => mix(wall(x, y, r), rgb("#a86468"), 0.28) });
  d.fill([[0, 668], [1200, 668], [1200, 800], [0, 800]], { angle: 3, width: 20, length: 170, pressure: 1.1, colour: (x, y, r) => warm(rgb("#93583a"), x, y, r) });

  // The kiln, a brick dome with a mouth of fire.
  const dome = round([[-40, 700], [-30, 420], [60, 270], [205, 222], [350, 275], [430, 420], [440, 700]]);
  d.fill(dome, { angle: 84, width: 21, length: 90, pressure: 1.25, colour: (x, y, r) => mix(rgb("#3a1f24"), rgb("#a04c34"), clamp(1.15 - Math.hypot(x - FX, y - FY) / 330) + (r() - 0.5) * 0.16) });
  for (let row = 0; row < 4; row++) {
    const k = 158 + row * 21;
    d.line(Array.from({ length: 9 }, (_, i) => { const a = Math.PI * (1.1 + (i / 8) * 0.8); return [FX + Math.cos(a) * k, 545 + Math.sin(a) * k * 1.06]; }), { colour: "#4a2628", width: 4, pressure: 0.85 });
  }
  const mouth = [[92, 690], [92, 520], [118, 440], [205, 396], [292, 440], [318, 520], [318, 690]];
  d.fill(mouth, { angle: 86, width: 20, length: 90, pressure: 1.35, edge: 1, colour: (x, y, r) => mix(mix(rgb("#fff6cf"), FIRE, clamp(Math.hypot((x - FX) / 90, (y - 610) / 120))), EMBER, clamp(Math.hypot((x - FX) / 130, (y - 600) / 200) - 0.55) * 1.6 + r() * 0.12) });
  for (let i = 0; i < 12; i++) { const x = 112 + i * 17, h = 70 + d.random() * 100; d.line([[x, 688], [x + 9, 688 - h * 0.5], [x - 4, 688 - h]], { colour: i % 3 ? "#ff9b25" : "#fff3b8", width: 13, pressure: 1.05, taper: 0.7 }); }
  d.line([[84, 694], [84, 520], [112, 434], [205, 386], [298, 434], [326, 520], [326, 694]], { colour: "#2a161c", width: 13, pressure: 1.3 });
  // Firelight on the floor.
  d.fill([[92, 694], [318, 694], [640, 800], [20, 800]], { angle: 5, width: 16, length: 110, pressure: 1.05, colour: (x, y, r) => mix(FIRE, EMBER, clamp((y - 700) / 130) + r() * 0.35) });

  // A jar: one outline, any clay. The fire lights its left side.
  const OUT = [[0.16, -1], [0.2, -0.93], [0.13, -0.84], [0.17, -0.72], [0.36, -0.55], [0.38, -0.38], [0.26, -0.14], [0.17, -0.03], [0.2, 0]];
  const outline = (x, y, h) => [...OUT.map(([a, b]) => [x + a * h, y + b * h]), ...[...OUT].reverse().map(([a, b]) => [x - a * h, y + b * h])];
  const jar = (x, y, h, clay) => {
    d.fill(outline(x, y, h), { angle: 88, width: h * 0.085, length: h * 0.7, pressure: 1.4, edge: 1, colour: (px, py, r) => {
      const u = (px - x) / (h * 0.38);
      return mix(mix(clay, FIRE, clamp(-u - 0.45) * 0.7), DARK, clamp(u * 0.6 + 0.3 - near(x, y) * 0.25) + (r() - 0.5) * 0.1); } });
    d.line([[x - h * 0.33, y - h * 0.58], [x, y - h * 0.55], [x + h * 0.33, y - h * 0.58]], { colour: mix(clay, DARK, 0.6), width: h * 0.03, pressure: 1 });
    d.line([[x - h * 0.13, y - h * 0.8], [x - h * 0.33, y - h * 0.56], [x - h * 0.35, y - h * 0.38], [x - h * 0.22, y - h * 0.12]], { colour: mix(clay, rgb("#ffe48a"), 0.75), width: h * 0.045, pressure: 1.05, taper: 0.4 });
  };
  // A shelf of them.
  const y = 296;
  d.fill([[520, y], [1200, y], [1200, y + 46], [530, y + 28]], { angle: 1, width: 12, length: 150, pressure: 1.1, colour: (px, py, r) => mix(DARK, wall(px, py, r), 0.4) });
  for (let i = 0; i < 2; i++) d.line([[500, y + 5 + i * 9], [1200, y + 5 + i * 9]], { colour: i ? "#4a2826" : "#d98f48", width: 11, pressure: 1.3, curve: false });
  [0, 1, 2, 3, 4].forEach((i) => jar(590 + i * 136, y, 176, CLAYS[[1, 0, 2, 3, 4][i]]));

  // The bench, with the open mould, a wet jar between its halves, and clay.
  d.fill([[500, 640], [1200, 640], [1200, 676], [488, 676]], { angle: 1, width: 13, length: 170, pressure: 1.3, colour: (x, y, r) => warm(rgb("#d98d4e"), x, y, r) });
  d.fill([[500, 676], [1200, 676], [1200, 706], [500, 706]], { angle: 1, width: 12, length: 150, pressure: 1.3, colour: "#2c1a20" });
  for (const x of [540, 1120]) d.fill([[x, 704], [x + 34, 704], [x + 30, 800], [x + 4, 800]], { angle: 88, width: 12, length: 90, pressure: 1.3, colour: "#352026" });
  const H = 176, Y = 642;
  const half = (x, side) => {
    const w = 92;
    d.fill([[x, Y - H - 14], [x + side * w, Y - H - 14], [x + side * w, Y], [x, Y]], { angle: 86, width: 13, length: 90, pressure: 1.4, edge: 1, colour: (px, py, r) => mix(rgb("#f3dcae"), rgb("#a3745c"), clamp((px - 800) / 620) + (r() - 0.5) * 0.12) });
    d.fill([[x, Y - H], ...OUT.map(([a, b]) => [x + side * a * H, Y + b * H - 4]), [x, Y - 4]], { angle: 88, width: 9, length: 70, pressure: 1.45, edge: 1, colour: (px, py, r) => mix(rgb("#2a161e"), rgb("#6a3a38"), r() * 0.6) });
  };
  half(1104, 1); half(872, -1);
  jar(1006, Y, H, CLAYS[0]);

  // The potter, bent to the work, seen from the side.
  const wool = (x, y, r) => mix(rgb("#22141c"), rgb("#94483a"), clamp((690 - x) / 120) + (r() - 0.5) * 0.1);
  d.fill(round([[572, 470], [606, 414], [656, 404], [694, 440], [704, 520], [694, 642], [574, 648], [560, 560]]), { angle: 82, width: 15, length: 95, pressure: 1.35, colour: wool });
  d.fill([[568, 640], [698, 640], [716, 792], [560, 792]], { angle: 88, width: 15, length: 100, pressure: 1.35, colour: (x, y, r) => mix(rgb("#1d1119"), rgb("#6d3732"), clamp((640 - x) / 90) + r() * 0.1) });
  for (let i = 0; i < 2; i++) d.line([[672, 446], [724, 540], [800, 588], [892, 572]], { colour: i ? "#d58a58" : "#a85f42", width: 27 - i * 9, pressure: 1.35, taper: 0.05 });
  d.line([[668, 440], [716, 524]], { colour: "#7a3a34", width: 42, pressure: 1.35 });
  const skin = (x, y, r) => mix(rgb("#ffc070"), rgb("#8a4632"), clamp((x - 640) / 66) + (r() - 0.5) * 0.12);
  d.line([[656, 412], [666, 388]], { colour: "#a85a3e", width: 24, pressure: 1.35 });
  d.fill(round([[640, 340], [670, 322], [702, 332], [714, 356], [728, 374], [714, 382], [708, 402], [676, 408], [646, 390]]), { angle: 70, width: 9, length: 32, pressure: 1.4, edge: 1, colour: skin });
  d.fill(round([[634, 396], [626, 356], [640, 324], [676, 306], [706, 320], [704, 334], [680, 336], [664, 356], [656, 392]]), { angle: 105, width: 8, length: 30, pressure: 1.4, edge: 1, colour: (x, y, r) => mix(rgb("#8a4a2c"), rgb("#2a171c"), clamp((x - 632) / 50) + (r() - 0.5) * 0.2) });
  d.line([[636, 352], [668, 338], [704, 334]], { colour: "#ead0a0", width: 8, pressure: 1.3 });
  d.line([[694, 362], [709, 365]], { colour: "#2a1518", width: 4.5, pressure: 1.3 });
  for (const p of [[[630, 340], [625, 372], [634, 400]], [[602, 420], [570, 474], [560, 556]], [[562, 572], [570, 640], [562, 780]]]) d.line(p, { colour: "#ffb63c", width: 8, pressure: 1.1, wobble: 2, taper: 0.4 });
  d.fill(round([[880, 552], [906, 546], [918, 562], [908, 584], [884, 584]]), { angle: 30, width: 8, length: 18, pressure: 1.4, colour: "#e09a62" });

  for (let i = 0; i < 5; i++) d.line([[922 + (i % 3) * 3, 424 + d.random() * 4], [922 + (i % 3) * 3, 642 + d.random() * 3]], { colour: "#1534c4", width: 9, pressure: 1.4, vary: 0.05, taper: 0.02 });
  return d;
}
