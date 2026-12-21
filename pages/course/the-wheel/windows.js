// A street in which every house has twice as many windows as the one
// before it. A watchman has to look at them all, and one is dark.
import { Drawing, rgb, mix, round } from "../pastel.js";

const LAMP = rgb("#ffd21f");
const HOUSES = [[1, 1], [1, 2], [2, 2], [2, 4], [4, 4], [4, 8], [8, 8]]; // columns, rows
const STREET = 634, W = 39, H = 66;

export default function windows({ scale = 1 } = {}) {
  const d = new Drawing(1200, 800, { seed: 31, scale, paper: "#d9c7a6" });
  d.fill([[0, 0], [1200, 0], [1200, 700], [0, 700]], { angle: 118, width: 27, length: 230, pressure: 1.08, colour: (x, y, r) => mix(rgb("#1b1424"), rgb("#5b3550"), Math.min(1, Math.max(0, (y - 80) / 700 + (r() - 0.5) * 0.2))) });
  for (let i = 0; i < 34; i++) { const x = d.random() * 760, y = d.random() * 260; d.line([[x, y], [x + 3, y + 2]], { colour: "#e9d9b0", width: 4, pressure: 0.9 }); }
  // The street, still wet.
  d.fill([[0, STREET - 6], [1200, STREET - 6], [1200, 830], [0, 830]], { angle: 1, width: 18, length: 190, pressure: 1.25, colour: (x, y, r) => mix(rgb("#17111a"), rgb("#3d2a35"), r()) });

  let x = 26;
  const walls = ["#4a2a30", "#3b2f2a", "#54302a", "#33273a", "#4b2c2e", "#3a2b24", "#402533"];
  HOUSES.forEach(([cols, rows], n) => {
    const w = cols * W + 22, top = STREET - rows * H - 34, c = rgb(walls[n]);
    d.fill([[x, top], [x + w, top], [x + w, STREET], [x, STREET]], { angle: 89, width: 17, length: 170, pressure: 1.3, edge: 2, colour: (px, py, r) => mix(mix(c, rgb("#120c14"), 0.3), rgb("#7a4634"), r() * 0.25) });
    if (n < 6) d.fill([[x - 8, top + 4], [x + w / 2, top - 22 - w * 0.17], [x + w + 8, top + 4]], { angle: 10, width: 11, length: 90, pressure: 1.3, colour: (px, py, r) => mix(rgb("#1d1218"), rgb("#5c2c28"), r() * 0.6) });
    else d.line([[x - 8, top], [x + w + 8, top]], { colour: "#24161c", width: 19, pressure: 1.35 });
    for (let row = 0; row < rows; row++) for (let col = 0; col < cols; col++) {
      const l = x + 11 + col * W + 6, t = top + 22 + row * H, dark = n === 6 && col === 5 && row === 2;
      d.fill([[l, t], [l + W - 12, t], [l + W - 12, t + 41], [l, t + 41]], { angle: 88, width: 9, length: 60, pressure: 1.4, edge: 1, colour: dark ? "#08060a" : (px, py, r) => mix(LAMP, r() < 0.5 ? rgb("#ff9e2c") : rgb("#fff2ae"), r() * 0.65) });
      d.line([[l + (W - 12) / 2, t], [l + (W - 12) / 2, t + 41]], { colour: "#3a1f1c", width: 3, pressure: 1.1, curve: false });
      d.line([[l - 3, t + 45], [l + W - 9, t + 45]], { colour: dark ? "#3a1f1c" : "#c9762c", width: 5, pressure: 1 });
    }
    // Its light on the stones.
    for (let i = 0; i < cols * rows * 0.7 + 1; i++) {
      const px = x + 12 + d.random() * (w - 24), y = STREET + 10 + d.random() * Math.min(140, 24 + rows * 17), s = 8 + d.random() * 26;
      d.line([[px - s / 2, y], [px + s / 2, y]], { colour: mix(LAMP, rgb("#d9702c"), 0.25 + d.random() * 0.6), width: 5, pressure: 0.75 });
    }
    x += w + 15;
  });

  // The watchman, standing where the light of the big houses falls.
  for (let i = 0; i < 46; i++) {
    const px = 470 + d.random() * 190, y = 668 + d.random() * 118;
    d.line([[px - 22, y], [px + 22, y + 1]], { colour: mix(rgb("#a8542b"), LAMP, d.random() * 0.6), width: 6, pressure: 0.8 });
  }
  const [mx, my] = [526, 792], S = 0.8, at = (p) => p.map(([x, y]) => [mx + x * S, my + y * S]);
  const coat = (px, py, r) => mix(rgb("#0f0b10"), rgb("#6a3626"), Math.max(0, (px - mx) / 60) + r() * 0.12);
  d.fill(round(at([[-40, 0], [-38, -96], [-26, -150], [4, -166], [32, -148], [40, -90], [46, 0], [0, 8]])), { angle: 86, width: 13, length: 100, pressure: 1.35, edge: 2, colour: coat });
  d.fill(round(at([[-18, -170], [-16, -196], [6, -206], [24, -192], [22, -170], [2, -158]])), { angle: 40, width: 8, length: 30, pressure: 1.35, colour: (px, py, r) => mix(rgb("#5a2e26"), rgb("#f0a860"), Math.max(0, (px - mx + 18) / 26)) });
  d.fill(round(at([[-40, -176], [-22, -214], [2, -228], [18, -212], [26, -200], [-6, -186]])), { angle: 150, width: 9, length: 44, pressure: 1.35, colour: "#130d12" });
  d.line(at([[38, -136], [44, -70], [48, -6]]), { colour: LAMP, width: 5, pressure: 0.95 });
  d.fill(round(at([[24, -128], [58, -118], [74, -106], [66, -94], [28, -100]])), { angle: 15, width: 9, length: 40, pressure: 1.35, colour: "#3b2020" });
  for (let i = 0; i < 4; i++) d.line(at([[66 + i * 4, 6], [66 + i * 4, -236]]), { colour: "#1534c4", width: 8, pressure: 1.4, vary: 0.04, taper: 0.02 });
  return d;
}
