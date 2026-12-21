// Königsberg from the water on the evening of 8 September 1930. Every
// window is lit but one, and that one is the blue.
import { Drawing, rgb, mix, clamp } from "../pastel.js";

const LIT = rgb("#ffd21f"), NIGHT = rgb("#231a2e");

export default function harbour({ scale = 1 } = {}) {
  const d = new Drawing(1200, 800, { seed: 77, scale, paper: "#dcc9ac" });
  const QUAY = 560;
  const sky = (x, y, r) => mix(mix(NIGHT, rgb("#7c4358"), clamp((y - 60) / 330)), rgb("#e08a4a"), clamp((y - 260) / 330) * 0.85 + (r() - 0.5) * 0.06);
  d.fill([[0, 0], [1200, 0], [1200, QUAY], [0, QUAY]], { angle: 11, width: 28, length: 210, pressure: 1, colour: sky });
  d.fill([[0, 0], [1200, 0], [1200, 420], [0, 420]], { angle: 4, width: 14, spacing: 32, length: 110, pressure: 0.6, colour: (x, y, r) => mix(sky(x, y, r), rgb("#a9607a"), 0.35) });
  // Far roofs and the tower of the cathedral.
  const far = (x, y, r) => mix(rgb("#4a2c42"), rgb("#8a4a4c"), r() * 0.6);
  d.fill([[0, 430], [90, 400], [160, 430], [250, 396], [330, 430], [420, 410], [700, 430], [860, 404], [1200, 430], [1200, QUAY], [0, QUAY]], { angle: 86, width: 17, length: 70, pressure: 1.05, colour: far });
  const tower = (x, y, r) => mix(rgb("#33203a"), rgb("#5b3148"), r() * 0.6);
  d.fill([[776, 246], [832, 246], [832, 440], [776, 440]], { angle: 88, width: 16, length: 110, pressure: 1.25, colour: tower });
  d.fill([[772, 250], [804, 128], [836, 250]], { angle: 90, width: 8, length: 60, pressure: 1.3, colour: tower });

  // Tall storehouses with steep gables, side by side on the quay.
  const bricks = ["#54272a", "#6b3428", "#3c2430", "#7a4229", "#4a2a2c", "#5f2e33"].map(rgb);
  const houses = [[-20, 150, 300], [130, 132, 226], [262, 160, 262], [424, 138, 176], [562, 172, 214], [736, 136, 292], [872, 158, 200], [1030, 190, 268]];
  const lit = [];
  houses.forEach(([x, w, top], h) => {
    const c = bricks[h % bricks.length], g = w * 0.72;
    d.fill([[x, top + g], [x + w / 2, top], [x + w, top + g], [x + w, QUAY + 4], [x, QUAY + 4]], { angle: 88, width: 19, length: 140, pressure: 1.22, edge: 1, colour: (px, py, r) => mix(mix(c, rgb("#1c121c"), clamp((QUAY - py) / 520) * 0.6), rgb("#d07a3c"), r() * 0.13) });
    d.line([[x - 4, top + g + 4], [x + w / 2, top - 3], [x + w + 4, top + g + 4]], { colour: "#1d1218", width: 11, pressure: 1.25, curve: false });
    d.line([[x + 1, top + g], [x + 1, QUAY]], { colour: "#1d1218", width: 5, pressure: 1.1 });
    const n = w > 155 ? 3 : 2, gap = w / n;
    for (let y = top + g + 16; y < QUAY - 62; y += 62) for (let i = 0; i < n; i++) lit.push([x + gap * (i + 0.5) - 12, y, 24, 40, h]);
    lit.push([x + w / 2 - 10, top + g * 0.56, 20, 32, h]);
  });
  const dark = lit.findIndex(([x, y, , , h]) => h === 4 && x > 640 && y > 330);
  lit.forEach(([x, y, w, h], i) => {
    if (i === dark) return;
    d.fill([[x, y], [x + w, y], [x + w, y + h], [x, y + h]], { angle: 88, width: 9, length: 60, pressure: 1.4, edge: 1, colour: (px, py, r) => mix(mix(rgb("#fff1b0"), LIT, r()), rgb("#ff9d2e"), clamp((py - y) / h) * 0.5) });
    d.line([[x + w / 2, y], [x + w / 2, y + h]], { colour: "#4a2420", width: 3, pressure: 1.2 });
    d.line([[x, y + h * 0.42], [x + w, y + h * 0.42]], { colour: "#4a2420", width: 3, pressure: 1.2 });
  });

  // The quay, and the water with the windows lying in it.
  d.fill([[0, QUAY], [1200, QUAY], [1200, 594], [0, 594]], { angle: 0, width: 14, length: 180, pressure: 1.25, colour: (x, y, r) => mix(rgb("#2a1a1f"), rgb("#8f5733"), r() * 0.55) });
  d.fill([[0, 592], [1200, 592], [1200, 800], [0, 800]], { angle: 1, width: 20, length: 190, pressure: 1.1, colour: (x, y, r) => mix(rgb("#4d2b3c"), rgb("#1b1522"), clamp((y - 600) / 170) + (r() - 0.5) * 0.12) });
  lit.forEach(([x, y, w], i) => {
    if (i === dark || y < 330) return;
    for (let k = 0; k < 4; k++) {
      const wy = 612 + (QUAY - y) * 0.42 + k * 17 + d.random() * 8, l = w * (0.9 - k * 0.12);
      if (wy < 790) d.line([[x + 2 + d.random() * 9, wy], [x + 2 + l + d.random() * 9, wy + 1]], { colour: mix(LIT, rgb("#d9702a"), 0.2 + k * 0.2), width: 6 - k * 0.8, pressure: 1.05 - k * 0.08 });
    }
  });

  // A steamer has come in. Nobody is on deck.
  const hull = (x, y, r) => mix(rgb("#120d13"), rgb("#4a2c2c"), r() * 0.6);
  d.fill([[96, 640], [470, 640], [440, 714], [130, 714]], { angle: 1, width: 16, length: 150, pressure: 1.35, colour: hull });
  d.line([[92, 641], [474, 641]], { colour: "#d9a066", width: 7, pressure: 1.2 });
  d.fill([[176, 592], [392, 592], [392, 638], [176, 638]], { angle: 90, width: 12, pressure: 1.35, colour: (x, y, r) => mix(rgb("#a58a72"), rgb("#6d4f48"), r()) });
  d.fill([[262, 500], [306, 500], [310, 592], [260, 592]], { angle: 89, width: 12, pressure: 1.35, colour: (x, y, r) => (y < 530 ? rgb("#17111a") : mix(rgb("#8f2f28"), rgb("#b5472f"), r())) });
  for (let x = 196; x < 384; x += 34) d.line([[x, 612], [x + 8, 612]], { colour: "#ffe07a", width: 11, pressure: 1.4 });
  d.line([[136, 640], [136, 520]], { colour: "#1b1218", width: 6, pressure: 1.3 });
  d.line([[430, 640], [430, 530]], { colour: "#1b1218", width: 6, pressure: 1.3 });
  for (let i = 0; i < 5; i++) d.line([[284, 494 - i * 5], [320 + i * 8, 452 - i * 12], [392 + i * 22, 436 - i * 16]], { colour: "#8b6470", width: 17 + i * 3, pressure: 0.62, wobble: 12 });

  // The window nobody is reading by.
  const [x, y, w, h] = lit[dark];
  for (let i = 0; i < 4; i++) d.line([[x + 4 + i * 5.4, y - 4], [x + 4 + i * 5.4, y + h + 5]], { colour: "#1534c4", width: 10, pressure: 1.45, vary: 0.05, taper: 0 });
  return d;
}
