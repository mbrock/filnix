// Ramon Llull on the mountain of Randa at dusk, turning a great wheel of
// three rings with the sun behind it. The blue upright is the line where
// the letters meet and somebody has to read them.
import { Drawing, rgb, mix, round, clamp } from "../pastel.js";

const SUN = [742, 372], R = 246, LAMP = rgb("#ffd21f");
const TOP = rgb("#33213f"), ROSE = rgb("#a8455a"), FIRE = rgb("#f08a34");
const ring = (r, from = 0, to = 2 * Math.PI, n = 40) =>
  Array.from({ length: n + 1 }, (_, i) => { const a = from + ((to - from) * i) / n; return [SUN[0] + r * Math.sin(a), SUN[1] - r * Math.cos(a)]; });

export default function randa({ scale = 1 } = {}) {
  const d = new Drawing(1200, 800, { seed: 14, scale, paper: "#ecd9b4" });
  const far = (x, y) => Math.hypot(x - SUN[0], (y - SUN[1]) * 1.15);
  const sky = (x, y, r) => {
    const t = clamp(1.14 - far(x, y) / 700 + (r() - 0.5) * 0.12);
    return t < 0.45 ? mix(TOP, ROSE, t / 0.45) : t < 0.78 ? mix(ROSE, FIRE, (t - 0.45) / 0.33) : mix(FIRE, LAMP, (t - 0.78) / 0.22);
  };
  d.fill([[0, 0], [1200, 0], [1200, 560], [0, 560]], { angle: 12, width: 24, length: 210, pressure: 1.02, bend: -0.02, colour: sky });
  // Long low clouds, lit from beneath.
  for (const [x, y, w] of [[40, 128, 330], [150, 156, 260], [930, 92, 250], [1010, 118, 180], [30, 330, 250], [1010, 300, 190]]) {
    d.line([[x, y], [x + w * 0.5, y - 9], [x + w, y + 3]], { colour: "#5c3150", width: 21, pressure: 0.95 });
    d.line([[x + 24, y + 13], [x + w * 0.5, y + 6], [x + w - 18, y + 14]], { colour: "#f0a04a", width: 7, pressure: 0.8 });
  }

  // The sea, and the sun's road on it.
  d.fill([[0, 508], [1210, 508], [1210, 730], [0, 730]], { angle: 1, width: 15, length: 150, pressure: 1.1, colour: (x, y, r) => mix(rgb("#3a2742"), rgb("#c4603f"), clamp(1 - Math.abs(x - SUN[0]) / 560 + (r() - 0.5) * 0.3)) });
  for (let i = 0; i < 46; i++) {
    const y = 514 + d.random() * 150, w = 20 + d.random() * 90, x = SUN[0] + (d.random() - 0.5) * (150 + (y - 510) * 1.8);
    d.line([[x - w / 2, y], [x + w / 2, y + 1]], { colour: mix(LAMP, FIRE, d.random() * 0.7), width: 6, pressure: 0.95 });
  }
  d.fill(round([[0, 516], [90, 478], [190, 470], [300, 494], [390, 514], [200, 522]]), { angle: 14, width: 13, pressure: 1.15, colour: "#4d2c46" });

  // The mountain top: dark, with a thin lit edge.
  const hill = [[0, 640], [150, 624], [330, 640], [540, 652], [742, 640], [930, 654], [1080, 676], [1215, 706], [1215, 840], [-15, 840], [-15, 640]];
  d.fill(hill, { angle: 8, width: 21, length: 150, pressure: 1.3, colour: (x, y, r) => mix(rgb("#17191a"), rgb("#4c4a24"), clamp((700 - y) / 90) * 0.7 + r() * 0.22) });
  for (let i = 0; i < 130; i++) {
    const x = d.random() * 1200, y = 650 + d.random() * 130 + Math.max(0, x - 930) * 0.3, h = 9 + d.random() * 22;
    d.line([[x, y], [x + (d.random() - 0.5) * 12, y - h]], { colour: d.random() < clamp(1 - Math.abs(x - 742) / 520) * 0.6 ? "#c98a2c" : "#2c3020", width: 4.5, pressure: 1 });
  }

  // The post that holds the wheel, and the wheel with the sun in it.
  d.fill([[722, 600], [764, 600], [776, 716], [710, 716]], { angle: 88, width: 12, pressure: 1.3, colour: "#2a1a1a" });
  d.line([[660, 716], [828, 718]], { colour: "#2a1a1a", width: 20, pressure: 1.3 });
  d.fill(ring(R), { angle: 64, width: 19, length: 130, pressure: 1.3, edge: 2, colour: (x, y, r) => mix(rgb("#fff3bd"), rgb("#f2ae3c"), clamp((far(x, y) - 30) / 255 + (r() - 0.5) * 0.2)) });
  // Every second place of each ring is toned, and each ring is turned.
  const rings = [[R - 6, 174, 0.07], [168, 104, 0.31], [98, 42, 0.52]];
  rings.forEach(([out, into, turned], k) => {
    for (let i = 0; i < 9; i++) {
      const a = ((i + turned) * 2 * Math.PI) / 9, b = a + (2 * Math.PI) / 9;
      if (i % 2 === 1) d.fill([...ring(out - 3, a, b, 8), ...ring(into + 3, a, b, 8).reverse()], { angle: 64 + k * 40, width: 10, length: 60, pressure: 0.95, edge: 1, colour: (x, y, r) => mix(rgb("#d9702c"), rgb("#f3a63a"), r() * 0.8) });
      const [p] = ring(out, a, a, 1), [q] = ring(into, a, a, 1);
      d.line([p, q], { colour: "#5a2a22", width: 5, pressure: 1.15, taper: 0.05 });
    }
  });
  for (const r of [R, 171, 101, 40]) for (let i = 0; i < 6; i++)
    d.line(ring(r, i * 1.047 - 0.05, i * 1.047 + 1.1, 9), { colour: "#43201f", width: r === R ? 13 : 8, pressure: 1.2, taper: 0.04 });

  // Llull, his hand on the outer ring.
  const robe = (x, y, r) => mix(rgb("#1d1518"), rgb("#8a4028"), clamp((x - 360) / 210 - 0.25) + (r() - 0.5) * 0.16);
  d.fill(round([[352, 700], [356, 560], [366, 430], [390, 356], [430, 336], [464, 360], [476, 440], [484, 560], [506, 700], [430, 712]]), { angle: 84, width: 17, length: 130, pressure: 1.3, edge: 2, colour: robe });
  d.fill(round([[404, 368], [442, 356], [478, 386], [522, 396], [522, 424], [470, 428], [416, 414]]), { angle: 22, width: 13, length: 80, pressure: 1.3, edge: 1, colour: (x, y, r) => mix(robe(x, y, r), rgb("#b0552c"), 0.28) });
  d.fill(round([[512, 394], [536, 384], [546, 396], [536, 414], [514, 420]]), { angle: 10, width: 8, length: 24, pressure: 1.3, colour: "#c56a3c" });
  for (let i = 0; i < 3; i++) d.line([[522, 392 + i * 8], [548 - i * 3, 390 + i * 8]], { colour: "#6e2f22", width: 3, pressure: 1 });
  // Hood thrown back, head, hair, beard.
  d.fill(round([[370, 352], [396, 322], [446, 326], [460, 350], [420, 372], [382, 374]]), { angle: 20, width: 11, length: 50, pressure: 1.3, colour: (x, y, r) => mix(rgb("#2b1b1c"), rgb("#7a3a28"), r() * 0.6) });
  d.fill(round([[408, 262], [436, 252], [460, 262], [465, 280], [477, 300], [466, 308], [464, 322], [430, 330], [408, 312]]), { angle: 62, width: 9, length: 34, pressure: 1.3, edge: 1, colour: (x, y, r) => mix(rgb("#8a4a34"), rgb("#ffc377"), clamp((x - 412) / 52) + (r() - 0.5) * 0.12) });
  d.fill(round([[396, 262], [418, 238], [450, 240], [464, 258], [438, 264], [426, 288], [420, 316], [398, 306]]), { angle: 108, width: 8, length: 34, pressure: 1.3, colour: (x, y, r) => mix(rgb("#2c1c1e"), rgb("#7e4a35"), r() * 0.6) });
  d.fill(round([[416, 296], [430, 306], [448, 316], [467, 312], [474, 330], [468, 362], [454, 396], [440, 402], [424, 366], [414, 326]]), { angle: 80, width: 8, length: 44, pressure: 1.3, edge: 1, colour: (x, y, r) => mix(rgb("#3a2224"), rgb("#a8603c"), clamp((x - 436) / 44) + (r() - 0.5) * 0.2) });
  d.line([[442, 272], [460, 270]], { colour: "#3a1f1c", width: 5, pressure: 1.2 });
  d.line([[447, 283], [457, 283]], { colour: "#2e1717", width: 4, pressure: 1.2 });
  // The sun along his edge.
  d.line([[474, 440], [482, 560], [502, 694]], { colour: LAMP, width: 6, pressure: 0.95 });

  // The line where the rings are read.
  for (let i = 0; i < 4; i++) d.line([[736 + i * 4, 336], [736 + i * 4, 112]], { colour: "#1534c4", width: 9, pressure: 1.4, vary: 0.04, taper: 0.02 });
  return d;
}
