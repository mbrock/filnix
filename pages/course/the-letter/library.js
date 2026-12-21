// A library whose catalogues are to be catalogued. One place on the shelf
// is empty, and the librarian's pen, the blue stroke, waits over a blank page.
import { Drawing, rgb, mix, round, clamp } from "../pastel.js";

const LAMP = rgb("#ffd21f"), DARK = rgb("#1d1419");
const SPINES = ["#7d2f2b", "#a8542b", "#5b3a4a", "#8a6a3a", "#3f4a3a", "#b98545", "#6b2f3f", "#4a3328", "#93473a", "#c9a368"].map(rgb);

export default function library({ scale = 1 } = {}) {
  const d = new Drawing(1200, 800, { seed: 6, scale, paper: "#e4d4b6" });
  const glow = (x, y) => clamp(1.12 - Math.hypot((x - 800) / 640, (y - 560) / 520));
  const lit = (c, x, y) => mix(mix(DARK, c, 0.3 + glow(x, y) * 0.85), LAMP, clamp(glow(x, y) - 0.62) * 0.7);
  d.fill([[0, 0], [1200, 0], [1200, 800], [0, 800]], { angle: 88, width: 28, length: 220, pressure: 1.05, colour: (x, y) => lit(rgb("#3a2526"), x, y) });

  // Four shelves of spines.
  const tops = [18, 168, 318, 468];
  tops.forEach((top, row) => {
    const foot = top + 132;
    for (let x = 14; x < 1186;) {
      const w = 17 + d.random() * 26, h = 88 + d.random() * 34;
      const gap = row === 2 && x > 408 && x < 452;
      if (gap) {
        d.fill([[x, foot - 118], [x + 46, foot - 118], [x + 46, foot], [x, foot]], { angle: 88, width: 13, pressure: 1.25, colour: "#0c080c" });
        x += 50;
        continue;
      }
      const c = SPINES[(d.random() * SPINES.length) | 0], lean = d.random() < 0.07 ? 9 : 0;
      d.fill([[x + lean, foot - h], [x + w + lean, foot - h + 2], [x + w, foot], [x, foot]],
        { angle: 89, width: Math.max(8, w * 0.45), length: 100, pressure: 1.15, edge: 1, colour: (px, py, r) => lit(mix(c, [1, 0.9, 0.7], r() * 0.13), px, py) });
      if (w > 24) for (const k of [0.2, 0.28, 0.8])
        d.line([[x + 3 + lean * (1 - k), foot - h * (1 - k)], [x + w - 3 + lean * (1 - k), foot - h * (1 - k)]], { colour: (px, py) => lit(rgb("#e8c27a"), px, py), width: 3, pressure: 0.8 });
      x += w + 2.5;
    }
    for (let i = 0; i < 2; i++) d.line([[0, foot + 6 + i * 8], [1200, foot + 6 + i * 8]], { colour: (x, y) => lit(rgb(i ? "#4a2c22" : "#b07a45"), 760, y), width: 11, pressure: 1.1, wobble: 2, curve: false });
  });

  // The ladder, leaning at the gap.
  for (const x of [352, 398]) d.line([[x, 800], [x + 50, 300]], { colour: "#c08a4c", width: 9, pressure: 1.2 });
  for (let i = 0; i < 11; i++) d.line([[356 + i * 4.4, 770 - i * 43], [400 + i * 4.4, 768 - i * 43]], { colour: "#a06c38", width: 7, pressure: 1.15 });

  // Lamplight, table, lamp.
  d.fill(round([[560, 660], [660, 510], [800, 452], [960, 510], [1070, 660]]), { angle: 74, width: 22, spacing: 24, length: 60, pressure: 0.4, colour: (x, y, r) => mix(LAMP, rgb("#ff9a2e"), r() * 0.5) });
  d.fill([[500, 668], [1130, 660], [1200, 716], [1200, 800], [450, 800]], { angle: 2, width: 18, length: 170, pressure: 1.2, colour: (x, y, r) => mix(rgb("#3a2019"), rgb("#d9872f"), clamp(glow(x, y) * 1.05 - 0.12 + (r() - 0.5) * 0.15)) });
  for (let i = 0; i < 3; i++) d.line([[934 + i * 5, 668], [934 + i * 5, 520]], { colour: "#2a1a16", width: 7, pressure: 1.2 });
  d.fill([[890, 520], [985, 520], [962, 462], [912, 462]], { angle: 86, width: 11, pressure: 1.3, colour: (x, y, r) => mix(LAMP, rgb("#fff6cf"), r()) });
  d.line([[902, 672], [974, 672]], { colour: "#2a1a16", width: 11, pressure: 1.2 });

  // The librarian, bent over the table.
  const wool = (x, y, r) => mix(rgb("#1a1218"), rgb("#8a4a36"), clamp((x - 610) / 230) + (r() - 0.5) * 0.12);
  d.fill(round([[600, 540], [650, 500], [704, 512], [742, 560], [768, 640], [770, 690], [590, 694], [574, 610]]), { angle: 70, width: 15, length: 90, pressure: 1.25, colour: wool });
  d.fill(round([[690, 560], [730, 580], [790, 640], [820, 664], [806, 682], [760, 680], [700, 640]]), { angle: 40, width: 12, length: 80, pressure: 1.25, colour: (x, y, r) => mix(wool(x, y, r), rgb("#b5683f"), 0.25) });
  d.fill(round([[686, 440], [722, 436], [746, 458], [752, 482], [744, 508], [716, 522], [690, 508], [678, 474]]), { angle: 60, width: 9, length: 34, pressure: 1.25, edge: 1, colour: (x, y, r) => mix(rgb("#8a4a34"), rgb("#ffcf86"), clamp((x - 684) / 62) + (r() - 0.5) * 0.12) });
  d.fill(round([[676, 446], [700, 420], [734, 424], [748, 446], [714, 456], [700, 486], [690, 512], [668, 490]]), { angle: 110, width: 8, length: 34, pressure: 1.25, colour: (x, y, r) => mix(rgb("#2a1a1c"), rgb("#8f5b35"), r() * 0.5 + clamp((x - 690) / 120)) });
  d.fill(round([[664, 432], [684, 420], [694, 440], [678, 454]]), { angle: 30, width: 7, length: 18, pressure: 1.2, colour: "#3b2424" });
  d.line([[728, 477], [742, 480]], { colour: "#3a1f1c", width: 4, pressure: 1.1 });
  d.line([[694, 520], [716, 532]], { colour: "#f4deb0", width: 7, pressure: 1.1 });

  // The blank book, and the pen over it.
  d.fill([[770, 700], [862, 684], [866, 752], [752, 770]], { angle: 8, width: 12, length: 90, pressure: 1.3, edge: 1, colour: (x, y, r) => mix(rgb("#fff4cf"), rgb("#ffe07a"), r() * 0.4) });
  d.fill([[864, 684], [964, 696], [990, 764], [868, 752]], { angle: 172, width: 12, length: 90, pressure: 1.3, edge: 1, colour: (x, y, r) => mix(rgb("#fff9e2"), rgb("#ffe99a"), r() * 0.4) });
  d.line([[864, 684], [867, 754]], { colour: "#a8703a", width: 5, pressure: 1 });
  d.fill(round([[806, 656], [832, 652], [840, 668], [824, 684], [806, 678]]), { angle: 20, width: 7, length: 20, pressure: 1.25, colour: "#f0ae6b" });
  for (let i = 0; i < 4; i++) d.line([[834 + i * 2.5, 694], [834 + i * 2.5, 566 + i * 3]], { colour: "#1534c4", width: 9, pressure: 1.35, vary: 0.05, taper: 0.02 });
  return d;
}
