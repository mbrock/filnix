// A machine at night that prints only what is true. Its strip runs over the
// floor and stops short of one slip, whose blue edge stands by the wall.
import { Drawing, rgb, mix, clamp } from "../pastel.js";
import { closed } from "./closed.js";

const FIRE = rgb("#ffd21f"), NIGHT = rgb("#1c1622"), IRON = rgb("#17171a");

export default function machine({ scale = 1 } = {}) {
  const d = new Drawing(1200, 800, { seed: 31, scale, paper: "#dccbae" });
  const glow = (x, y) => clamp(1.1 - Math.hypot((x - 470) / 700, (y - 440) / 520));
  const wall = (x, y, r) => mix(mix(NIGHT, rgb("#6a4450"), glow(x, y) * 1.1), rgb("#c27a35"), clamp(glow(x, y) - 0.62) * 1.1 + (r() - 0.5) * 0.05);
  d.fill([[0, 0], [1200, 0], [1200, 620], [0, 620]], { angle: 63, width: 27, length: 190, pressure: 1, colour: wall });
  d.fill([[0, 0], [1200, 0], [1200, 620], [0, 620]], { angle: 74, width: 14, spacing: 29, length: 90, pressure: 0.6, colour: (x, y, r) => mix(wall(x, y, r), rgb("#5c4a72"), 0.4) });
  d.fill([[0, 608], [1200, 608], [1200, 800], [0, 800]], { angle: -2, width: 21, length: 220, pressure: 1.05, colour: (x, y, r) => mix(rgb("#1c1419"), rgb("#9a5a2a"), glow(x, y) * 1.15 - 0.08 + (r() - 0.5) * 0.1) });

  // The machine: a tall iron body with a chimney, two wheels and a mouth.
  const iron = (x, y, r) => mix(mix(IRON, rgb("#2f3a34"), r() * 0.8), rgb("#a8623a"), clamp(1 - Math.hypot((x - 480) / 170, (y - 430) / 170)) * 0.7);
  d.fill([[176, 0], [262, 0], [262, 170], [176, 170]], { angle: 89, width: 19, length: 140, pressure: 1.25, colour: iron });
  d.fill([[104, 150], [560, 150], [560, 640], [104, 640]], { angle: 88, width: 22, length: 190, pressure: 1.28, edge: 1, colour: iron });
  d.fill([[82, 130], [582, 130], [582, 168], [82, 168]], { angle: 0, width: 14, length: 200, pressure: 1.3, colour: (x, y, r) => mix(rgb("#3a2a28"), rgb("#b06a38"), clamp((x - 120) / 460) * 0.8 + r() * 0.1) });
  d.fill([[76, 612], [592, 612], [592, 654], [76, 654]], { angle: 0, width: 14, length: 200, pressure: 1.3, colour: (x, y, r) => mix(rgb("#17111a"), rgb("#7d482c"), clamp((x - 160) / 420) * 0.8 + r() * 0.1) });
  for (const y of [204, 582]) for (let x = 132; x < 560; x += 42) d.line([[x, y], [x + 5, y + 1]], { colour: x > 330 ? "#e0944a" : "#7a5040", width: 9, pressure: 1.3 });

  const wheel = (x, y, r0, spokes, turn, warm) => {
    const at = (a, r) => [x + r * Math.cos(a), y + r * Math.sin(a)];
    const rim = Array.from({ length: 33 }, (_, i) => at((i * Math.PI) / 16, r0));
    d.fill(rim, { angle: 40, width: 15, pressure: 1.25, colour: rgb("#100d12") });
    for (let i = 0; i < spokes; i++) d.line([at(turn + (i * 2 * Math.PI) / spokes, 8), at(turn + (i * 2 * Math.PI) / spokes, r0 - 3)], { colour: warm, width: 8, pressure: 1.2 });
    for (const k of [0, 7]) d.line(rim.map(([a, b]) => [a + (x - a) * (k / r0), b + (y - b) * (k / r0)]), { colour: k ? "#5a3428" : warm, width: 10, pressure: 1.25, taper: 0 });
    d.fill(Array.from({ length: 9 }, (_, i) => at((i * Math.PI) / 4, 15)), { angle: 20, width: 7, pressure: 1.35, edge: 0, colour: "#e9a24a" });
  };
  wheel(226, 340, 112, 7, 0.2, "#a45f36");
  wheel(216, 532, 56, 5, 0.5, "#8a4f30");
  d.line([[334, 330], [268, 560]], { colour: "#5a3529", width: 11, pressure: 1.2 });

  // The fire behind the glass, the only light there is.
  const pane = closed([[392, 252], [456, 232], [520, 252], [526, 330], [520, 392], [392, 392], [386, 330]]);
  d.fill(pane, { angle: 86, width: 17, length: 90, pressure: 1.4, edge: 0, colour: (x, y, r) => mix(rgb("#fff6cf"), mix(FIRE, rgb("#ff8a24"), clamp((y - 300) / 110)), clamp((y - 235) / 70) + r() * 0.15) });
  d.line([...pane, pane[0]], { colour: "#2a171a", width: 11, pressure: 1.3, taper: 0, curve: false });
  d.line([[456, 238], [456, 392]], { colour: "#3a2020", width: 6, pressure: 1.3 });
  d.fill([[380, 440], [566, 440], [600, 474], [600, 498], [380, 498]], { angle: 0, width: 13, length: 120, pressure: 1.35, colour: (x, y, r) => mix(rgb("#4a2a24"), rgb("#e59a45"), clamp((470 - y) / 40) + r() * 0.15) });
  d.line([[396, 482], [592, 482]], { colour: "#0d090d", width: 12, pressure: 1.35 });
  d.fill([[590, 640], [980, 640], [900, 800], [420, 800]], { angle: -6, width: 17, spacing: 19, length: 130, pressure: 0.6, colour: (x, y, r) => mix(FIRE, rgb("#d0701f"), clamp((x - 520) / 380) * 0.8 + r() * 0.2) });

  // The strip leaves the mouth, drops, and folds its way across the floor.
  const strip = (p, w, tone = 0) => {
    d.line(p.map(([x, y]) => [x + 4, y + w * 0.36]), { colour: "#150f14", width: w * 0.8, pressure: 1, taper: 0.02 });
    d.line(p, { colour: mix(rgb("#fff3cd"), rgb("#c99a68"), tone), width: w, pressure: 1.7, taper: 0, vary: 0.02 });
  };
  const marks = (p, w) => { // printed lines, across the strip
    for (let i = 0; i + 1 < p.length; i++) {
      const [ax, ay] = p[i], [bx, by] = p[i + 1], n = Math.max(1, Math.round(Math.hypot(bx - ax, by - ay) / 15)), l = Math.hypot(bx - ax, by - ay);
      const nx = -(by - ay) / l, ny = (bx - ax) / l;
      for (let k = 0; k < n; k++) { const t = (k + 0.5) / n, x = ax + (bx - ax) * t, y = ay + (by - ay) * t, h = w * (0.2 + d.random() * 0.12);
        d.line([[x - nx * h, y - ny * h], [x + nx * h, y + ny * h]], { colour: "#7a5a48", width: 3, pressure: 0.95 }); }
    }
  };
  const folds = [[[560, 706], [640, 694], [760, 700], [880, 690]], [[880, 692], [770, 722], [640, 730], [560, 744]], [[556, 748], [660, 766], [780, 756], [862, 752]]];
  strip(folds[0], 32, 0.42); strip(folds[1], 34, 0.22); strip(folds[2], 38, 0.05);
  marks(folds[2], 38); marks(folds[1], 34);
  const drop = [[584, 484], [640, 500], [660, 560], [636, 640], [590, 690], [562, 706]];
  strip(drop, 50, 0); marks(drop, 50);

  // The watchman lifts a length of it to the light and reads.
  const coat = (x, y, r) => mix(rgb("#171019"), rgb("#9a5230"), clamp((800 - x) / 90) * 0.75 + r() * 0.09);
  d.fill([[752, 560], [786, 560], [782, 706], [752, 706]], { angle: 90, width: 12, pressure: 1.3, colour: coat });
  d.fill([[786, 560], [822, 560], [828, 702], [796, 702]], { angle: 88, width: 12, pressure: 1.3, colour: coat });
  d.fill([[734, 698], [784, 698], [784, 712], [732, 712]], { angle: 0, width: 8, pressure: 1.3, colour: IRON });
  d.fill([[780, 694], [830, 694], [832, 708], [778, 708]], { angle: 0, width: 8, pressure: 1.3, colour: IRON });
  d.fill(closed([[768, 400], [806, 398], [830, 430], [836, 510], [842, 604], [740, 604], [744, 500], [748, 426]]), { angle: 86, width: 15, length: 110, pressure: 1.3, colour: coat });
  d.fill(closed([[760, 330], [790, 324], [812, 346], [810, 380], [788, 400], [764, 392], [756, 372], [746, 364], [756, 352]]), { angle: 100, width: 8, length: 30, pressure: 1.3, edge: 1, colour: (x, y, r) => mix(rgb("#8f4e38"), rgb("#ffd08a"), clamp((806 - x) / 50) + (r() - 0.5) * 0.1) });
  d.fill([[754, 312], [812, 314], [820, 344], [750, 340]], { angle: 3, width: 9, pressure: 1.35, edge: 1, colour: "#33211f" });
  d.line([[732, 341], [772, 342]], { colour: "#33211f", width: 8, pressure: 1.35 });
  d.line([[754, 358], [765, 358]], { colour: "#2a171a", width: 4, pressure: 1.2 });
  const held = [[700, 640], [690, 560], [694, 480], [706, 432]];
  strip([[640, 700], [686, 680], [700, 640]], 32, 0.2); strip(held, 38, 0); marks(held, 38);
  d.line([[786, 432], [764, 492], [716, 474]], { colour: "#4a2a2a", width: 23, pressure: 1.3 });
  d.line([[788, 446], [768, 506], [722, 488]], { colour: "#120c12", width: 5, pressure: 1 });
  d.line([[718, 470], [702, 462]], { colour: "#f3b571", width: 14, pressure: 1.35 });
  for (const p of [[[752, 416], [746, 480]], [[742, 510], [740, 596]]]) d.line(p, { colour: "#ffb938", width: 6, pressure: 0.9, taper: 0.5, wobble: 2 });

  // The slip it never printed, standing by the far wall, and its blue edge.
  d.fill([[1050, 690], [1116, 690], [1186, 724], [1100, 724]], { angle: 14, width: 10, pressure: 1.05, colour: "#120c12" });
  d.fill([[1052, 500], [1112, 494], [1120, 690], [1058, 698]], { angle: 88, width: 12, length: 150, pressure: 1.5, edge: 0, vary: 0.02, colour: (x, y, r) => mix(rgb("#fff6d6"), rgb("#ecd3a0"), clamp((x - 1060) / 70) * 0.5 + r() * 0.12) });
  for (let i = 0; i < 4; i++) d.line([[1047 + i * 2.6, 494 + d.random() * 4], [1053 + i * 2.6, 702 + d.random() * 4]], { colour: "#1534c4", width: 9, pressure: 1.45, vary: 0.05, taper: 0.02 });
  return d;
}
