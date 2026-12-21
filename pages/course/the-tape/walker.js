// The opposite of the tester. Somebody with a lantern has passed the blue
// post, where the verdict was given, and walks along the tape to the right,
// over the hills and into a violet night, without end.
import { Drawing, rgb, mix, clamp } from "../pastel.js";
import { ribbon, pale, blob } from "./ribbon.js";

const LAMP = rgb("#ffd21f");

export default function walker({ scale = 1 } = {}) {
  const d = new Drawing(1200, 800, { seed: 47, scale, paper: "#d9c6ae" });
  const lx = 566, ly = 520;
  const glow = (x, y, size = 1) => clamp(1 - Math.hypot(x - lx, (y - ly) * 1.15) / (300 * size));

  // The night, lighter where the hills end.
  const sky = (x, y, r) => mix(mix(rgb("#1d1433"), rgb("#6b3f86"), clamp(y / 520 + (r() - 0.5) * 0.16)), rgb("#c98a96"), clamp((y - 250) / 330 + (x - 700) / 1500) * 0.6);
  d.fill([[0, 0], [1200, 0], [1200, 520], [0, 520]], { angle: 24, width: 27, length: 210, pressure: 1.1, colour: sky });
  d.fill([[0, 0], [1200, 0], [1200, 460], [0, 460]], { angle: 32, width: 13, spacing: 30, length: 90, pressure: 0.68, colour: (x, y, r) => mix(sky(x, y, r), rgb("#a878b4"), 0.35) });
  for (let i = 0; i < 74; i++) { const x = d.random() * 1200, y = 14 + d.random() ** 1.4 * 330, w = 3 + d.random() * 4; d.line([[x, y], [x + w, y + 1]], { colour: "#f3e3c8", width: w, pressure: 1.25 }); }

  // Hills, one behind another.
  const hill = (points, dark, bright, angle) => d.fill([...round2(points), [1240, 830], [-40, 830]], { angle, width: 21, length: 170, pressure: 1.18, edge: 2,
    colour: (x, y, r) => mix(mix(rgb(dark), rgb(bright), 0.4 + (r() - 0.5) * 0.5), rgb("#c98232"), glow(x, y, 1.05) ** 1.4 * 0.85) });
  const round2 = (p) => { const out = []; for (let i = 0; i + 1 < p.length; i++) for (let t = 0; t < 1; t += 0.1) { const s = t * t * (3 - 2 * t); out.push([p[i][0] + (p[i + 1][0] - p[i][0]) * t, p[i][1] + (p[i + 1][1] - p[i][1]) * s]); } out.push(p[p.length - 1]); return out; };
  hill([[-40, 452], [180, 398], [420, 440], [700, 372], [960, 410], [1240, 350]], "#4a3560", "#6e4d7c", -6);
  hill([[-40, 500], [260, 520], [560, 452], [820, 480], [1030, 420], [1240, 446]], "#33264a", "#543c62", 5);
  const digit = [1, 0, null, 1, 1, 0, 1, null, 0, 1, 1];
  const paper = pale((x, y) => clamp(0.34 + glow(x, y, 1.2) * 0.9)), mark = (i) => digit[(i * 5) % 11];
  // The far end of the tape, over the crests, smaller and smaller.
  ribbon(d, [[886, 504, -1, -12], [936, 466, -2, -10.5], [1000, 432, -1, -9], [1036, 422, 0, -8]], { paper, mark });
  ribbon(d, [[1062, 404, -1, -6], [1112, 384, -1, -4.5], [1164, 362, 0, -4], [1206, 352, 0, -3.5]], { paper, mark });
  hill([[-40, 640], [200, 596], [500, 590], [760, 520], [900, 500], [1060, 560], [1240, 600]], "#1f1830", "#3a2a48", -8);
  hill([[-40, 700], [240, 690], [520, 700], [820, 720], [1240, 640]], "#15111f", "#2a1f35", 4);

  // The post where the answer was yes.
  for (let i = 0; i < 5; i++) d.line([[238 + i * 5, 640], [238 + i * 5, 352 + i * 2]], { colour: "#1534c4", width: 12, pressure: 1.35, wobble: 2, vary: 0.05, taper: 0.02 });

  // The light of the lantern on the ground and in the air.
  d.fill(blob([[430, 600], [500, 470], [566, 420], [650, 470], [724, 596], [580, 632]]), { angle: 70, width: 17, spacing: 21, length: 50, pressure: 0.48, colour: (x, y, r) => mix(LAMP, rgb("#f0902c"), r() * 0.8) });

  // The tape under the walker's feet.
  ribbon(d, [[-60, 742, 6, -58], [100, 700, 6, -54], [270, 664, 5, -48], [430, 646, 3, -42], [590, 622, 0, -35], [720, 580, -4, -28], [806, 532, -5, -21], [856, 507, -4, -16], [900, 498, -2, -12]], { paper, mark, back: "#120d18" });

  // The walker, from behind and to the side, already past the post.
  const coat = (x, y, r) => mix(rgb("#120d16"), rgb("#8a4a30"), clamp((x - 494) / 62) * 0.75 + (r() - 0.5) * 0.1);
  for (const leg of [[[506, 566], [494, 596], [476, 624]], [[518, 566], [532, 594], [536, 622]]]) for (let i = 0; i < 3; i++) d.line(leg.map(([x, y]) => [x + i * 3, y]), { colour: coat, width: 10, pressure: 1.35, taper: 0.03 });
  d.line([[474, 626], [488, 628]], { colour: "#0d0910", width: 8, pressure: 1.3 });
  d.line([[534, 624], [552, 625]], { colour: "#0d0910", width: 8, pressure: 1.3 });
  d.fill(blob([[500, 486], [518, 482], [530, 496], [534, 530], [540, 578], [514, 584], [488, 576], [490, 526]]), { angle: 84, width: 11, length: 60, pressure: 1.35, edge: 1, colour: coat });
  d.fill(blob([[502, 462], [516, 458], [527, 466], [531, 474], [525, 486], [510, 488], [501, 478]]), { angle: 60, width: 6, length: 16, pressure: 1.35, edge: 0, colour: (x, y, r) => mix(rgb("#7a4030"), rgb("#ffc87a"), clamp((x - 504) / 22)) });
  d.fill(blob([[498, 468], [499, 454], [512, 448], [526, 453], [530, 462], [540, 465], [528, 468], [512, 466]]), { angle: 8, width: 6, length: 22, pressure: 1.35, edge: 0, colour: "#1b131c" });
  for (let i = 0; i < 2; i++) d.line([[516, 498 + i * 4], [538, 508 + i * 4], [560, 498 + i * 4]], { colour: (x, y, r) => mix(rgb("#5a3024"), rgb("#d98a4a"), r()), width: 9, pressure: 1.35, taper: 0.05 });
  d.line([[565, 494], [566, 508]], { colour: "#2a1a16", width: 4, pressure: 1.2 });
  d.fill([[556, 508], [577, 508], [579, 536], [554, 536]], { angle: 88, width: 8, pressure: 1.4, edge: 0, colour: (x, y, r) => mix(LAMP, rgb("#fffbe0"), r()) });
  d.line([[553, 508], [580, 508]], { colour: "#2a1a16", width: 6, pressure: 1.3 });
  d.line([[552, 538], [581, 538]], { colour: "#2a1a16", width: 6, pressure: 1.3 });
  return d;
}
