// Three rings drawn in the sand of a courtyard at evening, laid over one
// another. Small red things lie in some of the places they make. An owl
// watches, and the blue stick that drew them is planted at the edge.
import { Drawing, rgb, mix, round, clamp } from "../pastel.js";
import { cloaked, arm } from "./people.js";

const SUN = rgb("#ffd21f"), EMBER = rgb("#ee8a2f");

export default function rings({ scale = 1 } = {}) {
  const d = new Drawing(1200, 800, { seed: 8, scale, paper: "#ecd6ac" });
  const low = (x) => clamp(1.05 - x / 1150);

  // A court wall in shade, with the last sun low along it.
  const wall = (x, y, r) => mix(mix(rgb("#3c2330"), rgb("#8f4a40"), low(x) * 0.95), EMBER, clamp(low(x) - 0.62) * 1.1 + (r() - 0.5) * 0.08);
  d.fill([[0, 0], [1200, 0], [1200, 262], [0, 262]], { angle: 74, width: 25, length: 150, pressure: 1.05, colour: wall });
  d.fill([[0, 0], [1200, 0], [1200, 262], [0, 262]], { angle: 58, width: 13, spacing: 26, length: 70, pressure: 0.65, colour: (x, y, r) => mix(wall(x, y, r), rgb("#b8695e"), 0.3) });
  // A doorway full of evening.
  d.fill([[88, 40], [232, 40], [232, 262], [88, 262]], { angle: 82, width: 20, length: 130, pressure: 1.25, edge: 1, colour: (x, y, r) => mix(mix(rgb("#fff3c4"), SUN, clamp(y / 230)), EMBER, clamp((y - 170) / 170) + r() * 0.1) });
  d.fill([[88, 226], [140, 206], [190, 220], [232, 208], [232, 262], [88, 262]], { angle: 8, width: 9, length: 50, pressure: 1.1, colour: (x, y, r) => mix(rgb("#b05a3c"), rgb("#de8a3e"), r()) });
  for (const [a, b] of [[[78, 30], [78, 266]], [[242, 30], [242, 266]], [[70, 32], [250, 32]]]) for (let i = 0; i < 2; i++) d.line([a, b], { colour: i ? "#7a3f34" : "#3a2028", width: 17 - i * 8, pressure: 1.3, curve: false });

  // The sand.
  const sand = (x, y, r) => mix(mix(rgb("#7b4438"), rgb("#e6a650"), clamp(low(x) * 0.95 + 0.16)), rgb("#ffd870"), clamp(low(x) - 0.5) * 0.7 + (r() - 0.5) * 0.12);
  d.fill([[0, 258], [1200, 258], [1200, 800], [0, 800]], { angle: 2, width: 21, length: 180, pressure: 1.1, colour: sand });
  d.fill([[150, 258], [232, 258], [760, 800], [40, 800], [20, 560]], { angle: 6, width: 15, spacing: 20, length: 110, pressure: 0.85, colour: (x, y, r) => mix(rgb("#ffe08a"), SUN, r() * 0.7) });

  // The rings, seen at a slant, and the tint of each place in them.
  const SQ = 0.47, R = 228, O = [[408, 480], [668, 470], [548, 618]];
  const inside = (x, y) => O.map(([a, b]) => Math.hypot(x - a, (y - b) / SQ) < R);
  const TINT = [rgb("#c4553a"), rgb("#8a8a45"), rgb("#7d4364")];
  const ring = ([a, b], s = 1) => Array.from({ length: 44 }, (_, i) => [a + Math.cos(i / 7) * R * s, b + Math.sin(i / 7) * R * s * SQ]);
  O.forEach((o, i) => d.fill(ring(o).slice(0, 44), { angle: [8, -10, 2][i], width: 15, length: 85, pressure: 0.98, edge: 2,
    colour: (x, y, r) => { const on = inside(x, y); let c = sand(x, y, () => 0.5), n = 0; on.forEach((v, k) => { if (v) { c = mix(c, TINT[k], n ? 0.52 : 0.55); n++; } }); return mix(c, rgb("#ffcf78"), r() * 0.14); } }));
  // Each line is a furrow: a dark side, and a ridge that catches the sun.
  O.forEach((o) => {
    for (let t = 0; t < 44; t += 3) {
      const arc = (dx, dy) => Array.from({ length: 5 }, (_, i) => [o[0] + dx + Math.cos((t + i) / 7) * R, o[1] + dy + Math.sin((t + i) / 7) * R * SQ]);
      d.line(arc(0, 0), { colour: "#4a2430", width: 9, pressure: 1.2, taper: 0.03 });
      d.line(arc(5, -5), { colour: "#ffe08a", width: 4.5, pressure: 1.05, taper: 0.03 });
    }
  });

  // Things lie in some places, and each has a shadow pointing away.
  const thing = (x, y, s = 1) => {
    d.line([[x + 6 * s, y + 8 * s], [x + 46 * s, y + 13 * s]], { colour: "#3a1c28", width: 11 * s, pressure: 1.15 });
    d.fill(round([[x - 15 * s, y], [x - 2 * s, y - 15 * s], [x + 14 * s, y - 2 * s], [x + 3 * s, y + 12 * s]]), { angle: 35, width: 8 * s, length: 24, pressure: 1.4, edge: 1, colour: (a, b, r) => mix(rgb("#ff9a4a"), rgb("#9c2a26"), clamp((a - x + 13 * s) / (24 * s)) + (r() - 0.5) * 0.2) });
  };
  thing(498, 432, 0.9); thing(468, 462, 0.95); thing(792, 452, 0.95); thing(690, 556, 1); thing(500, 680, 1.15); thing(596, 696, 1.1);

  // Someone has drawn them, and stands looking.
  d.fill(round([[948, 556], [1000, 548], [1130, 578], [1200, 590], [1200, 622], [1090, 606], [960, 578]]), { angle: 13, width: 14, length: 110, pressure: 1.15, colour: "#38202a" });
  const h = 392, at = cloaked(d, 958, 566, h, { dir: -1, light: -1, cloth: "#7a3f3c", hair: "#3a2420", beard: false, bow: 0.45 });
  arm(d, at, h, [[0.02, -0.7], [0.12, -0.56], [0.255, -0.575]], { colour: "#e09a5c", sleeve: "#6a3634" });

  // An owl on a stone, the first noun in the argument.
  d.fill(round([[118, 640], [150, 606], [214, 600], [262, 632], [268, 684], [120, 690]]), { angle: 12, width: 13, length: 70, pressure: 1.3, colour: (x, y, r) => mix(rgb("#b88a62"), rgb("#4a2a30"), clamp((x - 118) / 150) + (r() - 0.5) * 0.15) });
  d.fill([[250, 672], [268, 660], [400, 694], [398, 712], [260, 692]], { angle: 14, width: 10, length: 80, pressure: 1.1, colour: "#4a2430" });
  const feather = (x, y, r) => mix(rgb("#e8b878"), rgb("#4a2c28"), clamp((x - 150) / 78) + (r() - 0.5) * 0.25);
  d.fill(round([[158, 540], [152, 574], [164, 610], [190, 622], [216, 606], [226, 570], [218, 536]]), { angle: 84, width: 8, length: 34, pressure: 1.35, colour: feather });
  d.fill(round([[152, 498], [160, 488], [188, 492], [216, 486], [224, 500], [222, 530], [206, 548], [172, 548], [154, 530]]), { angle: 70, width: 7, length: 24, pressure: 1.4, edge: 1, colour: feather });
  for (const x of [173, 203]) {
    d.fill(round([[x - 13, 518], [x, 505], [x + 13, 518], [x, 531]]), { angle: 40, width: 6, length: 20, pressure: 1.4, edge: 1, colour: "#f8dc9c" });
    d.line([[x - 2, 518], [x + 3, 518]], { colour: "#1d1015", width: 11, pressure: 1.5 });
  }
  d.line([[188, 524], [188, 536]], { colour: "#7a3a22", width: 6, pressure: 1.4 });
  d.fill(round([[206, 548], [224, 552], [230, 584], [214, 616], [204, 590]]), { angle: 82, width: 7, length: 40, pressure: 1.35, colour: "#50302c" });
  for (const p of [[[154, 498], [148, 480]], [[221, 497], [229, 479]]]) d.line(p, { colour: "#6b4030", width: 9, pressure: 1.35 });
  d.line([[160, 503], [180, 507], [188, 516], [198, 506], [218, 501]], { colour: "#5a342c", width: 5, pressure: 1.25 });
  for (const x of [178, 200]) d.line([[x, 616], [x + 1, 627]], { colour: "#e09a4a", width: 7, pressure: 1.35 });
  for (const [x, y] of [[172, 566], [192, 576], [178, 590], [204, 562], [200, 596]]) d.line([[x, y], [x + 1, y + 8]], { colour: "#4a2a26", width: 4, pressure: 1.2 });

  // The stick that drew them.
  for (let i = 0; i < 6; i++) d.line([[856 + (i % 4) * 3, 306 + d.random() * 5], [856 + (i % 4) * 3, 560 + d.random() * 4]], { colour: "#1534c4", width: 9, pressure: 1.4, vary: 0.05, taper: 0.02 });
  return d;
}
