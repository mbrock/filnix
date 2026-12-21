// Königsberg, 7 September 1930: the discussion is ending. Everybody goes
// toward the light except the one who has just spoken and the one who has
// turned round to him. The blue stroke is the pencil in the listener's hand.
import { Drawing, rgb, mix, clamp } from "../pastel.js";
import { closed } from "./closed.js";

const SUN = rgb("#ffd21f"), CREAM = rgb("#fff3c4"), DUSK = rgb("#2c2029"), WALL = rgb("#7a4f45"), INK = rgb("#181119");

export default function room({ scale = 1 } = {}) {
  const d = new Drawing(1200, 800, { seed: 1930, scale, paper: "#e6d6ba" });
  const near = (x, y) => clamp(1.05 - Math.hypot((x - 1010) / 900, (y - 400) / 640));

  // A plain wall, and a floor that the light runs along.
  const wall = (x, y, r) => mix(mix(DUSK, WALL, near(x, y) * 1.35), rgb("#c07a3c"), clamp(near(x, y) - 0.62) * 1.5 + (r() < 0.1 ? 0.1 : 0));
  d.fill([[0, 0], [1200, 0], [1200, 610], [0, 610]], { angle: 97, width: 27, length: 190, pressure: 0.98, colour: wall });
  d.fill([[0, 0], [1200, 0], [1200, 610], [0, 610]], { angle: 112, width: 14, spacing: 30, length: 90, pressure: 0.6, colour: (x, y, r) => mix(wall(x, y, r), rgb("#8b5668"), 0.35) });
  d.fill([[0, 600], [1200, 600], [1200, 800], [0, 800]], { angle: 3, width: 21, length: 220, pressure: 1, colour: (x, y, r) => mix(rgb("#25191f"), rgb("#8a5128"), near(x, y) * 1.05 + (r() - 0.5) * 0.1) });
  for (let i = 0; i < 2; i++) d.line([[0, 596 + i * 9], [918, 596 + i * 9]], { colour: i ? "#1f151b" : "#6d4032", width: 9, pressure: 1.05, wobble: 3, curve: false });

  // The open door and the evening behind it.
  const door = [[930, 96], [1132, 96], [1132, 640], [930, 640]];
  d.fill([[902, 66], [1160, 66], [1160, 640], [902, 640]], { angle: 89, width: 17, length: 180, pressure: 1.15, colour: (x, y, r) => mix(rgb("#3a2023"), rgb("#6d3a2c"), r()) });
  d.fill(door, { angle: 86, width: 24, length: 150, pressure: 1.25, edge: 1, colour: (x, y, r) => mix(mix(CREAM, SUN, clamp(y / 430)), rgb("#ff9d2e"), clamp((y - 400) / 420) + (r() < 0.1 ? 0.12 : 0)) });
  d.fill(door, { angle: 72, width: 13, spacing: 24, length: 70, pressure: 0.75, colour: (x, y, r) => mix(SUN, [1, 1, 0.92], 0.4 + r() * 0.4) });
  d.fill([[930, 640], [1132, 640], [900, 800], [330, 800]], { angle: -14, width: 18, length: 140, pressure: 0.95, colour: (x, y, r) => mix(SUN, rgb("#d9772a"), clamp((1010 - x) / 620) * 0.8 + r() * 0.25) });

  // Hats and coats on their way out: dark masses with the evening on them.
  const goer = (x, y, s, lean, hat, coat) => {
    const at = (p) => p.map(([a, b]) => [x + (a - (b / 330) * lean) * s, y + b * s]);
    const tone = (px, py, r) => mix(INK, coat, clamp((px - x) / (70 * s) + 0.25) * 0.8 + r() * 0.12);
    d.fill(at([[-26, -120], [4, -120], [-12, 0], [-40, 0]]), { angle: 95, width: 13 * s, pressure: 1.25, colour: tone });
    d.fill(at([[4, -120], [34, -120], [50, 0], [22, 0]]), { angle: 82, width: 13 * s, pressure: 1.25, colour: tone });
    d.fill(at([[-42, -8], [-8, -8], [-6, 4], [-42, 4]]), { angle: 0, width: 8 * s, pressure: 1.3, colour: INK });
    d.fill(at([[22, -8], [58, -8], [62, 4], [22, 4]]), { angle: 0, width: 8 * s, pressure: 1.3, colour: INK });
    d.fill(closed(at([[-30, -296], [14, -300], [38, -268], [44, -180], [52, -84], [-46, -84], [-50, -190], [-46, -264]])), { angle: 84, width: 16 * s, length: 110, pressure: 1.3, colour: tone });
    d.fill(closed(at([[-16, -346], [18, -346], [24, -334], [35, -324], [25, -318], [20, -302], [-8, -296], [-20, -318]])), { angle: 80, width: 8 * s, length: 30, pressure: 1.3, edge: 1, colour: (px, py, r) => mix(rgb("#5a2f28"), rgb("#ffbf6b"), clamp((px - x) / (30 * s) + 0.35) + r() * 0.08) });
    d.fill(at([[-24, -372], [18, -376], [22, -346], [-26, -344]]), { angle: 4, width: 9 * s, pressure: 1.3, edge: 1, colour: hat });
    d.line(at([[-38, -341], [38, -346]]), { colour: hat, width: 9 * s, pressure: 1.3 });
  };
  goer(1064, 640, 0.98, -8, rgb("#2b1b1f"), rgb("#7b3f2c"));
  goer(884, 676, 1.12, -14, rgb("#3a2522"), rgb("#8a4a30"));
  d.line([[902, 380], [946, 440], [990, 452]], { colour: "#2a191c", width: 21, pressure: 1.3 });
  d.line([[984, 452], [998, 453]], { colour: "#eaa765", width: 13, pressure: 1.3 });

  // Chairs nobody needs any more, seen from the side.
  const chair = (x, y, s = 1) => {
    const wood = (px, py, r) => mix(rgb("#8a4f30"), rgb("#d58a3e"), clamp(near(px, py) * 1.1) + (r() - 0.5) * 0.15);
    d.line([[x, y - 196 * s], [x + 6 * s, y - 92 * s], [x - 8 * s, y]], { colour: wood, width: 11 * s, pressure: 1.25 });
    d.line([[x + 84 * s, y - 90 * s], [x + 90 * s, y]], { colour: wood, width: 10 * s, pressure: 1.25 });
    d.line([[x - 2 * s, y - 92 * s], [x + 94 * s, y - 92 * s]], { colour: wood, width: 14 * s, pressure: 1.3 });
    d.line([[x + 2 * s, y - 40 * s], [x + 86 * s, y - 40 * s]], { colour: wood, width: 5 * s, pressure: 1.1 });
    d.line([[x + 7 * s, y - 188 * s], [x + 12 * s, y - 104 * s]], { colour: (px, py) => mix(rgb("#7a4326"), SUN, clamp(near(px, py) - 0.1)), width: 4 * s, pressure: 0.95 });
  };
  chair(48, 706, 1.05); chair(366, 706, 1.05);

  // Kurt Gödel, thin and very upright, with the light on one edge of him.
  const suit = (x, y, r) => mix(rgb("#171019"), rgb("#6a3c36"), clamp((x - 236) / 78) * 0.75 + r() * 0.09);
  d.fill([[222, 500], [254, 500], [250, 716], [222, 716]], { angle: 89, width: 13, length: 130, pressure: 1.25, colour: suit });
  d.fill([[256, 500], [290, 500], [286, 712], [260, 712]], { angle: 89, width: 13, length: 130, pressure: 1.25, colour: suit });
  d.fill([[220, 708], [262, 710], [274, 724], [220, 724]], { angle: 0, width: 8, pressure: 1.3, colour: INK });
  d.fill([[258, 706], [300, 708], [312, 721], [258, 721]], { angle: 0, width: 8, pressure: 1.3, colour: INK });
  d.fill(closed([[236, 264], [270, 264], [292, 290], [298, 370], [302, 470], [300, 540], [214, 540], [212, 450], [212, 350], [218, 288]]), { angle: 86, width: 15, length: 120, pressure: 1.25, colour: suit });
  d.fill([[262, 262], [284, 266], [276, 336]], { angle: 80, width: 7, pressure: 1.3, edge: 0, colour: "#f8e4b6" });
  d.line([[275, 270], [276, 326]], { colour: "#5a2426", width: 6, pressure: 1.2 });
  d.fill([[246, 226], [272, 226], [274, 268], [246, 268]], { angle: 88, width: 8, pressure: 1.25, edge: 1, colour: "#b0704a" });
  const skin = (x, y, r) => mix(rgb("#8a4c3a"), rgb("#ffd08a"), clamp((x - 244) / 50) + (r() - 0.5) * 0.1);
  d.fill(closed([[240, 152], [270, 146], [290, 160], [294, 184], [305, 204], [294, 210], [292, 232], [274, 246], [252, 236], [238, 200]]), { angle: 74, width: 8, length: 34, pressure: 1.3, edge: 1, colour: skin });
  d.fill(closed([[228, 164], [246, 136], [280, 132], [298, 150], [292, 162], [266, 162], [256, 182], [252, 214], [236, 214], [226, 190]]), { angle: 104, width: 7, length: 30, pressure: 1.3, edge: 1, colour: (x, y, r) => mix(rgb("#1c1217"), rgb("#6d4130"), clamp((x - 240) / 90) * 0.7 + r() * 0.15) });
  const ring = Array.from({ length: 13 }, (_, i) => [283 + 12 * Math.cos(i * 0.5236), 187 + 12.5 * Math.sin(i * 0.5236)]);
  d.fill(ring, { angle: 60, width: 6, pressure: 1.35, edge: 0, colour: "#fff0a8" });
  d.line(ring, { colour: "#1c1014", width: 4, pressure: 1.35, taper: 0 });
  d.line([[271, 186], [246, 182]], { colour: "#1c1014", width: 3.6, pressure: 1.2 });
  d.line([[284, 225], [294, 224]], { colour: "#6d3028", width: 4, pressure: 1.2 });
  // His hand is half raised.
  d.line([[252, 300], [262, 372], [274, 418], [318, 400]], { colour: "#3a2329", width: 23, pressure: 1.25 });
  d.line([[254, 306], [272, 424], [316, 409]], { colour: "#120c12", width: 5, pressure: 1 });
  d.line([[318, 398], [338, 386]], { colour: "#f3b571", width: 15, pressure: 1.3 });
  d.line([[334, 384], [340, 366]], { colour: "#f3b571", width: 6, pressure: 1.3 });
  for (const p of [[[294, 296], [300, 380]], [[303, 430], [304, 530]], [[291, 552], [288, 700]]]) d.line(p, { colour: "#ffb938", width: 6, pressure: 0.9, wobble: 3, taper: 0.5 });
  d.fill([[214, 724], [300, 724], [170, 772], [20, 772]], { angle: 164, width: 12, length: 90, pressure: 0.95, colour: "#1a1218" });

  // The listener has turned round on his chair, with his back to the door.
  const wool = (x, y, r) => mix(rgb("#1d1318"), rgb("#94502f"), clamp((x - 596) / 150) * 0.85 + r() * 0.1);
  d.fill([[596, 560], [742, 560], [742, 590], [560, 594]], { angle: 2, width: 12, pressure: 1.25, colour: "#4b2a22" });
  d.line([[742, 440], [738, 580], [752, 726]], { colour: "#8b4f2a", width: 13, pressure: 1.3 });
  d.line([[600, 590], [590, 726]], { colour: "#3f2420", width: 12, pressure: 1.3 });
  d.fill(closed([[530, 536], [600, 520], [724, 520], [736, 578], [600, 592], [528, 582]]), { angle: 4, width: 15, length: 100, pressure: 1.3, colour: wool });
  d.fill([[526, 560], [578, 560], [570, 712], [532, 712]], { angle: 90, width: 14, length: 110, pressure: 1.3, colour: wool });
  d.fill([[488, 704], [572, 704], [574, 724], [486, 724]], { angle: 0, width: 9, pressure: 1.3, colour: INK });
  d.fill(closed([[626, 352], [676, 342], [722, 368], [742, 430], [744, 520], [728, 562], [622, 566], [606, 500], [602, 420]]), { angle: 82, width: 17, length: 120, pressure: 1.3, colour: wool });
  d.fill([[620, 350], [646, 346], [632, 414]], { angle: 80, width: 7, pressure: 1.3, edge: 0, colour: "#e2c79a" });
  // A round face, looking up at the speaker.
  d.fill(closed([[616, 268], [640, 246], [676, 248], [696, 276], [694, 318], [670, 346], [636, 350], [616, 332], [612, 316], [598, 306], [610, 294]]), { angle: 104, width: 9, length: 36, pressure: 1.3, edge: 1, colour: (x, y, r) => mix(rgb("#c07a52"), rgb("#f0b374"), clamp((x - 612) / 90) * 0.5 + r() * 0.2) });
  d.fill(closed([[626, 246], [654, 228], [688, 238], [708, 268], [706, 312], [688, 328], [682, 292], [664, 266], [634, 262]]), { angle: 66, width: 8, length: 34, pressure: 1.3, edge: 1, colour: (x, y, r) => mix(rgb("#24161a"), rgb("#9c5a30"), clamp((x - 650) / 70) * 0.7 + r() * 0.12) });
  d.line([[621, 290], [627, 290]], { colour: "#2a171a", width: 8, pressure: 1.35 });
  d.line([[617, 273], [628, 267], [640, 270]], { colour: "#2a171a", width: 4.5, pressure: 1.2 });
  d.line([[611, 324], [628, 326]], { colour: "#6d3028", width: 4.5, pressure: 1.2 });
  for (const p of [[[702, 262], [710, 306]], [[730, 372], [745, 430]], [[748, 446], [748, 520]]]) d.line(p, { colour: "#ffb938", width: 7, pressure: 0.95, wobble: 3, taper: 0.5 });
  // The notebook on his knee, and the pencil.
  d.fill([[490, 520], [586, 500], [606, 526], [504, 548]], { angle: -12, width: 10, length: 80, pressure: 1.35, edge: 1, colour: (x, y, r) => mix(rgb("#fff4cf"), rgb("#ecc984"), r() * 0.6) });
  d.line([[668, 392], [648, 470], [612, 490], [556, 484]], { colour: "#40262a", width: 29, pressure: 1.3 });
  d.line([[670, 414], [654, 486], [602, 506]], { colour: "#130c11", width: 5, pressure: 1 });
  for (let i = 0; i < 4; i++) d.line([[531 + i * 3, 514], [531 + i * 3, 388 + i * 3]], { colour: "#1534c4", width: 9, pressure: 1.35, vary: 0.05, taper: 0.02 });
  d.fill(closed([[528, 474], [552, 468], [566, 482], [556, 500], [530, 498]]), { angle: 10, width: 7, length: 22, pressure: 1.35, colour: "#eeb06e" });
  return d;
}
