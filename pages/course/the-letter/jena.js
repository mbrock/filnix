// Jena, June 1902: Frege has read Russell's letter. The one blue thing in
// the picture is the upright of the window.
import { Drawing, rgb, mix, round, clamp } from "../pastel.js";

const SUN = rgb("#ffd21f"), CREAM = rgb("#fff3c4"), WALL = rgb("#6b4a45"), DUSK = rgb("#33232c"), INK = "#1b151c";

export default function jena({ scale = 1 } = {}) {
  const d = new Drawing(1200, 800, { seed: 1902, scale, paper: "#e9dcc0" });
  const near = (x, y) => Math.max(0, 1 - Math.hypot((x - 850) / 760, (y - 330) / 620));

  // The room is dark away from the window.
  const wall = (x, y, r) => mix(mix(DUSK, WALL, near(x, y) * 1.25), rgb("#b0713a"), Math.max(0, near(x, y) - 0.45) * 1.3 + (r() < 0.12 ? 0.12 : 0));
  d.fill([[0, 0], [1200, 0], [1200, 640], [0, 640]], { angle: 72, width: 26, length: 170, pressure: 0.95, colour: wall });
  d.fill([[0, 0], [1200, 0], [1200, 640], [0, 640]], { angle: 58, width: 15, spacing: 26, length: 90, pressure: 0.62, colour: (x, y, r) => mix(wall(x, y, r), rgb("#8d5a6b"), 0.35) });
  const floor = (x, y, r) => mix(rgb("#2b1d22"), rgb("#8a5326"), near(x, y) * 1.1 + (r() - 0.5) * 0.1);
  d.fill([[0, 632], [1200, 632], [1200, 800], [0, 800]], { angle: 4, width: 20, length: 210, pressure: 0.95, colour: floor });

  // The window and the morning in it.
  const sky = (x, y, r) => mix(mix(CREAM, SUN, Math.min(1, y / 520)), rgb("#ff9d2e"), Math.max(0, (y - 420) / 400) + (r() < 0.1 ? 0.15 : 0));
  const pane = [[772, 58], [1040, 40], [1040, 590], [772, 566]];
  d.fill(pane, { angle: 80, width: 24, length: 150, pressure: 1.15, colour: sky });
  d.fill(pane, { angle: 64, width: 13, spacing: 20, length: 70, pressure: 0.8, colour: (x, y, r) => mix(sky(x, y, r), [1, 1, 0.94], 0.5) });
  // Roofs, far off and pale.
  d.fill([[772, 505], [812, 478], [846, 502], [880, 462], [893, 420], [906, 462], [948, 492], [985, 470], [1040, 498], [1040, 588], [772, 565]],
    { angle: 20, width: 11, length: 60, pressure: 0.85, colour: (x, y, r) => mix(rgb("#d98b3a"), rgb("#b4643c"), r()) });
  // Bars.
  for (const [a, b, w] of [[[908, 50], [908, 578], 13], [[772, 232], [1040, 222], 11], [[772, 404], [1040, 404], 11]])
    for (let i = 0; i < 3; i++) d.line([a, b], { colour: "#3a2526", width: w, pressure: 1.1, wobble: 3 });
  for (let i = 0; i < 4; i++) d.line([[1050 + i * 5, 30], [1050 + i * 5, 604]], { colour: "#2b1b20", width: 14, pressure: 1.05, wobble: 5 });
  for (let i = 0; i < 4; i++) d.line([[742, 580 + i * 6], [1076, 604 + i * 6]], { colour: i < 2 ? "#e9a63a" : "#3a2526", width: 11, pressure: 1.1, wobble: 4 });

  // Light falls across the floor.
  d.fill([[610, 800], [772, 640], [1050, 640], [1010, 800]], { angle: 10, width: 17, length: 130, pressure: 0.92, colour: (x, y, r) => mix(SUN, rgb("#e98a26"), 0.25 + r() * 0.4) });

  // The desk, and the proofs of a book hanging off it.
  const desk = [[40, 498], [452, 486], [470, 520], [40, 536]];
  d.fill([[70, 530], [440, 520], [430, 800], [84, 800]], { angle: 86, width: 20, length: 150, pressure: 1, colour: (x, y, r) => mix(rgb("#20151b"), rgb("#4a2a24"), r() * 0.6 + x / 1400) });
  d.fill(desk, { angle: -2, width: 13, length: 160, pressure: 1.1, colour: (x, y, r) => mix(rgb("#5a3324"), rgb("#c97f35"), clamp((x - 100) / 420) * 0.8 + r() * 0.12) });
  const sheet = (p, tone) => {
    d.fill(p, { angle: 83, width: 12, length: 90, pressure: 1.1, edge: 1, colour: (x, y, r) => mix(rgb("#a78f7c"), rgb("#fff0c0"), clamp(tone + (x - 200) / 620 - (y - 480) / 900 + (r() - 0.5) * 0.12)) });
  };
  sheet([[112, 470], [262, 462], [276, 505], [268, 640], [282, 716], [168, 730], [150, 640], [150, 512]], 0.32);
  sheet([[268, 452], [402, 444], [430, 498], [424, 590], [440, 672], [330, 690], [312, 600], [306, 502]], 0.5);
  const print = (x0, x1, y0, y1, lean) => { for (let y = y0; y < y1; y += 15) d.line([[x0 + lean(y), y], [x1 + lean(y) - d.random() * 26, y - 3]], { colour: "#5b4038", width: 3.4, pressure: 0.72, wobble: 2 }); };
  print(166, 254, 524, 704, (y) => (y > 640 ? (y - 640) * 0.16 : 0));
  print(326, 408, 516, 664, (y) => (y > 600 ? (y - 600) * 0.2 : 0));

  // Frege, standing, seen from the side.
  const coat = round([[585, 286], [628, 292], [660, 330], [676, 400], [680, 500], [690, 612], [676, 640], [560, 644], [536, 620], [540, 500], [528, 400], [540, 326]]);
  const dark = (x, y, r) => mix(rgb("#17111a"), rgb("#5a3130"), clamp((x - 585) / 160) * 0.7 + r() * 0.08);
  d.fill([[562, 630], [618, 632], [612, 764], [566, 764]], { angle: 88, width: 15, length: 110, pressure: 1.15, colour: dark });
  d.fill([[620, 630], [674, 632], [668, 756], [626, 756]], { angle: 88, width: 15, length: 110, pressure: 1.15, colour: dark });
  d.fill([[560, 752], [634, 756], [646, 774], [560, 774]], { angle: 0, width: 9, pressure: 1.2, colour: INK });
  d.fill([[622, 746], [688, 748], [706, 766], [622, 766]], { angle: 0, width: 9, pressure: 1.2, colour: INK });
  d.fill(coat, { angle: 80, width: 17, length: 120, pressure: 1.2, colour: dark });
  d.fill(coat, { angle: 66, width: 9, spacing: 15, length: 60, pressure: 0.66, colour: (x, y, r) => mix(dark(x, y, r), rgb("#7d4a4a"), 0.4) });

  // The head: back of the skull, brow, nose, beard.
  const head = round([[592, 176], [622, 164], [654, 172], [670, 196], [672, 214], [684, 234], [672, 242], [668, 262], [640, 286], [604, 280], [584, 246], [580, 206]]);
  const skin = (x, y, r) => mix(rgb("#7c4236"), rgb("#ffc878"), clamp((x - 604) / 74) + (r() - 0.5) * 0.14);
  d.fill(head, { angle: 70, width: 9, length: 40, pressure: 1.2, edge: 1, colour: skin });
  const hair = (x, y, r) => mix(rgb("#4d3a3a"), rgb("#c9b08e"), clamp((x - 575) / 110) * 0.7 + r() * 0.2);
  d.fill(round([[582, 184], [610, 158], [646, 158], [664, 176], [640, 180], [622, 200], [618, 240], [600, 268], [580, 244], [574, 212]]), { angle: 100, width: 7, length: 34, pressure: 1.15, edge: 2, colour: hair });
  d.fill(round([[622, 246], [650, 244], [676, 246], [684, 268], [676, 304], [656, 334], [636, 322], [618, 288]]), { angle: 96, width: 7, length: 44, pressure: 1.2, edge: 4, colour: (x, y, r) => mix(rgb("#6d5650"), rgb("#f3dcae"), clamp((x - 618) / 70) + (r() - 0.5) * 0.3) });
  d.line([[650, 205], [668, 203]], { colour: "#3a2420", width: 5, pressure: 1.1 });
  d.line([[656, 214], [667, 214]], { colour: "#2a191a", width: 4.5, pressure: 1.1 });
  d.line([[652, 246], [682, 250]], { colour: "#8d6f5c", width: 6, pressure: 1 });
  d.line([[668, 178], [674, 208], [686, 235]], { colour: "#fff0b0", width: 4, pressure: 1.05 });
  // White collar.
  d.line([[606, 286], [628, 300], [640, 296]], { colour: "#f7e6c0", width: 8, pressure: 1.1 });

  // The morning on his edge.
  for (const p of [[[646, 306], [664, 334]], [[666, 340], [677, 392]], [[678, 404], [681, 470]], [[682, 486], [684, 545]], [[676, 650], [673, 744]]])
    d.line(p, { colour: "#ffb938", width: 7, pressure: 0.85, wobble: 3, taper: 0.5 });

  // His arm hangs, and the letter hangs from it.
  d.fill(round([[592, 322], [628, 330], [642, 420], [652, 510], [656, 548], [624, 552], [606, 470], [590, 400]]), { angle: 82, width: 13, length: 90, pressure: 1.2, colour: (x, y, r) => mix(dark(x, y, r), rgb("#6d3b32"), 0.4) });
  d.line([[592, 330], [594, 400], [608, 470], [624, 548]], { colour: "#0f0b11", width: 5, pressure: 1 });
  d.fill(round([[628, 546], [654, 544], [662, 566], [654, 586], [634, 582]]), { angle: 70, width: 7, length: 24, pressure: 1.2, colour: "#e7a063" });
  d.fill([[640, 566], [702, 556], [726, 640], [662, 654]], { angle: 78, width: 10, length: 70, pressure: 1.25, edge: 1, colour: (x, y, r) => mix(rgb("#fff6d6"), rgb("#ffe58c"), r() * 0.6) });
  for (let i = 0; i < 5; i++) d.line([[656 + i * 3, 584 + i * 13], [698 + i * 4 - d.random() * 12, 577 + i * 13]], { colour: "#7a5a48", width: 2.6, pressure: 0.8 });

  // His shadow runs back into the room.
  d.fill([[556, 770], [650, 768], [520, 800], [330, 800]], { angle: 172, width: 12, length: 90, pressure: 0.95, colour: "#1c1319" });

  // The stroke.
  for (let i = 0; i < 9; i++) d.line([[741 + (i % 5) * 6, 14 + d.random() * 10], [741 + (i % 5) * 6, 616 + d.random() * 12]], { colour: "#1534c4", width: 13, pressure: 1.3, wobble: 3, vary: 0.05, taper: 0.02 });
  return d;
}
