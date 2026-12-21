// Russell's repair as a house at night. Each floor holds things made only
// of what is on the floor below, and at each landing there is a blue door
// where somebody checks what is carried up.
import { Drawing, rgb, mix, round, clamp } from "../pastel.js";

const LIGHT = rgb("#ffd21f"), NIGHT = rgb("#241a30");

export default function house({ scale = 1 } = {}) {
  const d = new Drawing(1200, 800, { seed: 1908, scale, paper: "#d8c7b0" });
  const sky = (x, y, r) => mix(NIGHT, rgb("#8a4a55"), clamp((y - 250) / 640) * 0.85 + (r() - 0.5) * 0.07);
  d.fill([[0, 0], [1200, 0], [1200, 720], [0, 720]], { angle: 24, width: 27, length: 190, pressure: 1, colour: sky });
  d.fill([[0, 0], [1200, 0], [1200, 500], [0, 500]], { angle: 14, width: 13, spacing: 30, length: 90, pressure: 0.62, colour: (x, y, r) => mix(sky(x, y, r), rgb("#5d4a78"), 0.5) });
  for (let i = 0; i < 46; i++) { const x = d.random() * 1200, y = d.random() * 330; d.line([[x, y], [x + 4, y + 1]], { colour: "#ffe9a0", width: 3 + d.random() * 4, pressure: 1.2 }); }
  d.fill([[0, 706], [1200, 698], [1200, 800], [0, 800]], { angle: -3, width: 22, length: 200, pressure: 1.1, colour: (x, y, r) => mix(rgb("#1a1218"), rgb("#5a3a28"), clamp(1 - Math.abs(x - 600) / 560) * 0.7 + r() * 0.1) });

  // Three lit rooms, open toward us, and a stair at the side.
  const L = 300, R = 800, floors = [[548, 706], [376, 534], [204, 362]];
  d.fill([[L - 26, 184], [1000, 184], [1000, 712], [L - 26, 712]], { angle: 88, width: 22, length: 170, pressure: 1.2, colour: (x, y, r) => (x > 800 ? mix(rgb("#6b4030"), rgb("#93613c"), r()) : mix(rgb("#2a1a20"), rgb("#4d2f2c"), r())) });
  d.fill([[L - 60, 190], [560, 74], [1036, 190]], { angle: 13, width: 18, length: 150, pressure: 1.2, colour: (x, y, r) => mix(rgb("#3a1f25"), rgb("#8d3f33"), r() * 0.8) });
  for (const [top, foot] of floors) {
    d.fill([[L, top], [R, top], [R, foot], [L, foot]], { angle: 82, width: 21, length: 120, pressure: 1.2, edge: 1,
      colour: (x, y, r) => mix(rgb("#fff0ac"), rgb("#f39a2a"), clamp(Math.hypot((x - 550) / 330, (y - top - 30) / 190) * 0.75 + (r() - 0.5) * 0.2)) });
    for (let i = 0; i < 2; i++) d.line([[L - 24, foot + 6 + i * 6], [1000, foot + 6 + i * 6]], { colour: i ? "#2a1a1c" : "#8a5230", width: 9, pressure: 1.2, curve: false });
    d.line([[550, top], [550, top + 22]], { colour: "#3a2020", width: 3, pressure: 1.1 });
    d.line([[538, top + 28], [562, top + 28]], { colour: "#fffbe6", width: 17, pressure: 1.4 });
  }

  // What each floor holds: things, boxes of things, chests of boxes.
  const thing = (x, y, s = 1) => d.fill(round([[x - 9 * s, y], [x, y - 10 * s], [x + 9 * s, y], [x, y + 9 * s]]), { angle: 35, width: 6 * s, length: 20, pressure: 1.35, edge: 1, colour: (a, b, r) => mix(rgb("#8f2f28"), rgb("#c9512f"), r()) });
  const box = (x, y, w, h, c, body) => {
    d.fill([[x, y - h], [x + w, y - h], [x + w, y], [x, y]], { angle: 4, width: 9, length: 70, pressure: 1.3, edge: 1, colour: (a, b, r) => mix(body, [0, 0, 0], r() * 0.13) });
    d.line([[x, y - h], [x + w, y - h], [x + w, y], [x, y], [x, y - h]], { colour: c, width: 5, pressure: 1.25, curve: false, wobble: 1 });
  };
  for (const [x, y] of [[352, 688], [392, 694], [441, 686], [486, 694], [534, 688], [585, 694], [628, 687], [676, 694], [720, 688], [760, 694]]) thing(x, y, 1.15);
  const pale = rgb("#ffe7ae");
  [[340, 2], [452, 3], [580, 1], [682, 2]].forEach(([x, n]) => { box(x, 524, 84, 54, "#5a2c22", pale); for (let i = 0; i < n; i++) thing(x + 84 * ((i + 1) / (n + 1)), 498, 0.95); });
  [[350, [1, 2]], [580, [2, 1]]].forEach(([x, inside]) => {
    box(x, 352, 176, 92, "#3a1c1c", rgb("#e9b768"));
    inside.forEach((n, i) => { box(x + 16 + i * 78, 340, 64, 44, "#5a2c22", pale); for (let k = 0; k < n; k++) thing(x + 16 + i * 78 + 64 * ((k + 1) / (n + 1)), 318, 0.75); });
  });

  // The stair, and somebody carrying a box up it to the next blue door.
  for (const [k, foot] of [[0, 706], [1, 534]].values()) for (let i = 0; i < 9; i++) {
    const flip = k % 2, x = flip ? 978 - i * 17 : 838 + i * 17, y = foot - i * 19;
    d.line([[x - 14, y - 8], [x + 16, y - 8]], { colour: mix(rgb("#ffc258"), rgb("#d98636"), i / 9), width: 9, pressure: 1.25 });
  }
  for (const foot of [706, 534, 362]) {
    d.fill([[804, foot - 92], [832, foot - 92], [832, foot], [804, foot]], { angle: 89, width: 10, pressure: 1.4, edge: 1, vary: 0.05, colour: "#1534c4" });
    d.line([[826, foot - 44], [828, foot - 42]], { colour: "#ffe28a", width: 5, pressure: 1.3 });
  }
  const X = 916, Y = 600;
  d.fill([[X - 10, Y - 40], [X + 12, Y - 40], [X + 18, Y + 6], [X + 4, Y + 6], [X, Y - 14], [X - 8, Y + 14], [X - 20, Y + 14]], { angle: 84, width: 7, pressure: 1.35, colour: "#120c12" });
  d.fill(round([[X - 12, Y - 92], [X + 8, Y - 94], [X + 16, Y - 60], [X + 12, Y - 36], [X - 12, Y - 36]]), { angle: 80, width: 8, pressure: 1.35, colour: (x, y, r) => mix(rgb("#1c1218"), rgb("#7a3a30"), r() * 0.6) });
  d.fill(round([[X - 6, Y - 116], [X + 8, Y - 118], [X + 14, Y - 104], [X + 4, Y - 92], [X - 8, Y - 98]]), { angle: 50, width: 6, length: 16, pressure: 1.35, colour: "#d99055" });
  d.line([[X, Y - 80], [X + 26, Y - 66]], { colour: "#2a171a", width: 8, pressure: 1.3 });
  box(X + 20, Y - 48, 42, 32, "#3a1c1c", pale);
  thing(X + 41, Y - 64, 0.7);
  return d;
}
