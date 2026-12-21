// A meadow by the river, late in the day. A runner lies on his back in the
// grass, and a strip of squared paper crosses the whole field beside him.
// The pencil he holds up over one square is the blue stroke.
import { Drawing, rgb, mix, clamp } from "../pastel.js";
import { ribbon, pale, blob } from "./ribbon.js";

const SUN = rgb("#ffd21f"), CREAM = rgb("#fff3c4"), EMBER = rgb("#f08a2c"), DARK = rgb("#1c1a17");

export default function meadow({ scale = 1 } = {}) {
  const d = new Drawing(1200, 800, { seed: 1935, scale, paper: "#ecdcb4" });
  const sx = 905, sy = 246;
  const far = (x, y) => Math.hypot((x - sx) / 900, (y - sy) / 330);

  // The sky, and the sun just over the trees.
  d.fill([[0, 0], [1200, 0], [1200, 320], [0, 320]], { angle: 6, width: 25, length: 260, pressure: 1.02,
    colour: (x, y, r) => mix(mix(SUN, EMBER, clamp(far(x, y) * 0.95 - 0.1 + (r() - 0.5) * 0.22)), rgb("#9a5a63"), clamp(far(x, y) * 1.05 - 0.62)) });
  d.fill([[0, 0], [1200, 0], [1200, 300], [0, 300]], { angle: 14, width: 13, spacing: 34, length: 120, pressure: 0.66,
    colour: (x, y, r) => mix(CREAM, rgb("#ffb04a"), clamp(far(x, y) * 1.1 + (r() - 0.5) * 0.3)) });
  d.fill(blob([[sx - 62, sy], [sx - 40, sy - 46], [sx, sy - 62], [sx + 44, sy - 44], [sx + 62, sy], [sx + 40, sy + 46], [sx, sy + 60], [sx - 44, sy + 44]]),
    { angle: 8, width: 13, length: 130, pressure: 1.35, edge: 1, colour: (x, y, r) => mix([1, 1, 0.92], CREAM, r()) });

  // Trees along the river, and a church tower a long way off.
  const wood = (x, y, r) => mix(mix(rgb("#3b2b33"), rgb("#6e4a34"), clamp(1.1 - Math.abs(x - sx) / 520)), rgb("#c9762c"), clamp(0.75 - Math.abs(x - sx) / 210) * 0.7 + r() * 0.06);
  d.fill([[498, 318], [498, 262], [506, 252], [512, 236], [518, 252], [528, 262], [528, 318]], { angle: 88, width: 8, pressure: 1.2, edge: 1, colour: wood });
  const tree = (x, w, h, foot = 330) => {
    const p = blob([[x - w * 0.5, foot], [x - w * 0.56, foot - h * 0.42], [x - w * 0.3, foot - h * 0.82], [x + w * 0.02, foot - h], [x + w * 0.34, foot - h * 0.78], [x + w * 0.55, foot - h * 0.36], [x + w * 0.46, foot]]);
    d.fill(p, { angle: 98 + (d.random() - 0.5) * 30, width: 13, length: 50, pressure: 1.15, edge: 6, colour: wood });
  };
  for (const [x, w, h] of [[20, 150, 170], [118, 120, 120], [205, 110, 150], [292, 100, 86], [370, 120, 62], [440, 90, 46], [590, 130, 50], [676, 90, 72], [742, 100, 48], [840, 130, 34], [960, 120, 40], [1050, 90, 86], [1112, 100, 128], [1186, 130, 176]]) tree(x, w, h);

  // The river takes the light.
  d.fill([[0, 322], [1200, 322], [1200, 352], [0, 346]], { angle: 1, width: 9, length: 150, pressure: 1.15,
    colour: (x, y, r) => mix(rgb("#fff0ae"), rgb("#a7683e"), clamp(Math.abs(x - sx) / 520 + (r() - 0.5) * 0.35)) });

  // Grass, in gold far off and in deep green near us.
  const grass = (x, y, r) => {
    const near = clamp((y - 345) / 455), side = Math.abs(x - sx + (y - 345) * 0.55) / 780;
    const gold = clamp(1.12 - near * 0.95 - side * 0.8 + (r() - 0.5) * 0.24);
    return mix(mix(rgb("#26301f"), rgb("#66702c"), clamp(gold * 1.5)), rgb("#f3b52e"), clamp(gold * 1.35 - 0.42));
  };
  d.fill([[0, 346], [1200, 350], [1200, 800], [0, 800]], { angle: 3, width: 24, length: 200, pressure: 1.12, colour: grass });
  const blade = (x, y, h, c) => d.line([[x, y], [x + h * 0.08, y - h * 0.6], [x + h * (0.16 + d.random() * 0.3), y - h]], { colour: c, width: 2.5 + h * 0.06, pressure: 1.02, taper: 0.7 });
  const field = (y0, y1, n, gap = () => false) => {
    const all = Array.from({ length: n }, () => { const y = y0 + (y1 - y0) * d.random() ** 0.8; return [d.random() * 1200, y]; }).sort((a, b) => a[1] - b[1]);
    for (const [x, y] of all) if (!gap(x, y)) blade(x, y, 7 + (y - 340) * 0.13, (px, py, r) => mix(grass(px, py, r), r() < 0.42 ? rgb("#f7c84a") : DARK, 0.18 + r() * 0.24));
  };
  field(352, 640, 1250);

  // The long shadows of the trees come toward us.
  for (const [x, w, h] of [[1112, 60, 200], [1050, 40, 130], [676, 30, 120], [205, 60, 190], [118, 60, 170]]) {
    const lean = (x - sx) * 0.75;
    d.fill([[x - w / 2, 354], [x + w / 2, 354], [x + w + lean, 354 + h], [x - w + lean, 354 + h]], { angle: 4, width: 9, spacing: 7, length: 80, edge: 16, pressure: 0.95, colour: (px, py, r) => mix(rgb("#262a20"), grass(px, py, r), 0.45) });
  }

  // The strip of paper, over the rise and out of the picture on both sides.
  const digits = [1, 0, 1, 1, null, 0, 1, null, 1, 1, 0, null, 1, 0, 0, 1, null];
  const strip = ribbon(d, [[-60, 742, 6, -62], [90, 716, 5, -60], [230, 690, 3, -56], [390, 694, 1, -52], [545, 700, -1, -48], [690, 664, -4, -43], [820, 606, -5, -36], [945, 570, -4, -30], [1060, 566, -2, -26], [1150, 548, -3, -22], [1260, 512, -4, -18]],
    { paper: pale((x, y) => clamp(0.5 + x / 1500)), mark: (i) => digits[(i * 7) % digits.length], long: 1.02, back: "#2b2a1c" });

  // The runner. His head is to the left, one knee is up.
  const white = (x, y, r) => mix(rgb("#9c7a66"), rgb("#fff0c4"), clamp((x - 200) / 260 + (600 - y) / 160 + (r() - 0.5) * 0.15));
  const skin = (x, y, r) => mix(rgb("#8a4a34"), rgb("#ffc070"), clamp((x - 60) / 420 + (606 - y) / 130 + (r() - 0.5) * 0.14));
  d.fill([[176, 628], [640, 622], [662, 640], [150, 648]], { angle: 1, width: 10, length: 120, pressure: 1.2, colour: "#1f2318" });
  const limb = (p, w, colour) => { for (let k = -1; k <= 1; k++) d.line(p.map(([x, y]) => [x + k * w * 0.1, y + k * w * 0.24]), { colour, width: w * 0.66, pressure: 1.3, taper: 0.03 }); };
  limb([[432, 612], [520, 616], [604, 618]], 24, (x, y, r) => mix(skin(x, y, r), rgb("#6d3a2c"), 0.35));
  limb([[602, 612], [612, 592]], 17, "#3a2422");
  d.fill(blob([[262, 580], [330, 572], [400, 580], [420, 600], [408, 624], [330, 628], [262, 624], [246, 602]]), { angle: 4, width: 12, length: 70, pressure: 1.3, edge: 1, colour: white });
  d.fill(blob([[396, 578], [440, 566], [474, 548], [486, 566], [462, 604], [420, 626], [394, 620]]), { angle: -24, width: 11, length: 60, pressure: 1.3, edge: 1, colour: (x, y, r) => mix(rgb("#2a1f26"), rgb("#7a4a3c"), clamp((x - 400) / 130) + r() * 0.1) });
  limb([[462, 566], [506, 524]], 27, skin);
  limb([[508, 526], [526, 570], [540, 614]], 20, skin);
  limb([[532, 618], [566, 620]], 15, "#3a2422");
  // The arm under his head, and the head on it with the face to the sky.
  limb([[290, 616], [236, 628], [176, 610]], 17, (x, y, r) => mix(skin(x, y, r), rgb("#5d3228"), 0.5));
  d.line([[262, 596], [242, 598]], { colour: (x, y, r) => mix(skin(x, y, r), rgb("#6d3a2c"), 0.3), width: 20, pressure: 1.3 });
  d.line([[272, 583], [244, 586]], { colour: skin, width: 17, pressure: 1.35, taper: 0.02 });
  d.fill(blob([[186, 592], [196, 570], [212, 566], [224, 558], [231, 566], [246, 568], [254, 582], [250, 600], [230, 612], [204, 612], [190, 604]]), { angle: 20, width: 7, length: 30, pressure: 1.3, edge: 0, colour: skin });
  d.fill(blob([[176, 598], [180, 576], [194, 564], [208, 565], [204, 578], [212, 590], [222, 600], [220, 612], [198, 616], [182, 610]]), { angle: 70, width: 7, length: 26, pressure: 1.3, edge: 1, colour: (x, y, r) => mix(rgb("#22161a"), rgb("#6d4128"), r() * 0.6) });
  d.line([[214, 572], [217, 579]], { colour: "#3a1f1c", width: 3.6, pressure: 1.1 });
  d.line([[242, 572], [241, 580]], { colour: "#7a3a2c", width: 3.4, pressure: 1.1 });
  // The other arm holds the pencil up.
  limb([[296, 584], [322, 536], [330, 498]], 19, skin);
  d.fill(blob([[320, 498], [332, 484], [344, 490], [344, 504], [330, 510]]), { angle: 20, width: 7, length: 18, pressure: 1.3, colour: "#ffc987" });
  for (let i = 0; i < 4; i++) d.line([[332 + i * 2.5, 522], [332 + i * 2.5, 400 + i * 2]], { colour: "#1534c4", width: 7, pressure: 1.4, vary: 0.05, taper: 0.02 });
  // The sun on his far edge.
  for (const p of [[[300, 572], [350, 568], [394, 575]], [[470, 550], [506, 512]], [[514, 530], [529, 568]]]) d.line(p, { colour: "#ffdf6a", width: 5, pressure: 1, taper: 0.5 });

  // Grass in front of him and over the edges of the paper.
  const top = (x) => { const q = strip.find((s) => s[1][0] >= x); return q ? q[0][1] : 0; };
  for (let i = 0; i < 260; i++) { const x = d.random() * 1200, y = top(x) + 6 + d.random() * 12; blade(x, y, 16 + d.random() * 22 * (1.2 - x / 1600), (px, py, r) => mix(grass(px, py, r), r() < 0.35 ? rgb("#e0b13a") : DARK, 0.3)); }
  for (let i = 0; i < 90; i++) blade(150 + d.random() * 480, 636 + d.random() * 10, 14 + d.random() * 20, (px, py, r) => mix(rgb("#39431f"), rgb("#d9a52f"), r() * 0.7));
  for (let i = 0; i < 620; i++) { const x = d.random() * 1240 - 30, y = top(x) + 34 + d.random() ** 0.8 * 210; if (y < 850) blade(x, y, 34 + d.random() * 44, (px, py, r) => mix(rgb("#1d2318"), rgb(r() < 0.25 ? "#b98a2a" : "#4d5a26"), r() * 0.8)); }
  return d;
}
