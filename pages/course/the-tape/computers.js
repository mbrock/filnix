// A room of computers at night, each at a lamp, and one tape that passes
// from desk to desk. The nearest of them judges the square before her, and
// her pencil is the blue stroke.
import { Drawing, rgb, mix, clamp } from "../pastel.js";
import { ribbon, pale, blob } from "./ribbon.js";

const LAMP = rgb("#ffd21f"), DARK = rgb("#191218");

export default function computers({ scale = 1 } = {}) {
  const d = new Drawing(1200, 800, { seed: 77, scale, paper: "#dcc9a6" });
  // Each place: where the front edge of the desk stands, and how big it is.
  const seats = [[1128, 424, 0.37], [892, 462, 0.52], [566, 516, 0.74], [118, 598, 1.08]];
  const light = (x, y) => seats.reduce((s, [a, b, k]) => s + clamp(1 - Math.hypot((x - a - 120 * k) / (300 * k), (y - b + 95 * k) / (250 * k))) ** 1.4, 0);

  // The wall, its tall windows, and the night in them.
  const wall = (x, y, r) => mix(mix(rgb("#221820"), rgb("#5b3a3c"), clamp(0.2 + light(x, y) * 0.75 + (r() - 0.5) * 0.1)), rgb("#c98a3a"), clamp(light(x, y) - 0.35) * 0.5);
  d.fill([[0, 0], [1200, 0], [1200, 460], [0, 660]], { angle: 80, width: 26, length: 190, pressure: 1.08, colour: wall });
  for (const [x, w, y0, y1] of [[60, 190, -20, 330], [372, 142, 20, 322], [612, 104, 56, 316], [800, 78, 84, 312], [944, 58, 104, 308], [1056, 44, 120, 306], [1144, 34, 130, 304]]) {
    d.fill([[x, y0], [x + w, y0 + w * 0.06], [x + w, y1], [x, y1 + w * 0.05]], { angle: 84, width: 15, length: 120, pressure: 1.15, edge: 1, colour: (px, py, r) => mix(rgb("#241a3a"), rgb("#6a4a86"), clamp((py - y0) / (y1 - y0) * 0.75 + (r() - 0.5) * 0.2)) });
    for (const f of [0, 0.5, 1]) d.line([[x + w * f, y0], [x + w * f, y1]], { colour: "#150f14", width: Math.max(3, w * 0.055), pressure: 1.2, curve: false });
    for (const f of [0.33, 0.66]) d.line([[x, y0 + (y1 - y0) * f], [x + w, y0 + (y1 - y0) * f]], { colour: "#150f14", width: Math.max(3, w * 0.045), pressure: 1.2, curve: false });
  }
  // The floor.
  d.fill([[0, 640], [1200, 436], [1200, 800], [0, 800]], { angle: -8, width: 22, length: 200, pressure: 1.08, colour: (x, y, r) => mix(mix(rgb("#17111a"), rgb("#4a2c28"), clamp((y < 660 ? 0.35 : 0.2) + light(x, y - 60) * 0.7 + (r() - 0.5) * 0.12)), rgb("#b06a2c"), clamp(light(x, y - 40) - 0.5) * 0.4) });

  const digit = [1, 0, 1, 1, 0, null, 1, 0, 0, 1];
  let coming;
  for (const [n, [X, Y, k]] of seats.entries()) {
    const p = (x, y) => [X + x * k, Y + y * k], shape = (...q) => q.map(([x, y]) => p(x, y));
    const glow = (x, y) => clamp(1.15 - Math.hypot(x - (X + 168 * k), (y - (Y - 60 * k)) * 1.05) / (330 * k));
    const lit = (dark, bright) => (x, y, r) => mix(rgb(dark), rgb(bright), clamp(glow(x, y) + (r() - 0.5) * 0.14));
    const w = (v) => Math.max(3, v * k);
    // The pool of light behind.
    d.fill(blob(shape([40, -10], [70, -130], [160, -190], [262, -140], [310, -10])), { angle: 76, width: w(20), spacing: w(23), length: 62 * k, pressure: 0.5, colour: (x, y, r) => mix(LAMP, rgb("#e88a2a"), r() * 0.7) });
    // Chair and skirts, below the desk.
    for (const x of [-108, -34]) d.line(shape([x, 40], [x - 4, 196]), { colour: "#120c11", width: w(9), pressure: 1.2 });
    d.line(shape([-116, 46], [-26, 44]), { colour: "#120c11", width: w(12), pressure: 1.2 });
    d.fill(blob(shape([-104, -8], [-20, -2], [52, 28], [66, 60], [58, 178], [26, 180], [14, 76], [-60, 52], [-108, 36])), { angle: 30, width: w(16), length: 90 * k, pressure: 1.3, colour: lit("#130d14", "#51303a") });
    d.fill(shape([20, 176], [74, 180], [86, 192], [20, 194]), { angle: 0, width: w(8), pressure: 1.3, colour: "#0d090d" });
    // The person, bent toward the light.
    const wool = lit(["#1b1420", "#20151a", "#1a1712", "#221318", "#17111a"][n], ["#a2624a", "#8a5a6a", "#9c7038", "#a34a3a", "#8d4f3a"][n]);
    d.fill(blob(shape([-112, 20], [-108, -70], [-72, -132], [-26, -140], [2, -112], [10, -56], [-8, 22])), { angle: 74, width: w(17), length: 95 * k, pressure: 1.3, edge: 1, colour: wool });
    d.fill(blob(shape([-52, -118], [-18, -112], [22, -54], [72, -26], [104, -20], [100, -4], [58, -2], [2, -24], [-40, -66])), { angle: 38, width: w(12), length: 80 * k, pressure: 1.3, edge: 1, colour: (x, y, r) => mix(wool(x, y, r), rgb("#d98a4a"), 0.18) });
    // Head, hair, and a line for an eye that looks down.
    const face = lit("#6d3a30", "#ffd08a");
    d.fill(blob(shape([-34, -196], [-2, -200], [18, -186], [24, -168], [32, -154], [22, -148], [18, -132], [0, -122], [-26, -130], [-40, -160])), { angle: 62, width: w(8), length: 34 * k, pressure: 1.3, edge: 0, colour: face });
    const hair = lit("#1a1014", ["#a5764a", "#4a3426", "#8a4a2c", "#5b3a2a", "#8f5b35"][n]);
    d.fill(blob(n % 2 ? shape([-44, -186], [-22, -212], [8, -212], [20, -196], [-4, -190], [-16, -172], [-20, -148], [-40, -148])
      : shape([-46, -184], [-24, -212], [8, -210], [20, -192], [-2, -186], [-10, -160], [-18, -132], [-44, -128], [-54, -152])), { angle: 110, width: w(8), length: 34 * k, pressure: 1.3, edge: 1, colour: hair });
    d.line(shape([4, -168], [18, -166]), { colour: "#3a1f1c", width: w(4), pressure: 1.1 });
    d.line(shape([-30, -128], [-2, -118]), { colour: "#e8cf9e", width: w(7), pressure: 1.1 });

    // The desk.
    d.fill(shape([56, 24], [312, 24], [306, 190], [286, 190], [282, 70], [92, 70], [88, 190], [66, 190]), { angle: 88, width: w(13), length: 120 * k, pressure: 1.25, colour: lit("#160f12", "#4d2c22") });
    d.fill(shape([28, 2], [318, 2], [326, 26], [22, 26]), { angle: 1, width: w(10), length: 140 * k, pressure: 1.3, edge: 1, colour: lit("#3a2019", "#d98a35") });
    // The tape comes from the desk behind, lies over this one, and hangs off.
    const h = 34 * k, over = p(300, 6), end = p(20, 8);
    const lay = ribbon(d, n === 0 ? [[1300, 428, 0, -h], [over[0], over[1], 0, -h], [p(160, 5)[0], p(160, 5)[1], 0, -h], [end[0], end[1], 0, -h]]
      : [coming, [(coming[0] + over[0]) / 2, Math.max(coming[1], over[1]) + 50 * k, 0, -h * 0.86], [over[0], over[1], 0, -h], [p(160, 5)[0], p(160, 5)[1], 0, -h], [end[0], end[1], 0, -h]],
      { paper: pale((x, y) => clamp(0.12 + glow(x, y) * 1.1)), mark: (i) => digit[(i + n * 3) % 10], back: "#2a1712" });
    coming = [end[0], end[1], 0, -h];
    // The lamp.
    d.line(shape([246, -8], [246, -96]), { colour: "#120c10", width: w(8), pressure: 1.3 });
    d.line(shape([222, -4], [272, -4]), { colour: "#120c10", width: w(11), pressure: 1.3 });
    d.fill(shape([192, -92], [300, -92], [272, -146], [220, -146]), { angle: 86, width: w(12), length: 70 * k, pressure: 1.35, edge: 1, colour: (x, y, r) => mix(LAMP, rgb("#fff6cf"), r()) });
    // The hand, and what it writes with.
    d.fill(blob(shape([92, -30], [114, -34], [124, -20], [114, -8], [94, -6])), { angle: 20, width: w(7), length: 20 * k, pressure: 1.3, colour: "#f3b673" });
    if (n < 3) d.line(shape([116, -10], [124, -58]), { colour: "#4a2a1a", width: w(5), pressure: 1.2 });
    else for (let i = 0; i < 5; i++) d.line(shape([116 + i * 2, -8], [116 + i * 2, -150 + i * 2]), { colour: "#1534c4", width: 11, pressure: 1.4, vary: 0.05, taper: 0.02 });
  }
  // It goes on out of the picture.
  ribbon(d, [[coming[0] + 34, coming[1], 0, -37], [coming[0] - 110, coming[1] + 66, 0, -44], [-90, 650, 0, -52]], { paper: pale(() => 0.3), mark: (i) => digit[i % 10] });
  return d;
}
