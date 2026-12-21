// A pastel box. A drawing is a list of strokes, laid one after another on
// paper with a tooth: a stick leaves pigment on the peaks of the grain and
// reaches the valleys only when it is pressed. The same code draws in the
// page, a few strokes at a time, and in Node, where draw.mjs writes a PNG.

export const rgb = (hex) => [1, 3, 5].map((i) => parseInt(hex.slice(i, i + 2), 16) / 255);
export const mix = (a, b, t) => a.map((x, i) => x + (b[i] - x) * t);
export const clamp = (x, a = 0, b = 1) => (x < a ? a : x > b ? b : x);
const smooth = (a, b, x) => { const t = clamp((x - a) / (b - a)); return t * t * (3 - 2 * t); };

function random(seed) {
  let s = seed >>> 0;
  return () => {
    s = (s + 0x6d2b79f5) >>> 0;
    let t = Math.imul(s ^ (s >>> 15), 1 | s);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

// Tiling value noise, and the paper made of it.
const N = 256;
function noiseTable(seed) {
  const r = random(seed);
  return Float32Array.from({ length: N * N }, r);
}
function noise(t, x, y) {
  const xi = Math.floor(x), yi = Math.floor(y), fx = x - xi, fy = y - yi;
  const u = fx * fx * (3 - 2 * fx), v = fy * fy * (3 - 2 * fy);
  const x0 = xi & 255, x1 = (xi + 1) & 255, y0 = (yi & 255) * N, y1 = ((yi + 1) & 255) * N;
  const a = t[y0 + x0] + (t[y0 + x1] - t[y0 + x0]) * u;
  return a + (t[y1 + x0] + (t[y1 + x1] - t[y1 + x0]) * u - a) * v;
}

export class Drawing {
  // width and height are the drawing's own units; scale is pixels per unit.
  constructor(width, height, { seed = 1, scale = 1, paper = "#efe6d2" } = {}) {
    Object.assign(this, { width, height, scale, W: Math.round(width * scale), H: Math.round(height * scale) });
    this.random = random(seed);
    this.paper = rgb(paper);
    this.table = noiseTable(seed + 99);
    this.strokes = [];
    this.next = 0;
    const n = this.W * this.H;
    this.colour = new Float32Array(n * 3);
    this.body = new Float32Array(n); // how thick the pigment lies
    this.grain = new Float32Array(n);
    for (let y = 0, i = 0; y < this.H; y++) for (let x = 0; x < this.W; x++, i++) {
      const X = x / scale, Y = y / scale;
      const g = 0.5 * noise(this.table, X * 0.62, Y * 0.62) + 0.3 * noise(this.table, X * 0.27 + 40, Y * 0.31)
        + 0.2 * noise(this.table, X * 0.09, Y * 0.9 + 7);
      this.grain[i] = smooth(0.18, 0.82, g);
      const tone = 0.97 + 0.05 * g;
      for (let c = 0; c < 3; c++) this.colour[i * 3 + c] = this.paper[c] * tone;
    }
  }

  // One stroke through points [x, y]. colour is a hex string, a triple, or
  // a function of the place, for light that changes across a surface.
  line(points, { colour = "#222222", width = 8, pressure = 0.8, wobble = 0, taper = 0.15, vary = 0.035, curve = true } = {}) {
    const r = this.random;
    let p = points.map(([x, y]) => [x + (r() - 0.5) * wobble, y + (r() - 0.5) * wobble]);
    if (curve && p.length > 2) p = spline(p);
    const mid = p[p.length >> 1];
    let c = typeof colour === "function" ? colour(mid[0], mid[1], r) : colour;
    if (typeof c === "string") c = rgb(c);
    const light = (r() - 0.5) * 2 * vary;
    c = c.map((v) => clamp(v + light + (r() - 0.5) * vary));
    this.strokes.push({ p, c, width: width * (0.85 + 0.3 * r()), pressure: pressure * (0.88 + 0.24 * r()), taper, seed: (r() * 1e9) | 0 });
    return this;
  }

  // A shape filled the way a hand fills it: side by side strokes at an
  // angle, a little uneven, that stop near the edge.
  fill(shape, { angle = 60, spacing, width = 12, length = 130, edge = 3, bend = 0, ...how } = {}) {
    const r = this.random, a = (angle * Math.PI) / 180, cos = Math.cos(a), sin = Math.sin(a);
    const turn = ([x, y]) => [x * cos + y * sin, -x * sin + y * cos];
    const back = ([x, y]) => [x * cos - y * sin, x * sin + y * cos];
    const q = shape.map(turn), step = spacing ?? width * 0.62;
    const ys = q.map((v) => v[1]);
    for (let y = Math.min(...ys) + step * 0.3; y < Math.max(...ys); y += step * (0.8 + 0.4 * r())) {
      const xs = [];
      q.forEach(([x0, y0], i) => {
        const [x1, y1] = q[(i + 1) % q.length];
        if ((y0 <= y) !== (y1 <= y)) xs.push(x0 + ((y - y0) / (y1 - y0)) * (x1 - x0));
      });
      xs.sort((m, n) => m - n);
      for (let i = 0; i + 1 < xs.length; i += 2) {
        for (let x = xs[i] - r() * edge; x < xs[i + 1];) {
          const end = Math.min(x + length * (0.6 + 0.8 * r()), xs[i + 1] + (r() - 0.4) * edge);
          if (end - x > 1.5) {
            const dy = (r() - 0.5) * step * 0.6, b = bend * (end - x);
            this.line([[x, y], [(x + end) / 2, y + b + dy], [end, y + dy * 0.5]].map(back), { width, ...how });
          }
          if (end >= xs[i + 1] - edge - width * 0.3) break;
          x = end - width * 0.3;
        }
      }
    }
    return this;
  }

  // Lay the next n strokes on the paper. False when none are left.
  lay(n = Infinity) {
    const end = Math.min(this.strokes.length, this.next + n);
    for (; this.next < end; this.next++) this.#lay(this.strokes[this.next]);
    return this.next < this.strokes.length;
  }

  #lay({ p, c, width, pressure, taper, seed }) {
    const { scale: s, W, H, grain, colour, body, table } = this;
    const half = (width * s) / 2, off = seed % 251;
    let total = 0;
    const at = p.map((q, i) => (total += i ? Math.hypot(q[0] - p[i - 1][0], q[1] - p[i - 1][1]) * s : 0));
    const fade = Math.max(1, taper * Math.min(total, width * s * 5));
    for (let i = 0; i + 1 < p.length; i++) {
      const ax = p[i][0] * s, ay = p[i][1] * s, dx = p[i + 1][0] * s - ax, dy = p[i + 1][1] * s - ay;
      const len = Math.hypot(dx, dy);
      if (len < 1e-3) continue;
      const ux = dx / len, uy = dy / len;
      const first = i === 0 ? -half * 0.4 : 0, last = len + (i + 2 === p.length ? half * 0.4 : half * 0.15);
      const x0 = Math.max(0, Math.floor(Math.min(ax, ax + dx) - half - 1)), x1 = Math.min(W - 1, Math.ceil(Math.max(ax, ax + dx) + half + 1));
      const y0 = Math.max(0, Math.floor(Math.min(ay, ay + dy) - half - 1)), y1 = Math.min(H - 1, Math.ceil(Math.max(ay, ay + dy) + half + 1));
      for (let y = y0; y <= y1; y++) for (let x = x0; x <= x1; x++) {
        const rx = x + 0.5 - ax, ry = y + 0.5 - ay, d = rx * ux + ry * uy;
        if (d < first || d > last) continue;
        const v = (-rx * uy + ry * ux) / half;
        if (v < -1 || v > 1) continue;
        const along = at[i] + d;
        // The end of a stick is broken: some of its width presses harder.
        const streak = noise(table, (v * half) / s * 0.55 + off, along / s * 0.012 + off * 3);
        const v2 = v * v;
        const press = pressure * (1 - v2 * v2) * (0.55 + 0.85 * streak)
          * Math.min(1, 0.35 + (along + half * 0.4) / fade, 0.35 + (total - along + half * 0.4) / fade);
        const k = y * W + x;
        const a = smooth(0, 0.42, press - (1 - grain[k]) * 0.72);
        if (a <= 0) continue;
        const shade = (streak - 0.5) * 0.09;
        for (let ch = 0; ch < 3; ch++) colour[k * 3 + ch] += (c[ch] + shade - colour[k * 3 + ch]) * a * 0.93;
        body[k] += (0.35 + streak - body[k]) * a * 0.55;
      }
    }
  }

  // The drawing as RGBA bytes, lit from the upper left so the pigment
  // shows its thickness.
  pixels(out = new Uint8ClampedArray(this.W * this.H * 4)) {
    const { W, H, colour, body, grain } = this;
    for (let y = 0, k = 0; y < H; y++) for (let x = 0; x < W; x++, k++) {
      const l = x ? k - 1 : k, u = y ? k - W : k;
      const slope = (body[k] - body[l] + body[k] - body[u]) * 0.11 + (grain[k] - grain[l] + grain[k] - grain[u]) * 0.03;
      for (let c = 0; c < 3; c++) out[k * 4 + c] = (colour[k * 3 + c] + slope) * 255;
      out[k * 4 + 3] = 255;
    }
    return out;
  }
}

function spline(p) {
  const out = [];
  for (let i = 0; i + 1 < p.length; i++) {
    const a = p[i - 1] ?? p[i], b = p[i], c = p[i + 1], d = p[i + 2] ?? c;
    const n = Math.max(2, Math.ceil(Math.hypot(c[0] - b[0], c[1] - b[1]) / 9));
    for (let j = 0; j < n; j++) {
      const t = j / n;
      out.push([0, 1].map((k) => 0.5 * (2 * b[k] + (c[k] - a[k]) * t + (2 * a[k] - 5 * b[k] + 4 * c[k] - d[k]) * t * t
        + (3 * b[k] - a[k] - 3 * c[k] + d[k]) * t * t * t)));
    }
  }
  out.push(p[p.length - 1]);
  return out;
}
// A closed outline through a few points, for shapes that are not polygons.
export const round = (p) => spline([p[p.length - 1], ...p, p[0], p[1]]).filter(([x, y], i, all) => i > 0 && i < all.length - 1);
