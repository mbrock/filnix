// A closed curve through a few points. Unlike pastel.js's round it passes
// each point once, so a fill leaves no gap near the first one.
export function closed(p) {
  const out = [], n = p.length;
  for (let i = 0; i < n; i++) {
    const [a, b, c, d] = [-1, 0, 1, 2].map((k) => p[(i + k + n) % n]);
    const steps = Math.max(2, Math.ceil(Math.hypot(c[0] - b[0], c[1] - b[1]) / 9));
    for (let j = 0; j < steps; j++) {
      const t = j / steps;
      out.push([0, 1].map((k) => 0.5 * (2 * b[k] + (c[k] - a[k]) * t + (2 * a[k] - 5 * b[k] + 4 * c[k] - d[k]) * t * t
        + (3 * b[k] - a[k] - 3 * c[k] + d[k]) * t * t * t)));
    }
  }
  return out;
}
