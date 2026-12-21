// node pages/course/draw.mjs SCENE.js OUT.png [SCALE]: draws a scene, a
// module whose default export takes a Drawing's class and gives a Drawing.
import { deflateSync } from "node:zlib";
import { writeFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { resolve } from "node:path";

const [scene, out, scale = "1"] = process.argv.slice(2);
const draw = (await import(pathToFileURL(resolve(scene)))).default;
const t0 = performance.now(), d = draw({ scale: +scale });
d.lay();
const rgba = d.pixels(), rows = Buffer.alloc((d.W * 3 + 1) * d.H);
for (let y = 0, o = 0, i = 0; y < d.H; y++) {
  rows[o++] = 0;
  for (let x = 0; x < d.W; x++, i += 4) { rows[o++] = rgba[i]; rows[o++] = rgba[i + 1]; rows[o++] = rgba[i + 2]; }
}
const table = Array.from({ length: 256 }, (_, n) => { for (let k = 0; k < 8; k++) n = n & 1 ? 0xedb88320 ^ (n >>> 1) : n >>> 1; return n >>> 0; });
const crc = (b) => { let c = 0xffffffff; for (const x of b) c = table[(c ^ x) & 255] ^ (c >>> 8); return (c ^ 0xffffffff) >>> 0; };
const chunk = (type, data) => {
  const body = Buffer.concat([Buffer.from(type), data]), n = Buffer.alloc(4), e = Buffer.alloc(4);
  n.writeUInt32BE(data.length); e.writeUInt32BE(crc(body));
  return Buffer.concat([n, body, e]);
};
const head = Buffer.alloc(13);
head.writeUInt32BE(d.W, 0); head.writeUInt32BE(d.H, 4); head.set([8, 2, 0, 0, 0], 8);
writeFileSync(out, Buffer.concat([Buffer.from([137, 80, 78, 71, 13, 10, 26, 10]), chunk("IHDR", head), chunk("IDAT", deflateSync(rows)), chunk("IEND", Buffer.alloc(0))]));
console.log(`${out}: ${d.W}×${d.H}, ${d.strokes.length} strokes, ${Math.round(performance.now() - t0)} ms`);
