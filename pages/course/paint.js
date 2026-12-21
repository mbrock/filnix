// Draws the scenes of a course page in front of the reader. A
// <figure data-scene="NAME.js"> gets a canvas, and its strokes are laid
// when it comes into view, over a few seconds, or at once for a reader
// who asked for less motion. Its button draws it again.
const SECONDS = 7;
const still = matchMedia("(prefers-reduced-motion: reduce)");

for (const figure of document.querySelectorAll("figure[data-scene]")) {
  const canvas = figure.querySelector("canvas"), again = figure.querySelector("button");
  let run = 0;
  const paint = async () => {
    const mine = ++run;
    const { default: scene } = await import(new URL(figure.dataset.scene, document.baseURI));
    const wanted = (canvas.clientWidth * Math.min(devicePixelRatio, 2)) / 1200;
    const drawing = scene({ scale: Math.max(0.5, Math.min(1.5, wanted)) });
    canvas.width = drawing.W;
    canvas.height = drawing.H;
    const pen = canvas.getContext("2d"), image = pen.createImageData(drawing.W, drawing.H);
    const show = () => { drawing.pixels(image.data); pen.putImageData(image, 0, 0); };
    if (still.matches) { drawing.lay(); show(); return; }
    const start = performance.now(), all = drawing.strokes.length;
    const step = (now) => {
      if (mine !== run) return;
      const t = Math.min(1, Math.max(0, now - start) / (SECONDS * 1000));
      const more = drawing.lay(Math.max(1, Math.ceil(all * t) - drawing.next));
      show();
      if (more) requestAnimationFrame(step);
    };
    requestAnimationFrame(step);
  };
  new IntersectionObserver((seen, watch) => {
    if (seen.some((e) => e.isIntersecting)) { watch.disconnect(); paint(); }
  }, { threshold: 0.25 }).observe(figure);
  if (again) again.onclick = paint;
}
