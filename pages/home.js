// The picture follows one successful allocation on Fil-C's x86-64 ABI.
// Open the same five lines, with the allocation failure path, in nanofil.
const story = document.querySelector('.story');
const get = selector => story.querySelector(selector);
const lines = [...story.querySelectorAll('.source text')];
const body = lines.map(line => line.textContent);
body.splice(1, 0, 'if (!a) return 1;');
const source = `#include <stdlib.h>

int main(void) {
    ${body.join('\n    ')}
    return 0;
}
`;
get('#compile').hash = new URLSearchParams({ src: btoa(source), name: 'lifetime.c' });

const words = [...get('.allocation').children].reverse();
const [first, second] = get('.checks').children;
const value = words[1].querySelector('.value');
const extent = get('.extent text');
const routes = [...story.querySelectorAll('.route')];
const lengths = routes.map(path => path.getTotalLength());
const parcel = get('.parcel');
const marker = get('.cursor');
const base = get('.base');
const aliasPin = get('.alias');
const barrier = get('.barrier');
const impact = get('.impact');
const bounds = get('.extent path');
const play = get('.playback');
const steps = [...story.querySelectorAll('.transport button + button')];
const reduced = matchMedia('(prefers-reduced-motion: reduce)');

// One clock for the code, the checked writes and the captions. Selecting a
// step shows its settled frame, including when reduced motion is enabled.
const ends = [3, 6, 9.5, 13, 17.5];
const duration = ends.at(-1);
// Once a pose has settled, sleep until the next beat.
const settled = [1.65, 4, 8.15, 10.15, 15];
let time = reduced.matches ? duration - .1 : 0;
let playing = !reduced.matches;
let visible = false;
let frame;
let previous;
let wake;
let current = -1;

const progress = (t, start, end) => Math.min(1, Math.max(0, (t - start) / (end - start)));
const ease = t => t * t * (3 - 2 * t);

function pose(element, opacity, x = 0, y = 0, scale = 1) {
  element.style.opacity = opacity;
  element.style.transform = `translate(${x}px, ${y}px) scale(${scale})`;
}

function draw(t) {
  const step = ends.findIndex(end => t < end);
  if (current !== step) {
    current = step;
    story.dataset.step = step;
    steps.forEach((button, i) => {
      if (i === step) button.setAttribute('aria-current', 'step');
      else button.removeAttribute('aria-current');
    });
    get('.parcel text').textContent = step === 4 ? '99' : '42';
    extent.textContent = step >= 3 ? 'freed · 0 bytes' : '16 bytes';
  }

  const at = (start, end) => ease(progress(t, start, end));
  const alias = at(.85, 1.65);
  const check = at(3, 3.65);
  const freed = at(9.5, 10.15);
  const blocked = at(13, 13.45);
  const store = at(6.45, 7.5);
  const hit = at(13.45, 14.45);

  // The cursor visits both dereferences when the compiler inserts checks.
  const row = [t < 1 ? 0 : 1, 2, 2, 3, 4][step];
  lines.forEach((line, i) => line.classList.toggle('active', i === row || (step === 1 && i === 4)));
  pose(marker, 1, 0, 36 * row);
  pose(first, check, 184 + 22 * (1 - check), 94);
  const other = at(3.35, 4);
  pose(second, other, 184 + 22 * (1 - other), 166);
  pose(get('.pass'), at(6, 6.4));
  pose(get('.fail'), at(14.25, 14.55));

  // The target rises out of the allocation. Free drops it back in place.
  const lift = 12 * (alias - freed);
  words.forEach((word, i) => {
    const enter = at(i * .12, .55 + i * .12);
    pose(word, .42 + .58 * enter, 250 + i * 100,
      331 - i * 45 + 23 * (1 - enter) - (i === 1 ? lift : 0));
  });
  const bounce = Math.sin(Math.PI * progress(t, 7.43, 7.86));
  const stored = store === 1 ? '42' : '0';
  if (value.textContent !== stored) value.textContent = stored;
  value.style.fontSize = `${42 + 11 * bounce}px`;
  pose(base, 1 - freed, 250, 258);
  const writing = step === 2 ? at(6, 6.45) - at(7.7, 8.15) : blocked;
  pose(aliasPin, alias * (1 - writing), 250 + 100 * alias,
    258 - 45 * alias - 18 * Math.sin(Math.PI * alias));
  bounds.style.transform = `scaleX(${1 - freed})`;
  pose(barrier, freed, 350, 238, freed);

  // A checked value travels along the line to p. The second value hits
  // the closed gate and rebounds, without ever changing the stored word.
  if (step !== 2 && step !== 4) {
    for (const route of routes) route.style.opacity = 0;
    parcel.style.opacity = 0;
    impact.style.opacity = 0;
    return;
  }
  const rejected = step === 4;
  const route = routes[rejected ? 1 : 0];
  const length = lengths[rejected ? 1 : 0];
  const distance = (rejected ? hit : store) * length;
  const point = route.getPointAtLength(distance);
  const recoil = at(14.45, 14.66) - at(14.66, 15);
  route.style.strokeDasharray = `${distance} ${length}`;
  routes[0].style.opacity = step === 2 ? 1 - at(7.5, 7.95) : 0;
  routes[1].style.opacity = rejected ? 1 - at(14.5, 14.92) : 0;
  pose(parcel, writing * (rejected ? 1 : 1 - at(7.37, 7.5)),
    point.x + recoil * 12, point.y - recoil * 21);
  pose(impact, recoil, 350, 217, .8 + .5 * at(14.45, 15));
}

function tick(now) {
  if (previous !== undefined) time = (time + (now - previous) / 1000) % duration;
  previous = now;
  draw(time);
  if (time >= settled[current]) {
    wake = setTimeout(() => { frame = requestAnimationFrame(tick); }, (ends[current] - time) * 1000);
  } else {
    frame = requestAnimationFrame(tick);
  }
}

function sync() {
  clearTimeout(wake);
  cancelAnimationFrame(frame);
  previous = undefined;
  get('.captions').setAttribute('aria-live', playing ? 'off' : 'polite');
  play.classList.toggle('paused', !playing);
  play.setAttribute('aria-label', playing ? 'Pause animation' : 'Play animation');
  draw(time);
  if (playing && visible && !document.hidden) frame = requestAnimationFrame(tick);
}

play.addEventListener('click', () => {
  playing = !playing;
  sync();
});
steps.forEach((button, i) => {
  button.title = button.getAttribute('aria-label');
  button.addEventListener('click', () => {
    playing = false;
    time = settled[i];
    sync();
  });
});
reduced.addEventListener('change', () => {
  if (reduced.matches) {
    playing = false;
    time = settled[current];
    sync();
  }
});
document.addEventListener('visibilitychange', sync);
new IntersectionObserver(([entry]) => {
  visible = entry.intersectionRatio >= .35;
  sync();
}, { threshold: .35 }).observe(story);
get('.transport').hidden = false;
sync();

// Copy the original spelling, including punctuation omitted by the drawing.
for (const example of document.querySelectorAll('.code-example')) {
  const button = document.createElement('button');
  button.type = 'button';
  button.textContent = 'Copy';
  button.setAttribute('aria-live', 'polite');
  const pre = example.querySelector('pre');
  let reset;
  button.addEventListener('click', async () => {
    try {
      await navigator.clipboard.writeText(pre.textContent);
      button.textContent = 'Copied';
    } catch {
      example.querySelector('details').open = true;
      window.getSelection().selectAllChildren(pre);
      button.textContent = 'Selected';
    }
    clearTimeout(reset);
    reset = setTimeout(() => { button.textContent = 'Copy'; }, 1800);
  });
  example.append(button);
}
