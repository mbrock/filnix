import runs from './campaigns.js';

const chart = document.querySelector('#runs');
const picker = chart.querySelector('select');
const matrix = chart.querySelector('.matrix');
const outcomes = chart.querySelector('.outcomes');
const names = chart.querySelector('.names');
const labels = {
  built: 'Built',
  'already-valid': 'Already in store',
  failed: 'Failed',
  'timed-out': 'Timed out',
};

function show(run) {
  const revision = document.createElement('a');
  revision.textContent = 'Source at ' + run.revision.slice(0, 7);
  revision.href = 'https://github.com/mbrock/filnix/tree/' + run.revision;
  names.replaceChildren(revision);
  matrix.replaceChildren();
  outcomes.replaceChildren();
  for (const [key, label] of Object.entries(labels)) {
    const targets = run[key];
    const count = document.createElement('b');
    count.className = key;
    count.textContent = label + ' ' + targets.length;
    outcomes.append(count);
    if (!targets.length) continue;

    const heading = document.createElement('strong');
    heading.className = key;
    heading.textContent = label;
    const list = document.createElement('code');
    list.textContent = targets.join(', ');
    names.append(heading, list);
    for (const name of targets) {
      const square = document.createElement('i');
      square.className = key;
      square.title = name + ' · ' + label;
      matrix.append(square);
    }
  }
  names.scrollTop = 0;
  chart.querySelector('summary').textContent =
    'All ' + matrix.childElementCount + ' targets by outcome';
}

runs.forEach(run => picker.add(new Option(run.title, run.id)));
picker.addEventListener('change', () => show(runs[picker.selectedIndex]));
show(runs[picker.selectedIndex]);
chart.hidden = false;
