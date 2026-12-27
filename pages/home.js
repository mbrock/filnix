const index = document.querySelector('#index');
const result = document.querySelector('output');
const array = document.querySelector('.memory');
const labels = array.querySelectorAll('.indices text');
const slots = [...array.querySelectorAll('.slot')].reverse();

function showRead() {
  const i = index.valueAsNumber;
  const past = i === slots.length;
  array.classList.toggle('past', past);
  slots.forEach((slot, n) => {
    slot.classList.toggle('chosen', n === i);
    labels[n].classList.toggle('chosen', n === i);
  });
  array.querySelector('.pointer').style.transform =
    `translate(${112 + i * 104}px, ${306 - i * 52 - (past ? 62 : 92)}px)`;
  result.textContent = past
    ? 'Reading a[4] would trigger a Fil-C panic.'
    : `Reading a[${i}] returns ${slots[i].textContent}.`;
}

index.parentElement.hidden = false;
index.addEventListener('input', showRead);
window.addEventListener('pageshow', showRead);
showRead();
