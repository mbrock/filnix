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
