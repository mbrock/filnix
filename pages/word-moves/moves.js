(() => {
  const {initial, ir, runs} = window.wordMoves;
  const byId = id => document.getElementById(id);
  const figure = byId("replay");
  const values = initial.map((_, i) => i);
  const cases = byId("cases");
  const steps = figure.querySelector(".steps");
  const cellRows = {};

  for (const id of ["offsets", "reference", "native"]) {
    cellRows[id] = values.map(i => {
      const cell = document.createElement("span");
      cell.setAttribute("role", id === "offsets" ? "columnheader" : "cell");
      cell.textContent = i;
      byId(id).append(cell);
      return cell;
    });
  }

  const buttons = ir.map((_, i) => {
    const button = document.createElement("button");
    button.type = "button";
    button.addEventListener("click", () => select(i));
    steps.append(button);
    return button;
  });

  // An index of -1 represents a check that rejects the call.
  let index = 1;
  let mode = "original";
  const actions = [
    "The first eight bytes now sit in the register. A load leaves the buffer alone.",
    "The store writes 0 through 7 one place to the right. Look at offset 8.",
    "The next load starts with 7. It reads the byte that the previous store just replaced.",
    "The store puts that 7 at offset 0. Both halves of the buffer now hold the same word.",
    "The load crosses the middle of the buffer. Its seventh byte comes from offset 8.",
    "The last store puts the 7 at offset 14 too. The function returns."
  ];
  const edits = [
    "The first instruction that touches the buffer now writes zeros from the register. The IR reads the original word.",
    "The register still holds zeros. This store overwrites offset 8, where the IR writes 7.",
    "The machine reads a word starting with zero. The IR reads a word starting with 7.",
    "The store copies the zero at offset 8 back to offset 0. The error now affects both halves.",
    "The load picks up the zero at offset 8 as its seventh byte. The IR still sees 7 there.",
    "The last store copies the zero to offset 14. The safety certificate passes even though two bytes differ."
  ];

  function select(i) {
    const run = runs[mode];
    index = Math.min(Math.max(0, i), run.steps.length - 1);
    const step = run.steps[index];
    const expected = ir[index];
    const pending = step?.pending;
    const edited = mode === "edited";
    const denied = mode === "denied";
    const before = !step || pending;
    const blocked = mode === "fault";
    const verb = step?.write ? "Store" : "Load";
    const comparison = byId("comparison");

    buttons.forEach((button, j) => {
      const item = run.steps[j] || ir[j];
      const label = (item.write ? "Store" : "Load") + " +" + item.offset;
      button.textContent = label;
      button.setAttribute("aria-label", "Step " + (j + 1) + ", " + label);
      button.setAttribute("aria-pressed", j === index);
      button.disabled = !run.steps[j];
    });
    byId("prev").disabled = index <= 0;
    byId("next").disabled = index >= run.steps.length - 1;
    byId("counter").textContent = denied ? "Bounds check" : "Step " + (index + 1) + " of " + ir.length;
    byId("action").textContent = denied ? "The check fails" :
      pending ? "The load faults" : verb + " at offset " + step.offset;
    byId("assembly").textContent = denied ?
      "p = " + run.address + "     end = 8208\np + 16 = " + (run.address + 16) :
      step.asm.join("\n");
    byId("range").textContent = denied ? "No access" :
      (pending ? "Attempted" : step.write ? "Wrote" : "Read") +
      " bytes " + step.offset + "–" + (step.offset + 7);
    figure.dataset.action = before ? "blocked" : step.write ? "store" : "load";

    const machine = step?.memory ?? initial;
    const source = expected?.memory ?? initial;
    let differences = 0;
    for (const j of values) {
      const active = step && j >= step.offset && j < step.offset + 8;
      const different = machine[j] !== source[j];
      if (different) differences++;
      const missing = j === run.hole;
      const native = cellRows.native[j];
      const reference = cellRows.reference[j];
      reference.textContent = source[j];
      native.textContent = missing ? "×" : machine[j];
      if (missing) native.setAttribute("aria-label", "Unmapped");
      else native.removeAttribute("aria-label");
      native.classList.toggle("hole", missing);
      native.classList.toggle("different", different);
      reference.classList.toggle("different", different);
      for (const row of Object.values(cellRows)) row[j].classList.toggle("active", !!active);
    }
    byId("ir-word").textContent = denied ? "No load" : expected.word.join(" ");
    byId("register").textContent = denied ? "No load" : step.word.join(" ");
    comparison.textContent = denied ? "No data access" : pending ? "One byte missing" :
      differences === 0 ? "Buffers agree" : differences + " bytes differ";
    comparison.classList.toggle("warning", differences > 0 || before);

    let detail = denied ?
      "The pointer moved from 8192 to " + run.result[0] + ". The check rejects a span one byte past the end. Neither program touches the buffer." :
      pending ? "The IR can read the word. The machine needs byte 12 and stops before changing the register. The first store stays in memory." :
      edited ? edits[index] : actions[index];
    if (blocked && !pending) detail += " The × marks an unmapped byte.";
    byId("explain").textContent = detail;
  }

  cases.addEventListener("change", event => {
    mode = event.target.value;
    select(mode === "fault" ? runs.fault.steps.length - 1 :
      mode === "edited" ? 0 : index < 0 ? 1 : index);
  });
  byId("prev").addEventListener("click", () => select(index - 1));
  byId("next").addEventListener("click", () => select(index + 1));
  steps.addEventListener("keydown", event => {
    if (!["ArrowLeft", "ArrowRight", "Home", "End"].includes(event.key)) return;
    event.preventDefault();
    const jump = event.key === "Home" ? 0 : event.key === "End" ? ir.length - 1 :
      buttons.indexOf(event.target) + (event.key === "ArrowRight" ? 1 : -1);
    select(jump);
    buttons[index]?.focus();
  });
  select(index);
  figure.hidden = false;
})();
