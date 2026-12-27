(() => {
  const {base, literal, expected, runs} = window.byteExperiment;
  const byId = id => document.getElementById(id);
  const bytesOf = word => word.toString(16).padStart(16, "0").match(/../g).reverse();
  const hex = n => "0x" + n.toString(16);
  const byteRow = byId("bytes");
  const values = [];

  for (let offset = -1; offset <= 8; offset++) {
    const cell = document.createElement("label");
    const choice = document.createElement("input");
    const number = document.createElement("span");
    const value = document.createElement("span");
    choice.type = "radio";
    choice.name = "version";
    choice.value = offset;
    choice.checked = offset === 7;
    choice.setAttribute("aria-label", "Load at offset " + offset);
    number.textContent = offset < 0 ? "−1" : offset;
    if (offset >= 0 && offset < 8) {
      values.push(value);
    } else {
      value.textContent = "·";
      cell.className = "outside";
    }
    if (offset === 3) cell.className = "requested";
    cell.append(choice, number, value);
    byteRow.append(cell);
  }

  const reasons = {
    "3": "This is the compiler’s output. The load reads the requested byte and the function returns " + expected + ".",
    "-1": "The caller in this run has a byte before the word. The store gives no guarantee that every caller does.",
    "8": "The address is just past the object. The machine stops at the load. It has no byte mapped there.",
    alternate: "The address moves to %r11 and the lower bound changes stack slots. Both checks can follow the new locations.",
    literal: "The store writes " + hex(runs.literal.word) + " instead of " + hex(literal) + ". The low byte changes, even though the returned byte stays the same.",
    extra: "Both reads are in bounds. The extra read changes the sequence of accesses even though the answer stays the same.",
    header: "The extra load reads a byte of the header at " + (base - 9) + ". The caller can’t authorize that data read. The function still returns " + expected + ".",
  };

  function showVerdict(id, yes) {
    const field = byId(id);
    field.textContent = yes ? "Pass" : "Refused";
    field.className = yes ? "passed" : "refused";
  }

  function show(name) {
    const run = runs[name];
    const bytes = bytesOf(run.word ?? literal);
    values.forEach((v, i) => { v.textContent = bytes[i]; });
    showVerdict("safety", run.safe);
    showVerdict("agreement", run.agrees);
    byId("answer").textContent = run.result ?? "No return";
    byId("reason").textContent = reasons[name] ??
      "The store covers all eight bytes, including byte " + name +
      ". The program asked for byte three, which holds " + hex(expected) + " (" + expected + " in decimal).";

    const events = byId("events");
    events.replaceChildren();
    for (const [address, size, write] of run.events ?? []) {
      const row = document.createElement("li");
      row.textContent = (write ? "Write " : "Read ") + address + (size > 1 ? "–" + (address + size - 1) : "");
      if (address < base || address >= base + 8) row.className = "outside";
      events.append(row);
    }
    // A blocked run has no completed trace.
    events.hidden = !run.events;

    const listing = byId("listing");
    listing.replaceChildren();
    for (const [pc, line] of Object.entries(runs.original.code)) {
      const replacement = run.code[pc];
      const row = document.createElement(replacement && replacement !== line ? "mark" : "span");
      row.textContent = pc + "   " + (replacement ?? line);
      listing.append(row);
    }
  }

  byId("trial").addEventListener("change", event => show(event.target.value));
  show(document.querySelector('#trial input:checked').value);
  byId("trial").hidden = false;
})();
