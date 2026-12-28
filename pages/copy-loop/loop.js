(() => {
  "use strict";
  const { ir, runs } = copyLoopRuns;
  const byId = id => document.getElementById(id);
  const prose = {
    quiet: "The helper returns without changing the buffer. The second load reads AABCDEFG, so the third byte becomes A.",
    fast: "Nobody requested a poll. The processor skips the helper and goes straight back to the check. It still copies twice.",
    changed: "The helper replaces the first A with X. The second load reads XABCDEFG. Both copies run at the original addresses.",
    early: "The new count is already zero. The processor returns before testing the poll flag. It misses the second load and store."
  };

  function cell(row, value, scope) {
    const element = document.createElement(scope ? "th" : "td");
    if (scope) element.scope = scope;
    element.textContent = value;
    row.append(element);
    return element;
  }
  for (let i = 0; i < ir[0].length; i++) cell(byId("offsets"), i, "col");

  function memoryRow(label, data, className = "") {
    const row = byId("states").insertRow();
    row.className = className;
    cell(row, label, "row");
    if (!data) {
      const blank = cell(row, "The loop has already exited.");
      blank.colSpan = ir[0].length;
      return;
    }
    [...data].forEach((letter, i) => {
      const slot = cell(row, letter);
      if (className === "actual" && letter !== ir.at(-1)[i]) slot.className = "diff";
      else if (letter === "A") slot.className = "a";
      else if (letter === "X") slot.className = "x";
    });
  }

  function effects(f, after) {
    switch (f.pc) {
      case 21: return "The count starts at " + f.saved + ".";
      case 36: return "The check passes.";
      case 38: return "The load reads " + f.word + ".";
      case 40: return "The store starts at offset 1.";
      case 41: return "The new count is " + f.next + ".";
      case 43: return after.pc === 44 ? "The loop continues." : "The loop exits.";
      case 44: return "%r12 now holds " + f.saved + ".";
      case 47: return after.pc === 49 ? "The runtime wants a call." : "The code skips the call.";
      case 49: return f.memory[0] === "X" ? "The helper writes X." : "The buffer stays the same.";
      case 53: return "The check runs again.";
      case 62: return "The function returns.";
    }
    throw new Error("Unrecognized instruction " + f.pc);
  }

  function show(key) {
    const { frames, events } = runs[key];
    const stores = frames.filter(f => f.pc === 40);
    const update = frames.find(f => f.pc === 41);
    const back = frames.find(f => f.pc === 53);
    const final = frames.at(-1).memory;
    byId("decrement").textContent = update.instruction;
    byId("counter").textContent = "The count goes from " + update.saved + " to " + update.next + ".";
    byId("states").replaceChildren();
    memoryRow("At entry", frames[0].memory);
    memoryRow("First copy", stores[0].memory);
    memoryRow("Before trip 2", back?.memory);
    memoryRow("On return", final, "actual");
    memoryRow("IR result", ir.at(-1), "expected");
    byId("accesses").textContent = events.length === 4 ? "The loop copies twice." : "The loop copies once.";
    byId("agreement").textContent = final === ir.at(-1) ? "The bytes match." : "The bytes differ.";
    byId("agreement").className = final === ir.at(-1) ? "match" : "different";
    byId("reason").textContent = prose[key];

    byId("instructions").replaceChildren();
    frames.forEach((frame, i) => {
      const row = byId("instructions").insertRow();
      const code = document.createElement("code");
      code.textContent = frame.instruction;
      cell(row, "").append(code);
      cell(row, effects(frame, frames[i + 1]));
      if (frame.pc === 49 || (key === "early" && frame.pc === 41)) row.className = "picked";
    });
  }
  byId("edits").addEventListener("change", event => show(event.target.value));
  show(byId("edits").querySelector("input:checked").value);
  byId("experiment").hidden = false;
})();
