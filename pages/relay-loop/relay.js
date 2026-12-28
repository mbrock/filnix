(() => {
  const { lines, edit, expected, runs } = relayRuns;
  const byId = id => document.getElementById(id);
  const el = (name, value, cls) => {
    const node = document.createElement(name);
    if (value != null) node.textContent = value;
    if (cls) node.className = cls;
    return node;
  };
  const names = ["Read p", "Write p+1", "Write p"];
  const offsets = byId("offsets");
  for (let i = 0; i < 9; i++) {
    const th = el("th", i);
    th.scope = "col";
    offsets.append(th);
  }

  function show(run) {
    const { p, out, before, after, events, last } = runs[run];
    const denied = out.length === 3;
    const matches = denied ? (run === "write" ? out[2] === 12480 : out[2] === 12416) : expected.every((byte, i) => byte === after[2][i]);
    byId("address").textContent = "p = " + p + " · " + (8208 - p) + " bytes left";
    byId("outcome").textContent = denied ? "Report address " + out[0] : "Return " + out[1];
    byId("experiment").classList.toggle("denied", denied);
    byId("caption").textContent = denied
      ? "The offsets start at p. A cross marks a byte outside the object."
      : run === "counter"
        ? "The offsets start at p. The digits 1 and 0 stand for byte values."
        : "The offsets start at p. Shading shows the eight bytes used by each instruction.";
    const table = byId("states");
    table.replaceChildren();

    function row(name, memory, cls, index) {
      const tr = el("tr", null, cls);
      const th = el("th", name);
      th.scope = "row";
      tr.append(th);
      if (memory) {
        const [addr, size] = events[index] || [];
        memory.forEach((v, i) => {
          const value = v === null ? "×" : v < 32 ? v : String.fromCharCode(v);
          const cell = el("td", value);
          if (v === null) {
            cell.className = "outside";
            cell.setAttribute("aria-label", "Outside the object");
          } else if (p + i >= addr && p + i < addr + size) {
            cell.className = ["loaded", "shifted", "restored"][index];
          }
          if (cls === "actual" && v !== expected[i]) cell.className = "diff";
          tr.append(cell);
        });
      } else {
        const cell = el("td", index === events.length ? "The check stops here." : "This store never runs.");
        cell.colSpan = 9;
        if (index === events.length) cell.className = "blocked";
        tr.append(cell);
      }
      table.append(tr);
    }
    row("Input", before);
    names.forEach((name, i) => row(name, after[i], i === 2 && !denied ? "actual" : "", i));
    if (!denied) row("Reference", expected, "expected");
    byId("safety").textContent = "The assembly audit passes.";
    byId("agreement").textContent = matches ? "The result matches the reference." : "The last byte is wrong.";
    byId("agreement").className = matches ? "match" : "different";
    byId("reason").textContent = {
      original: "The first store moves H into the ninth byte. The last store restores the first eight letters without another check. Both checks refer to the same object.",
      counter: "The first store writes the count, one, as eight bytes. The last store restores the letters. It leaves zero where the reference loop writes H.",
      write: "The read fits exactly. The word at p + 1 would cross the end of the object. The second check stops the first store, so only the read runs.",
      read: "An eight-byte read cannot fit in seven bytes. The first check stops the loop before it reads any object data."
    }[run];

    const verdict = (pc, pass) => last === pc ? "Jump to the failure handler." : pass;
    const effects = [
      "Put p in the address register.", "Reload the capability.", "Is the capability null?",
      "Continue with the bounds check.", "Compare p with the lower bound.",
      "The address is at or above the start.", "Read the end of the object.",
      "Subtract the width of the word.", "The subtraction fits.",
      "Compare p with 8200.", verdict(36, "The whole word fits."),
      "Read the word into %r10.", "Compute p + 1.", "Select the shifted address.",
      "Reload the same capability.", "Read the end again.", "Subtract the width.",
      "The subtraction fits.", "Compare p + 1 with 8200.", verdict(45, "The shifted word fits."),
      "Test the object’s flags.", "The object permits writes.",
      run === "counter" ? "Store the count from %r12." : "Store the word from %r10.",
      "Select p again.", "Write the word without another check."
    ];
    const instructions = byId("instructions");
    instructions.replaceChildren();
    lines.slice(0, last - 25).forEach((line, i) => {
      const pc = i + 26;
      const tr = el("tr");
      const td = el("td");
      td.append(el("code", run === "counter" && pc === 48 ? edit : line));
      tr.append(td, el("td", effects[i]));
      if (pc === last || pc === 37 || pc === 48) tr.className = "picked";
      instructions.append(tr);
    });
  }

  byId("edits").addEventListener("change", e => show(e.target.value));
  show(byId("edits").querySelector("input:checked").value);
  byId("experiment").hidden = false;
})();
