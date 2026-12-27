// The saved observations come from run_flow. No instruction executes in the browser.
(() => {
  "use strict";
  const byId = id => document.getElementById(id);
  const position = byId("position");
  const alter = byId("alter");
  const rows = [0, ...checks.lines.map((_, i) => i + 1)];
  const edited = rows.filter(i => i !== 17 && i !== 18);
  const numbers = () => alter.checked ? edited : rows;
  const pair = () => checks.runs.slice(alter.checked ? 2 : 0, alter.checked ? 4 : 2);
  const registers = ["RAX", "RCX", "R10", "R11", "RDX"];
  const buttons = [...document.querySelectorAll("button[data-position]")];
  const cards = pair().map((run, i) => {
    const node = document.createElement("section");
    const p = run[0][1][2];
    node.className = "run";
    node.innerHTML = `
      <h3><code>p = ${p}</code><span></span></h3>
      <div class="picture" aria-hidden="true">
        <div class="band">Header</div><div class="band object">Object</div>
        <div class="word header"><b>0</b><small>8184</small></div>
        <div class="word"><b>37</b><small>8192</small></div>
        <div class="word"><b>95</b><small>8200</small></div>
      </div>
      <div class="readout"><span></span><span></span></div>
      <p class="decision"></p>`;
    byId("runs").appendChild(node);
    return {
      badge: node.querySelector("h3 span"), text: node.querySelector("p"),
      cells: [...node.querySelectorAll(".word")], words: node.querySelectorAll(".readout span"),
      node, p, right: i === 1,
    };
  });

  function showCard(card, run, index, line) {
    const [target, [rax, rcx, r10, r11, , sf, of]] = run[index];
    const ended = line === 23;
    const second = line >= 15;
    const color = target ? "stop" : ended && card.right ? "wrong" : "active";
    card.node.dataset.status = color;
    card.badge.textContent = target ? "Load skipped" : ended ? card.right ? "Header read" : "Load complete"
      : line === 0 ? "Ready" : second ? "Second read" : "First read";
    card.cells.forEach((cell, i) => {
      cell.classList.toggle("selected", line > 0 && 8184 + i * 8 === rax);
    });
    card.words[0].textContent = line === 0 ? "Input " + card.p : "%rax " + rax;
    card.words[1].textContent = line < 14 ? "%rcx " + rcx : "%r11 " + r11;
    let message;
    if (target) message = "8184 is below 8192. The jump skips the load. R10 still holds 8184.";
    else if (ended) message = card.right
      ? "The altered code reads the header at 8184. R10 now holds " + r10 + "."
      : "The load reads " + r10 + " at 8192 and saves it in R10.";
    else if (line === 0) message = card.right
      ? "The pointer starts one word before the object."
      : "The pointer starts at the first word of the object.";
    else if (line < 14) message = "The first address is " + card.p + " + 8 = " + rax + ". It lies inside the object.";
    else if (line === 14) message = "The first load reads " + r11 + " at " + rax + ". R10 still holds " + r10 + ".";
    else if (line <= 16) message = "RAX now holds the original pointer address, " + rax + ".";
    else if (line === 17) message = "The sign flag is " + sf + " and overflow is " + of + ". " +
      (sf === of ? "The jump will fall through." : "The jump will branch away.");
    else if (line === 18) message = "8192 equals the lower bound. Execution continues to the flags test.";
    else if (line <= 20) message = "The object is live. The free bit is clear.";
    else message = "The address " + rax + " is aligned to eight bytes.";
    card.text.textContent = message;
  }

  const captions = [
    "The same instructions will run with two different arguments. Each box represents eight mapped bytes.",
    "The addition computes p + 8. The highlighted word is the target of the first read.",
    "The root slot at frame offset 40 supplies the lower bound of the object.",
    "The machine tests whether the lower bound is zero before it looks for an object header.",
    "Both pointers carry a nonzero lower bound.",
    "The check compares each address with the lower bound.",
    "Neither address lies below the object. These branches use the unsigned comparison.",
    "The machine reads the upper bound, 8208, from the header at address 8176.",
    "Subtracting the width leaves 8200 as the last possible start for an eight-byte read.",
    "The subtraction did not borrow.",
    "The machine compares the address in RAX with the last legal start in RDX.",
    "Neither address exceeds the last legal start.",
    "The low three bits tell us whether the address is a multiple of eight.",
    "Both first reads pass the alignment test.",
    "Both loads succeed. That establishes an upper bound for the next read, even in the run that began before the object.",
    "The second read uses p itself. The first check has already ruled out an overrun at the far end.",
    "The lower bound comes from the same root. Both runs still need a lower-bound test.",
    "The machine compares p with 8192. The next instruction branches when the sign and overflow flags differ.",
    "One instruction separates the runs. The signed jump takes the second run to the failure handler before the load.",
    "The half check tests bit 2 at address 8190. This is the runtime’s free bit.",
    "The object has not been freed, so the machine continues.",
    "The half check still requires eight-byte alignment.",
    "The alignment test passes. The next instruction is the load.",
    "Only the first run reads a second word. The other run has already left the sequence.",
  ];

  function instruction(line) {
    return line ? checks.lines[line - 1] : "Before execution";
  }

  function table() {
    const lines = numbers();
    const runs = pair();
    const host = byId("listing");
    host.replaceChildren();
    const table = document.createElement("table");
    const head = table.createTHead();
    const group = head.insertRow();
    const fields = head.insertRow();
    function label(row, content, span = 1) {
      const field = document.createElement("th");
      field.scope = span > 1 ? "colgroup" : "col";
      field.colSpan = span;
      field.textContent = content;
      row.appendChild(field);
    }
    label(group, alter.checked ? "Altered code" : "Compiler output");
    label(fields, "Instruction");
    for (const card of cards) {
      label(group, "p = " + card.p, registers.length);
      for (const r of registers) label(fields, r);
    }
    const body = table.createTBody();
    for (const [index, line] of lines.entries()) {
      const row = body.insertRow();
      const button = document.createElement("button");
      button.type = "button";
      button.textContent = (line ? String(line).padStart(2, "0") + "  " : "") + instruction(line);
      button.addEventListener("click", () => select(index));
      row.insertCell().appendChild(button);
      for (const run of runs) {
        const [target, values] = run[index];
        const skipped = index > 0 && run[index - 1][0];
        values.slice(0, registers.length).forEach((value, i) => {
          const cell = row.insertCell();
          cell.textContent = skipped ? "–" : value;
          if (target && !skipped) cell.classList.add("jump");
          if (index && !skipped && value !== run[index - 1][1][i]) cell.classList.add("changed");
        });
      }
    }
    host.appendChild(table);
  }

  function select(index) {
    position.value = index;
    const i = Number(position.value);
    const line = numbers()[i];
    const changed = alter.checked;
    byId("prev").disabled = !i;
    byId("next").disabled = i === Number(position.max);
    byId("compare").classList.toggle("altered", changed);
    byId("number").textContent = (changed ? "Altered · " : "") + (line ? "Line " + line : "Start");
    byId("operation").textContent = instruction(line);
    position.setAttribute("aria-valuetext", byId("number").textContent + ", " + instruction(line));
    const runs = pair();
    cards.forEach((card, j) => showCard(card, runs[j], i, line));
    for (const button of buttons) {
      button.disabled = changed && button.dataset.position === "18";
      button.setAttribute("aria-pressed", String(Number(button.dataset.position) === line));
    }
    let caption = captions[line];
    if (changed) {
      if (line === 16) caption = "The altered sequence omits lines 17 and 18. The next test checks only whether the object is live.";
      if (line === 23) caption = "With the lower-bound test removed, both runs read a second word. The IR forbids the read at 8184.";
      else if (line >= 19) caption += " Both runs continue.";
    }
    byId("caption").textContent = caption;
    byId("listing").querySelectorAll("tbody tr").forEach((row, j) => {
      row.classList.toggle("current", i === j);
      row.querySelector("button").setAttribute("aria-current", String(i === j));
    });
  }

  function go(line) {
    select(numbers().indexOf(line));
  }

  byId("prev").addEventListener("click", () => select(Number(position.value) - 1));
  byId("next").addEventListener("click", () => select(Number(position.value) + 1));
  position.addEventListener("input", () => select(Number(position.value)));
  buttons.forEach(b => b.addEventListener("click", () => go(Number(b.dataset.position))));
  alter.addEventListener("change", () => {
    position.max = numbers().length - 1;
    table();
    go(alter.checked ? 23 : 18);
  });
  table();
  go(18);
  byId("compare").hidden = false;
})();

// A procedure trace includes only executed instructions. Line indices refer to
// the complete assembly piece, so a taken branch leaves a gap in the listing.
(() => {
  "use strict";
  const byId = id => document.getElementById(id);
  const buttons = [...document.querySelectorAll("button[data-trace]")];
  const fields = ["Line", "RSP", "RBP", "RAX", "RCX", "RDX", "RDI", "RSI", "R10", "R11", "CF", "ZF", "SF", "OF", "Top frame"];
  const important = [1, 3, 5, 6, 14];
  const markers = {
    9: "Stack test", 25: "First read", 32: "Second read",
    36: "Return", 48: "Link frame", 52: "Report",
  };

  function show(i) {
    const {p, limit, events} = procedure.traces[i];
    const end = events.at(-1);
    const normal = end[0] === 36;
    const stack = end[0] === 9;
    const message = normal ? "The function returns " + end[5] + ". The caller’s frame pointer is back in RBP."
      : stack ? "The stack pointer equals the limit. The jump to the stack alarm precedes both reads."
      : "The " + (i === 1 ? "second" : "first") + " check fails. The reporter receives " + end[6] + " and the lower bound " + end[7] + ".";
    byId("args").textContent = "p = " + p + " · stack limit = " + limit;
    byId("outcome").textContent = message;
    byId("call-trace").classList.toggle("alarm", !normal);
    buttons.forEach((b, j) => b.setAttribute("aria-pressed", String(i === j)));
    const landmarks = byId("landmarks");
    landmarks.replaceChildren();
    const table = document.createElement("table");
    const header = table.createTHead().insertRow();
    const names = [0, ...fields.map((_, j) => j).filter(j => j > 0 && (important.includes(j) || byId("more").checked))];
    for (const j of names) {
      const field = document.createElement("th");
      field.scope = "col";
      field.textContent = j === 0 ? "Executed instruction" : fields[j];
      header.appendChild(field);
    }
    const body = table.createTBody();
    for (const [k, event] of events.entries()) {
      const line = event[0];
      const row = body.insertRow();
      const label = markers[line];
      if (label) {
        row.className = "key";
        const card = document.createElement("div");
        const title = document.createElement("span");
        const value = document.createElement("code");
        title.textContent = label;
        value.textContent = ({
          9: event[1] + (stack ? " = " : " > ") + limit,
          25: event[3] + " → " + event[9],
          32: event[3] + " → " + event[8],
          36: "RDX " + event[5],
          48: "Top " + event[14],
          52: "RDI " + event[6],
        })[line];
        card.append(title, value);
        landmarks.appendChild(card);
      }
      for (const j of names) {
        const cell = row.insertCell();
        cell.textContent = j === 0 ? String(line).padStart(2, "0") + "  " + procedure.lines[line] : event[j];
        if (j > 0 && k > 0 && event[j] !== events[k - 1][j]) cell.className = "changed";
      }
    }
    byId("events").replaceChildren(table);
  }

  buttons.forEach((b, i) => b.addEventListener("click", () => show(i)));
  byId("more").addEventListener("change", () => show(buttons.findIndex(b => b.getAttribute("aria-pressed") === "true")));
  show(1);
  byId("call-trace").hidden = false;
})();
