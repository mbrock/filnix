// The generated file supplies the instructions and every machine state.
// These captions explain the line just executed. A step is an index in
// one recorded run, so a taken branch never executes its skipped lines.
(() => {
  "use strict";
  const byId = id => document.getElementById(id);
  const destination = byId("destination");
  const present = byId("present");
  const marking = byId("marking");
  const position = byId("position");
  const names = ["rax", "rcx", "rdx", "rdi", "rsi", "r8", "r9"];
  const rejects = {
    NoLower: "The address is 8200, but its lower bound is zero. The first branch rejects it before any header read.",
    PastEnd: "The last legal start is 8200. The unsigned comparison rejects 8208, one word too far.",
    AfterFree: "Freeing the object set its upper bound to 8192. The last possible start would be 8184, below the object itself.",
    ReadOnly: "The eight bytes fit. The read-only bit in the header turns away the write.",
    Misaligned: "The eight bytes fit and the object permits writes. Address 8193 has a low bit set, so it fails the alignment test.",
  };
  const phases = [
    [0, "The operands are in the frame", "The compiler will read the address and lower bound of p from two stack slots. The load result slots still hold zero."],
    [1, "The check needs both halves of p", "The first two instructions fetch the address into %rax and the lower bound into %rcx. A zero lower bound rules out a store."],
    [5, "Does the word fit?", "The address must reach the lower bound. The code then reads the upper bound and subtracts eight to find the last legal start."],
    [12, "Can this object take a write?", "The test reads the flags above the array address. A read-only or freed object cannot receive the store."],
    [14, "Is the address aligned?", "An eight-byte access requires the low three address bits to be zero. The compiler tests them together."],
    [15, "The store passed the checks", "The pointer has a lower bound. Eight aligned bytes fit inside the object and its flags permit writes."],
    [16, "Where is the shadow array?", "The code reads a packed header word. Masking away the high bits leaves the address of the shadow array, or zero."],
    [20, "The helper needs the header", "The thread goes in %rdi. The object header starts sixteen bytes before the lower bound and goes in %rsi."],
    [22, "The helper supplied an array", "The helper returned 12288 in %rax. It could overwrite the other scratch registers. In this run they now hold 3."],
    [25, "The array address is safe on the stack", "The compiler saves the address at −40(%rbp). The next call can overwrite %rdx without losing the array."],
    [26, "Does the collector need a barrier?", "The stored lower bound is nonzero. The compiler checks whether the collector is marking before it calls the barrier."],
    [32, "The barrier takes two arguments", "The thread is in %rdi and the lower bound of v is in %rsi. The barrier runs before either word is written."],
    [33, "The barrier has returned", "All seven scratch registers now hold 3. Watch the compiler recover p, the shadow array and v from the stack."],
    [35, "The compiler recovers the operands", "The address of p goes into %rax, its lower bound into %rcx and the saved shadow array into %rdx."],
    [38, "The two words share an offset", "The code subtracts 8192 from 8200 in %r8. The same offset of eight locates the shadow entry at 12296."],
    [40, "The two words are ready to write", "The compiler fetches the lower bound of v into %rsi and the address into %r9. The object still holds the old address."],
    [42, "The shadow has changed", "The store put 24576 at 12296. The object still holds 28680. Step once to replace that old address."],
    [43, "The address has caught up", "The store put 24584 at 8200. Both memory words now match v. The following instructions check p again for the load."],
    [44, "The load checks p again", "The load needs eight aligned bytes in bounds. A read-only flag would permit a load, so this check omits the write test."],
    [57, "The load finds the shadow array", "The compiler masks the header again. This time the shadow array is guaranteed to exist."],
    [61, "The load uses the same offset", "The code recovers the offset of eight in %rsi, then reads the shadow entry at 12288 + 8."],
    [63, "The load found the lower bound", "The entry is 24576. Its low bit is clear, so the load can use it directly and skip the instructions for a boxed entry."],
    [72, "The load found the address", "The load took 24584 from 8200 into %rax. The lower bound is still in %rsi."],
    [73, "The registers hold the pair", "The load has recovered the address in %rax and the lower bound in %rcx. It will save each one in its own frame slot."],
    [74, "The address is back in the frame", "The first move saves 24584 at 4072. One move remains to record the lower bound."],
    [75, "The load recovered both words", "The result agrees with v in both registers and both stack slots. Change the destination to see where a rejected store stops."],
  ];

  let run, stops, lines;
  function choose(reset) {
    const variant = Number(present.checked) * 2 + Number(marking.checked);
    run = accessRuns[destination.value][variant];
    lines = new Map(run.steps.map(([line], i) => [line, i]));
    const [addr, lower, upper, , vAddr, vLower] = run.inputs;
    byId("ptr").textContent = "p = " + addr;
    byId("bounds").textContent = lower ? "Bounds [" + lower + ", " + upper + ")" : "No lower bound";
    byId("vAddr").textContent = vAddr;
    byId("vLower").textContent = vLower;
    position.max = run.steps.length - 1;
    const valid = lines.has(75);
    const checkpoints = valid
      ? [[15, "Check"], [25, "Find shadow"], [marking.checked ? 33 : 31, "Barrier"],
         [42, "Write lower"], [43, "Write address"], [63, "Load"], [75, "Result"]]
      : [[2, "Read p"], [7, "Bounds"], [12, "Flags"], [14, "Alignment"],
         [run.steps.at(-1)[0], "Failure"]];
    stops = checkpoints.filter(([n]) => lines.has(n));
    byId("stops").replaceChildren(...stops.map(([n, label]) => {
      const button = document.createElement("button");
      button.textContent = label;
      button.addEventListener("click", () => show(lines.get(n)));
      return button;
    }));
    // Changing the helper settings keeps the current instruction when
    // possible. If it disappears, stop at the branch that skipped it.
    if (reset || !valid) {
      show(valid ? lines.get(42) : run.steps.length - 1);
    } else {
      const line = Number(position.dataset.line);
      show(run.steps.findLastIndex(([n]) => n <= line));
    }
  }

  function explain(line, target, last) {
    if (last && target) return ["The check jumps to " + target, rejects[destination.value]];
    if (line === 19 && !target) return ["The object has no shadow array", "The masked address is zero. The code will call a helper to obtain an array before writing the lower bound."];
    if (line === 19 && target) return ["The array already exists", "The branch skips the allocation helper. The address in %rdx goes straight to the save on line 25."];
    if (line === 31 && target) return ["The collector is idle", "The branch skips the barrier call. The compiler can reload the operands and write the two words."];
    return phases.findLast(([n]) => n <= line).slice(1);
  }

  function word(id, value, changed) {
    const cell = byId(id);
    cell.firstElementChild.textContent = value;
    cell.classList.toggle("changed", changed);
  }

  function assembly(line) {
    const start = Math.min(Math.max(1, line - 3), accessLines.length - 6);
    byId("line").textContent = line ? "Line " + line : "Before line 1";
    const listing = byId("listing");
    listing.replaceChildren();
    for (let n = start; n < start + 7; n++) {
      const row = document.createElement("div");
      const num = document.createElement("span");
      const op = document.createElement("code");
      row.setAttribute("role", "listitem");
      num.textContent = n;
      op.textContent = accessLines[n - 1];
      row.append(num, op);
      if (n === line) row.setAttribute("aria-current", "step");
      if (!lines.has(n)) row.classList.add("skipped");
      listing.append(row);
    }
  }

  function calls(index) {
    const list = byId("calls");
    list.replaceChildren();
    for (let i = 0; i <= index; i++) {
      const event = run.steps[i][3];
      if (!event) continue;
      const item = document.createElement("li");
      const call = document.createElement("code");
      call.textContent = event[0] + "(" + event.slice(1).join(", ") + ")";
      item.append(call);
      list.append(item);
    }
    if (!list.childElementCount) {
      const none = document.createElement("li");
      none.textContent = "No helper has run.";
      list.append(none);
    }
  }

  function show(index) {
    const [line, target, state] = run.steps[index];
    const prev = run.steps[Math.max(0, index - 1)][2];
    const last = index === run.steps.length - 1;
    const [title, text] = explain(line, target, last);
    position.value = index;
    position.dataset.line = line;
    position.setAttribute("aria-valuetext", index + " of " + position.max + ". " + title);
    byId("count").textContent = index + " / " + position.max;
    byId("stage").textContent = title;
    byId("note").textContent = text;
    byId("current").textContent = line ? line + "   " + accessLines[line - 1] : "Before line 1";
    byId("restart").disabled = byId("back").disabled = !index;
    byId("next").disabled = last;
    const active = stops.findIndex(([n]) => n >= line);
    Array.from(byId("stops").children).forEach((button, i) => {
      if (active === i) button.setAttribute("aria-current", "step");
      else button.removeAttribute("aria-current");
    });
    word("primary", state[8], state[8] !== prev[8]);
    word("shadow", state[7] ? state[9] : "—", state[9] !== prev[9] || state[7] !== prev[7]);
    byId("shadow").lastElementChild.textContent = state[7] ? "at 12296" : "no array";
    word("outAddr", state[10], state[10] !== prev[10]);
    word("outLower", state[11], state[11] !== prev[11]);
    assembly(line);
    const regs = byId("registers");
    regs.replaceChildren();
    names.forEach((name, i) => {
      const pair = document.createElement("div");
      const key = document.createElement("dt");
      const value = document.createElement("dd");
      key.textContent = "%" + name;
      value.textContent = state[i];
      if (state[i] !== prev[i]) pair.classList.add("changed");
      pair.append(key, value);
      regs.append(pair);
    });
    calls(index);
  }

  destination.addEventListener("change", () => choose(true));
  for (const control of [present, marking]) control.addEventListener("change", () => choose(false));
  byId("back").addEventListener("click", () => show(Number(position.value) - 1));
  byId("next").addEventListener("click", () => show(Number(position.value) + 1));
  byId("restart").addEventListener("click", () => show(0));
  position.addEventListener("input", () => show(Number(position.value)));
  choose(true);
  byId("player").hidden = false;
})();

// These are the payload and shadow moves from a different, complete function.
(() => {
  const panel = document.getElementById("transfers");
  const scenario = document.getElementById("scenario");
  const list = document.getElementById("transfer-list");
  const labels = ["Store lower", "Store address", "Load lower", "Load address", "Read integer"];
  const fmt = (name, value) => {
    const node = document.createElement(name);
    node.textContent = value;
    return node;
  };
  function render() {
    const trial = pointerCalls[scenario.selectedIndex];
    const end = trial.bad ? "The guard rejects " + trial.bad[0] + " with lower bound " + trial.bad[1] + "."
      : "The function returns " + trial.result + ".";
    panel.classList.toggle("failure", Boolean(trial.bad));
    document.getElementById("trip-result").textContent = end;
    list.replaceChildren();
    for (const [j, label] of labels.entries()) {
      const row = document.createElement("div");
      row.appendChild(fmt("span", label));
      const data = trial.moves[j];
      if (data) {
        const [index, write, address, word, instruction] = data;
        row.appendChild(fmt("code", index + "  " + instruction));
        row.appendChild(fmt("b", write ? word + " to " + address : word + " from " + address));
      } else {
        row.appendChild(fmt("span", "Skipped"));
        row.className = "skipped";
      }
      list.appendChild(row);
    }
    const calls = trial.calls.length ? "The runtime model installs the shadow array and runs the marking barrier."
      : "The function needs neither an array allocation nor a marking barrier on this path.";
    document.getElementById("trip-caption").textContent = calls + " The model executes " + trial.steps +
      " instructions. Line numbers start at zero in this function’s assembly.";
  }
  scenario.addEventListener("change", render);
  render();
  panel.hidden = false;
})();
