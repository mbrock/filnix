/* Each selection indexes two machine traces evaluated by Rocq. */
(() => {
  const panel = document.getElementById("loop");
  const counts = panel.querySelector("#counts");
  const buttons = Array.from(panel.querySelectorAll(".stages button"));
  const which = panel.querySelector("#which");
  const listing = panel.querySelector("#listing");
  const steps = panel.querySelector("#steps");
  const scroll = panel.querySelector(".scroll");
  let stage = 3;

  function element(tag, value = "", className = "") {
    const node = document.createElement(tag);
    node.textContent = value;
    if (className) node.className = className;
    return node;
  }

  function point(run) {
    const {events, protect} = run;
    if (stage === 4) return events.length - 1;
    const target = [36, 37, protect ? 46 : 44, 36][stage];
    const visits = events.map(([pc], i) => pc === target ? i : -1).filter(i => i >= 0);
    return visits[stage === 3 ? 1 : 0];
  }

  function result(run, pc, header, word) {
    switch (stage) {
      case 0: return "The first check passes.";
      case 1: return "The store writes " + word + ".";
      case 2: return pc === 46 ? "The handler sets bit 1." : "The loop skips the call.";
      case 3: return header ? "The branch skips the store." : "The check passes again.";
      default: return pc === 60 ? "The call returns 1." : "The reporter finds " + word + " intact.";
    }
  }

  function comparison(run) {
    const i = point(run);
    const [pc, , , , header, word] = run.events[i];
    const box = element("section", "", header ? "readonly" : "");
    box.append(element("h3", run.protect ? "Requested poll" : "No poll request"));
    const data = element("div", "", "memory");
    for (const [label, address, value] of [["Flags byte", 8190, header], ["First word", 8192, word]]) {
      const field = element("div");
      field.append(element("span", label), element("strong", value), element("code", address));
      data.append(field);
    }
    const writes = run.events.slice(0, i + 1).filter(([line]) => line === 37).map(e => e[5]);
    const history = element("div", "", "writes");
    history.append(element("span", "Stores"));
    for (let j = 0; j < run.count; j++) {
      const item = element("code", writes[j] ?? "·", j < writes.length ? "stored" : "");
      history.append(item);
    }
    history.setAttribute("aria-label", writes.length ? "Values stored " + writes.join(", ") : "No stores yet");
    const line = element("div", "", "line");
    line.append(element("span", "Event " + i + " · Line " + pc),
                element("code", countdown.lines[pc]));
    box.append(data, history, element("p", result(run, pc, header, word)), line);
    return box;
  }

  function showListing() {
    if (!listing.open) return;
    const run = chosen()[which.selectedIndex];
    const rows = run.events.slice(0, point(run) + 1).map(([pc, , , , header, word], index) => {
      const row = element("tr");
      row.append(...[index, pc, countdown.lines[pc], header, word].map(value => element("td", value)));
      if (pc === 37 || pc === 46 || pc === 74) row.className = "change";
      return row;
    });
    steps.replaceChildren(...rows);
    scroll.scrollTop = scroll.scrollHeight;
  }

  function chosen() {
    const count = Number(counts.querySelector(":checked").value);
    return countdown.traces.filter(run => run.count === count);
  }

  function update() {
    const runs = chosen();
    const n = runs[0].count;
    if (n === 1 && (stage === 2 || stage === 3)) stage = 4;
    buttons.forEach((button, i) => {
      button.disabled = n === 1 && (i === 2 || i === 3);
      button.setAttribute("aria-pressed", String(i === stage));
    });
    panel.querySelector("#operation").textContent = "count_down(p, " + n + ")";
    panel.querySelector("#runs").replaceChildren(...runs.map(comparison));
    panel.querySelector("#caption").textContent = [
      "Both machines found 0 in the flags byte. The branch on line 36 lets each machine reach its first store.",
      "Each store replaces the initial word, 37, with " + n + ". " + (n === 1 ?
        "Subtracting one leaves zero, so both calls are ready to return." :
        "The next trip around the loop will try to write " + (n - 1) + "."),
      "Only the second run calls the handler. It changes the header while the first word stays " + n + ".",
      "Both runs test the same address again. The byte at 8190 now decides whether the loop can store " + (n - 1) + ".",
      n === 1 ? "Neither call reaches the poll. Both return with a single store." :
        "The first loop finishes. The other reaches the reporter before its second store. The first word still holds " + n + "."
    ][stage];
    showListing();
  }

  buttons.forEach((button, i) => {
    button.addEventListener("click", () => { stage = i; update(); });
    button.addEventListener("keydown", event => {
      if (!["ArrowLeft", "ArrowRight", "Home", "End"].includes(event.key)) return;
      event.preventDefault();
      const available = buttons.filter(b => !b.disabled);
      const delta = event.key === "ArrowRight" ? 1 : -1;
      const next = event.key === "Home" ? available[0] : event.key === "End" ? available.at(-1)
        : available[(available.indexOf(button) + delta + available.length) % available.length];
      next.focus();
      next.click();
    });
  });
  counts.addEventListener("change", update);
  which.addEventListener("change", showListing);
  listing.addEventListener("toggle", showListing);
  update();
  panel.hidden = false;
})();
