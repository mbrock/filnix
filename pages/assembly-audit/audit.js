(() => {
  const data = window.auditOutcomes;
  const get = id => document.getElementById(id);
  const put = (id, value) => { get(id).textContent = value; };
  if (!data) return;
  put("source", data.source.replace("{ ", "{\n    ").replace("; return", ";\n    return").replace("; }", ";\n}"));
  put("before", data.before);
  put("caller", data.caller);

  function render() {
    const index = Number(get("edits").querySelector("input:checked").value);
    const run = data.runs[index];
    const toCaller = run.target === data.caller;
    get("result").classList.toggle("denied", !run.accepted);
    put("store", run.store);
    put("verdict", run.accepted ? "Audit passed" : "Audit refused");
    put("word", run.word);
    put("target", run.target);
    get("word-row").classList.toggle("written", toCaller);
    get("slot-row").classList.toggle("written", !toCaller);
    if (!toCaller) {
      put("interpretation", "The store would overwrite the caller’s return address. The model jumps to " +
        run.target + " instead of " + data.caller + ". The checker catches the bad destination.");
    } else if (run.result !== data.ir) {
      put("interpretation", "The function writes to a permitted word and returns " +
        run.result + ". The intermediate code returns " + data.ir + ". Memory safety holds even though the answer changed.");
    } else {
      put("interpretation", "The function stores " + run.word + " in the permitted word and returns " +
        run.result + ". The intermediate code gives the same answer.");
    }

    const listing = get("listing");
    listing.replaceChildren(...data.body.map((line, pc) => {
      const row = document.createElement(pc === data.pc ? "mark" : "span");
      row.textContent = String(pc).padStart(2) + "   " + (pc === data.pc ? run.store : line);
      return row;
    }));
    if (listing.closest("details").open) revealStore();
  }

  function revealStore() {
    const listing = get("listing");
    const mark = listing.querySelector("mark");
    listing.scrollTop = mark.offsetTop - listing.clientHeight * 0.6;
  }

  get("edits").addEventListener("change", render);
  get("listing").closest("details").addEventListener("toggle", event => {
    if (event.currentTarget.open) revealStore();
  });
  render();
  get("trial").hidden = false;
})();
