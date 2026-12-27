"use strict";

// The CSV has one line per operation. All fields are fixed names or numbers.
function showTimings(csv) {
  const [header, ...lines] = csv.trim().split(/\r?\n/);
  const fields = header.split(",");
  const rows = lines.map(line => {
    const values = line.split(",");
    return Object.fromEntries(fields.map((key, i) => [key, values[i]]));
  }).filter(r => r.edit !== "iris");
  const names = [...new Set(rows.map(r => r.file))];
  const plot = document.getElementById("plot");
  const early = document.getElementById("early");
  const times = document.getElementById("times");
  const readings = document.getElementById("observations");
  const median = values => {
    const s = [...values].sort((a, b) => a - b);
    return (s[Math.floor((s.length - 1) / 2)] + s[Math.floor(s.length / 2)]) / 2;
  };
  const make = (tag, text, cls) => {
    const node = document.createElement(tag);
    if (text !== undefined) node.textContent = text;
    if (cls) node.className = cls;
    return node;
  };
  function render() {
    const sample = early.checked ? "early" : "late";
    const phase = plot.querySelector("input[name=phase]:checked").value;
    const series = names.map(name => {
      const pairs = new Map();
      for (const r of rows) {
        if (r.edit !== sample || r.file !== name || (phase !== "total" && r.phase !== phase)) continue;
        if (!pairs.has(r.trial)) pairs.set(r.trial, {fresh: 0, rq: 0, first: r.first});
        const pair = pairs.get(r.trial);
        pair.fresh += Number(r.direct_s);
        pair.rq += Number(r.session_s);
      }
      return {name, trials: [...pairs.values()]};
    });
    const all = series.flatMap(s => s.trials);
    const max = Math.max(...all.flatMap(t => [t.fresh, t.rq]));
    const cells = (tr, tag, values) => values.forEach(v => tr.appendChild(make(tag, v)));
    times.replaceChildren();
    readings.replaceChildren();
    for (const {name, trials} of series) {
      const panel = make("section");
      const heading = make("h3");
      const med = k => median(trials.map(t => t[k]));
      const ratio = med("fresh") / med("rq");
      heading.append(make("code", name), make("span", ratio.toFixed(2) + "×"));
      panel.append(heading);
      for (const key of ["fresh", "rq"]) {
        const bar = make("div", undefined, "series " + key);
        const area = make("div", undefined, "area");
        area.setAttribute("aria-hidden", "true");
        const fill = make("div", undefined, "fill");
        fill.style.width = 100 * med(key) / max + "%";
        area.appendChild(fill);
        trials.forEach((t, i) => {
          const dot = make("i");
          dot.style.left = 100 * t[key] / max + "%";
          dot.style.top = (i + 0.5) * 100 / trials.length + "%";
          area.append(dot);
        });
        bar.append(make("span", key === "rq" ? "rq" : "Fresh Rocq"), area,
                   make("strong", med(key).toFixed(3) + " s"));
        panel.append(bar);
      }
      times.append(panel);
      const table = make("table");
      table.append(make("caption", name));
      cells(table.createTHead().insertRow(), "th", ["Trial", "Fresh Rocq", "rq", "First"]);
      const body = table.createTBody();
      trials.forEach((pair, i) => cells(body.insertRow(), "td",
        [i + 1, pair.fresh.toFixed(4), pair.rq.toFixed(4), pair.first === "rq" ? "rq" : "Fresh"]));
      readings.append(table);
    }
    const total = key => all.reduce((sum, t) => sum + t[key], 0);
    const notes = {
      open: "The first check starts a new process in both cases.",
      batch_error: early.checked ? "The extra change forces every reload to start at sentence one."
        : "The failing edit changes the last proof in the file.",
      repair: "The repair changes only the broken proof step.",
      total: "The total includes the first check, both edits and stopping the worker."
    };
    document.getElementById("reading").textContent =
      "Bars show medians. Each dot is a trial. The ratios divide fresh time by rq time for each file. " +
      notes[phase] + " Across " + all.length + " pairs, fresh Rocq took " +
      total("fresh").toFixed(2) + " s and rq took " + total("rq").toFixed(2) + " s.";
  }
  plot.addEventListener("change", render);
  render();
  plot.hidden = false;
}

fetch("trials.csv").then(response => {
  if (!response.ok) throw new Error(response.statusText);
  return response.text();
}).then(showTimings).catch(() => {
  document.getElementById("plot").hidden = true;
});
