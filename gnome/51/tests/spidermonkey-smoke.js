function check(c, what) { if (!c) throw new Error(what); }
const m = /(\d{4})-(\d{2})-(\d{2})/u.exec("on 2026-12-09 at noon");
check(m && m[1] === "2026" && m[3] === "09", "regex");
check("a1b22c333".replace(/\d+/g, d => d.length) === "a1b2c3", "regex replace");
check(new Intl.NumberFormat("de-DE").format(1234567.891) === "1.234.567,891", "NumberFormat");
check(["ä", "z", "a"].sort(new Intl.Collator("de").compare).join("") === "aäz", "Collator");
const seg = [...new Intl.Segmenter("en", {granularity: "word"}).segment("Fil-C is safe")]
  .filter(s => s.isWordLike).map(s => s.segment);
check(seg.join("|") === "Fil|C|is|safe", "Segmenter: " + seg.join("|"));
check(new Intl.DateTimeFormat("en-US", {timeZone: "UTC"}).format(new Date(0)) === "1/1/1970", "DateTimeFormat");
const o = JSON.parse(JSON.stringify({a: [1, 2, {b: "c"}], d: null}));
check(o.a[2].b === "c" && o.d === null, "JSON");
print("smoke ok");
