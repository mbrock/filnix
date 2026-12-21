// node test.mjs DIR: asks DIR/checker.wasm about the page's examples.
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { resolve } from "node:path";

const dir = resolve(process.argv[2]);
const { loadChecker } = await import(pathToFileURL(`${dir}/checker.mjs`));
const judge = await loadChecker(new Uint8Array(readFileSync(`${dir}/checker.wasm`)));

let failed = 0;
const expect = (careful, goal, proof, verdict, message) => {
  const r = judge(careful, goal, proof);
  const ok = r.verdict === verdict && (message === undefined || r.message === message);
  if (!ok) failed++;
  console.log(`${ok ? "ok  " : "FAIL"} ${careful ? "careful " : "careless"} ${goal}   ${r.message}`);
};
const liar = "(fun (x : False) => x) (fun (a : A) => a)";
expect(true, "A -> A", "fun (a : A) => a", "accepted", "Accepted: ⊢ A → A");
expect(true, "(A -> B) → (B -> C) -> A -> C", "λ (f : A -> B) (g : B -> C) (a : A) => g (f a)", "accepted",
  "Accepted: ⊢ (A → B) → (B → C) → A → C");
expect(true, "(A -> B) -> (B -> False) -> A -> False", "fun (f : A -> B) (nb : B -> False) (a : A) => nb (f a)", "accepted");
expect(true, "(A -> B) -> B -> A", "fun (f : A -> B) (b : B) => f b", "rejected", "Rejected: needed A, got B.");
expect(true, "B", "fun (x : A) => x x", "rejected", "Rejected: A is not an implication.");
expect(true, "A", "y", "rejected", "Rejected: nothing called y has been assumed.");
expect(true, "A -> B -> A", "fun (a : A) (b : B) => b", "rejected",
  "Rejected: this proves A → B → B, which is a different statement.");
expect(true, "False", liar, "rejected", "Rejected: needed False, got A → A.");
expect(false, "False", liar, "accepted", "Accepted: ⊢ False");
expect(false, "(A -> B) -> B -> A", "fun (f : A -> B) (b : B) => f b", "rejected");
expect(true, "A ->", "x", "unreadable");
expect(true, "", "", "unreadable");
expect(true, "é -> é", "fun (\"x : é) => x", "unreadable");
// A longer proof is judged, one far too long gets no verdict, and the
// next question after it is answered as usual.
const nested = (n) => `fun (a : A) => ${"(fun (x : A) => x) (".repeat(n)}a${")".repeat(n)}`;
expect(true, "A -> A", nested(20), "accepted");
expect(true, "A -> A", nested(5000), "unreadable");
expect(true, "False", liar, "rejected", "Rejected: needed False, got A → A.");
// Enough calls to show that memory is reused.
for (let i = 0; i < 500; i++) judge(true, "A -> A", "fun (a : A) => a");
if (failed) process.exit(1);
