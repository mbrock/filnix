let keep = [];
for (let round = 0; round < 40; round++) {
  let garbage = [];
  for (let i = 0; i < 5000; i++)
    garbage.push({i, s: "x" + i, arr: [i, i + 1], m: new Map([[i, {i}]])});
  keep.push(garbage[round]);
  garbage = null;
  if (round % 4 === 0) gc();
}
gc();
let sum = 0;
for (const k of keep) sum += k.arr[1] + k.m.get(k.i).i;
if (sum !== 1600) throw new Error("gc sum " + sum);
print("gc ok");
