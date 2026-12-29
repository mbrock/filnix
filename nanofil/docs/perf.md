# Code quality: where nanofil -O spends its instructions, and the plan

nanofil should be usable for Linux userland programs. Fil-C's own
overhead is accepted; nanofil's on top of it should not be obscene.
The target is QBE-class code: roughly within 1.5–2× of filcc `-O2` in
time, without vectorization or sophisticated arithmetic analysis. This
file holds the benchmark gate, a profile of where `-O` spends its
instructions, and a ranked plan. It is separate from the semantic
campaign ([campaign.md](campaign.md)): nothing here weakens a check,
and safety decisions are flagged for review before implementation.

## Upper reads test the free flag

An [upper half check](half.md) now tests the free flag before a read.
On 29 December 2026 we compared the same `-O` builds with and without
`testb $4,-2(%rcx); jnz` at 12,400 sites. The five benchmark binaries
gained 24,800 instructions. Their combined `.text` grew from 16,061,504
to 16,185,360 bytes (+0.77%). The geometric mean of the ratios of median
retired user instructions rose 0.68%.

We ran `bench/run.py` on CPU 6 of swa for nine shuffled rounds. Each
time column gives median task-clock milliseconds and the full range.
Proof builds kept the machine busy, so we disabled the quiet-core wait
(`--busy 2`). The geometric mean of the median time ratios rose 1.50%,
but individual rounds ranged from −4.34% to +6.81%. Every pair of time
ranges overlaps. These runs do not establish a slowdown.

| Workload | Before (ms) | With FREE (ms) | Instructions |
|---|---:|---:|---:|
| zlib -6 text | 421 (398–455) | 419 (374–491) | +0.30% |
| zlib -d text | 57 (52–62) | 56 (51–62) | +2.00% |
| bzip2 -9 text | 798 (730–862) | 793 (759–883) | +0.96% |
| bzip2 -d text | 384 (342–415) | 393 (361–669) | +1.22% |
| lz4 -1 random | 67 (56–80) | 68 (59–77) | −0.10% |
| lz4 -9 text | 455 (417–505) | 469 (435–528) | +0.43% |
| lz4 -d text | 66 (57–81) | 65 (53–74) | +0.04% |
| Lua int | 139 (130–158) | 147 (139–163) | +0.46% |
| Lua tab | 110 (106–126) | 118 (106–125) | +0.61% |
| Lua str | 1381 (1084–1965) | 1406 (1113–1676) | +0.51% |
| SQLite | 2651 (2445–2966) | 2667 (2503–3234) | +1.03% |

The compression workloads loop over arrays. Among them, zlib
decompression showed the largest relative increase in instructions.
SQLite added the most instructions in absolute terms (179 million).
The counters cover the whole program, so they cannot identify the
individual reads that ran most often.

## Slow-call experiment (10 November 2026, based on `960063d78875`)

**Current `-O`: 1.63× filcc `-O2`'s time, 2.18× its instructions.**
**`-O --slow-calls=save`: also 1.63× time, 2.18× instructions.** On a
fresh eleven-workload quiet-swa gate, the nominal change is **+0.03%
task-clock time, −0.04% instructions**. Wall time changes +0.19%.
These are flat results, not the low-single-digit win hypothesized below.
**Recommendation: do not make save mode the default.** Keep the reviewed
experiment opt-in; it adds a native call rule without a measured payoff.
The default, root/check behavior and Fil-C toolchain are unchanged.

The rule and save-stub contract were reviewed before implementation;
Oracle's implementation review found no blockers. Poll and ensure-aux
**can invoke user signal handlers**: preservation is on normal return,
not a claim that callbacks cannot occur. Abandoning longjmp requires no
stub cleanup; setjmp destinations stay excluded from home allocation.
See [the contract and decisive tests](abi-findings.md#slow-path-register-call-rule-2026-11-10).
Default plain/`-O` emissions remained byte-identical on 82 frozen snapshots.

### Fresh gate and independent controls

Task-clock ratios to the **same pinned item-20 filcc binaries**, with
user-instruction ratios in parentheses; medians of 11 shuffled trials
after warm-up, core 6, sibling 22. Fresh reference/save builds share one
compiler revision. Every workload's stdout matches filcc byte for byte.

| Workload | filcc ms | `-O` | `-O --slow-calls=save` | save time change |
| --- | --: | --: | --: | --: |
| zlib -6 | 135.2 | 1.86 (2.73) | 1.86 (2.73) | −0.2% |
| zlib -d | 18.8 | 1.51 (2.36) | 1.52 (2.37) | +0.7% |
| bzip2 -9 | 274.9 | 1.43 (1.69) | 1.44 (1.69) | +0.4% |
| bzip2 -d | 94.2 | 2.18 (2.43) | 2.17 (2.43) | −0.1% |
| lz4 -1 | 14.4 | 1.88 (6.97) | 1.85 (6.95) | −1.6% |
| lz4 -9 | 157.8 | 1.49 (1.65) | 1.49 (1.65) | +0.0% |
| lz4 -d | 13.6 | 2.20 (3.78) | 2.19 (3.78) | −0.6% |
| Lua int | 48.7 | 1.40 (1.48) | 1.40 (1.49) | +0.1% |
| Lua tab | 40.5 | 1.31 (1.39) | 1.33 (1.40) | +1.7% |
| Lua str | 272.0 | 1.33 (1.36) | 1.33 (1.36) | −0.2% |
| SQLite | 672.8 | 1.59 (1.60) | 1.59 (1.59) | +0.1% |
| **geomean** | | **1.63 (2.18)** | **1.63 (2.18)** | **+0.03%** |

Independent controls reorder the mode list and take **21 trials** each:

| Control | `-O` median ms (min–max) | save median ms (min–max) | change |
| --- | ---: | ---: | ---: |
| bzip2 -d | 206.22 (203.64–253.13) | 205.93 (203.64–209.52) | −0.14% |
| SQLite | 1071.40 (1064.60–1078.71) | 1071.57 (1066.25–1078.55) | +0.02% |

Their wall-time changes are −0.17% and +0.04%. The bzip2 reference
control contains one 253.13 ms outlier, retained in the data; its cause
is not established. Overlapping ranges, including Lua tab's gate
samples, do not establish a speedup or regression. This experiment does
not retest or change the earlier **shared-lowers** recommendation.

### Compile-time budget

`bench/compile.py` now enforces an explicit acceptance guardrail, separate
from runtime timing. Three shuffled trials compile fixed preprocessed
bzip2 `compress.c`, Lua `lvm.c` and the SQLite amalgamation, using one
saved compiler state on swa core 14. Assembly goes to `/dev/null`;
preprocessing and saved-state creation are outside the timing. The
frozen pre-implementation `-O` user-CPU medians at `960063d78875` are
**2.00, 5.16 and 207.57 seconds** respectively.

[`compile-budget.json`](../bench/compile-budget.json) requires:

- Both optimized modes ≤6× same-run plain user CPU **and** ≤1.25× the
  frozen optimized baseline. Never refresh that denominator merely to
  pass a regression.
- Save mode ≤1.10× same-run reference `-O` user CPU.
- Each compile ≤600 s wall time and ≤3 GiB peak RSS, with a 4 GB Prolog
  stack limit; at least three trials, all three modes, the calibrated
  CPU model/core and exact input hashes are mandatory.

**Budget verdict: PASS.** Median user-CPU seconds, three trials per mode:

| Input | plain | reference `-O` | save `-O` |
| --- | --: | --: | --: |
| bzip2 compress.c | 0.73 | 1.96 | 2.01 |
| Lua lvm.c | 1.79 | 5.26 | 5.21 |
| SQLite amalgamation | 43.79 | 206.98 | 207.58 |

SQLite's save/reference change is +0.29%; the largest observed RSS is
2.10 GiB and the longest compile 227.05 s wall. Mutation controls reject
a joint plain/optimized slowdown against the frozen denominator, a
candidate-only slowdown, ratio/RSS overruns, changed inputs and hardware.
Exact threshold controls and the process-group wall timeout also passed.

The guard is an explicit local acceptance command, not a host-dependent
timing assertion in Nix CI. Running without `--budget` records calibration
only and cannot claim a passing verdict. Run it separately from the
runtime gate:

```sh
nix build --impure -f nanofil/bench/compile.nix -o .amp/in/compile-inputs
SWIPL=/tmp/swipl/bin/swipl python3 nanofil/tests/watch.py --label compile-budget --timeout 2400 -- python3 nanofil/bench/compile.py --inputs .amp/in/compile-inputs --budget nanofil/bench/compile-budget.json --json compile.json
```

### Measurement record

[Raw samples and provenance](../bench/slow-calls-2026-11-10.json) retain
the gate, both controls, compile calibration/budget results, input/binary
hashes, compiler source hash and host-load samples. The runtime gate ran
16:59–17:03 UTC, controls 17:03–17:05, with **no concurrent compilation
or profiling**. Load was 0.50–0.92 at the gate and 0.30–0.89 in controls;
sibling 22 was at most 0.9% / 1.1% busy in 10-second samples. The runner
waited 4 s / 1 s / 3 s for cores 6/22 to be below 5% busy. The site-deploy
thread planned no heavy local work. This was quiet, not a globally
reserved host; powersave governor and boost stayed unchanged.

Build the opt-in mode with
`nix build --impure -f nanofil/bench --argstr only O,O-slow`.
The exact comparison tree is retained on swa at
`/home/mbrock/filnix-nanofil-perf-rebaseline/.amp/in/slow-cmp`:

```sh
python3 nanofil/bench/run.py --out .amp/in/slow-cmp --ref .amp/in/slow-cmp --swipl .amp/in/no-swipl --modes ref,O,O-slow --trials 11 --cpu 6 --busy 0.05 --events cycles:u,branch-misses:u,duration_time --json slow-gate.json
python3 nanofil/bench/run.py --out .amp/in/slow-cmp --ref .amp/in/slow-cmp --swipl .amp/in/no-swipl --only 'bzip2 -d text' --modes O-slow,ref,O --trials 21 --cpu 6 --busy 0.05 --events cycles:u,branch-misses:u,duration_time --json slow-bzip2.json
python3 nanofil/bench/run.py --out .amp/in/slow-cmp --ref .amp/in/slow-cmp --swipl .amp/in/no-swipl --only sqlite --modes O-slow,ref,O --trials 21 --cpu 6 --busy 0.05 --events cycles:u,branch-misses:u,duration_time --json slow-sqlite.json
```

## Earlier stocktake (10 November 2026, at `1604dee687af`)

**At this revision, `-O`: 1.61× filcc `-O2`'s time, 2.17× its instructions**
on the eleven-workload gate (swa, core 6, 11 trials). This measures
`--operands=regions` and `--inline=wide` together. The former headline,
1.69×, measured wide inlining before regions; it was not today's default.

**Lever 3, `--lowers=shared`: 1.53× time, 2.01× instructions.** That is
4.9% less task-clock time overall, but bzip2 decompression is 5.4%
slower with disjoint trial ranges, despite executing 6.6% fewer
instructions. This is a real timing tradeoff, not just an instruction
win. Shared lowers remains opt-in; its GC-root contract has been reviewed
([lowers.md](lowers.md)), but changing the default still needs a decision.
**Recommendation: no to an unconditional default change yet**: keep the
gain available opt-in while investigating the repeatable decompression
penalty. This is a performance objection, not a new contract blocker.

### Current gate

Ratios to the **same pinned filcc binaries used in item 20**: task-clock
(user instructions). Medians of 11 shuffled trials after a warm-up;
`run.py` checked every workload's stdout byte for byte against filcc.
The last column compares shared lowers with current `-O`, not filcc.

| Workload | filcc ms | `-O` | `-O --lowers=shared` | shared time change |
| --- | --: | --: | --: | --: |
| zlib -6 | 135.1 | 1.86 (2.73) | 1.69 (2.49) | −8.9% |
| zlib -d | 19.7 | 1.51 (2.36) | 1.41 (2.12) | −6.9% |
| bzip2 -9 | 276.2 | 1.43 (1.69) | 1.35 (1.59) | −5.2% |
| bzip2 -d | 95.4 | 2.16 (2.43) | 2.27 (2.27) | **+5.4%** |
| lz4 -1 | 15.8 | 1.78 (6.79) | 1.78 (6.69) | +0.0% |
| lz4 -9 | 158.7 | 1.50 (1.65) | 1.35 (1.48) | −10.0% |
| lz4 -d | 14.3 | 2.10 (3.78) | 2.06 (3.62) | −2.1% |
| Lua int | 49.0 | 1.42 (1.48) | 1.26 (1.28) | −11.0% |
| Lua tab | 41.9 | 1.31 (1.39) | 1.19 (1.22) | −9.3% |
| Lua str | 270.9 | 1.34 (1.37) | 1.32 (1.33) | −1.6% |
| SQLite | 671.5 | 1.59 (1.60) | 1.54 (1.53) | −2.9% |
| **geomean** | | **1.61 (2.17)** | **1.53 (2.01)** | **−4.9%** |

Unlike the earlier loaded-host run, SQLite improves: 1065.2 → 1034.5 ms,
with non-overlapping ranges (1059.7–1066.9 / 1030.3–1042.8 ms).
bzip2 `-d` takes 205.9 → 217.0 ms (205.3–208.2 / 215.4–217.8 ms).
The short lz4 `-1` and `-d` ranges overlap: neither small change is
established. Wall-clock geomeans also improve, 1.60 → 1.53 of filcc
(−4.7%); the result is not just fewer instructions.

An independent **21-trial bzip2 `-d` rerun**, with the mode list reordered,
gives 206.47 → 217.93 ms (**+5.6%**), ranges 205.37–214.53 /
216.25–222.02 ms. Wall time rises 5.6% and user cycles 5.6%, while branch
misses are essentially unchanged (−0.3%). The cause is not established;
fewer instructions alone do not settle this tradeoff.

**SWI-Prolog's suite**, separately from the eleven-workload geomean,
at 0.02 of its counts, core 6, 11 trials: filcc 11592.6 ms; `-O`
18863.4 ms (**1.63×**, 1.60× instructions); shared lowers 18508.0 ms
(**1.60×**, 1.57× instructions), **−1.9% time**, with disjoint ranges
(18784.1–19162.5 / 18421.6–18620.6 ms). Its printed program names/counts
match filcc's; this is a workload-output check, not SWI's correctness suite.

### Lever ranking from this stocktake

Globals and memcpy remain estimates from item 19, **not measured gains
on today's compiler**, and their instruction budgets overlap. The
top-ranked slow-call hypothesis has now been tested above and did not
pay off; the compile-time guardrail is also implemented above.

| Rank | Lever | Expected win and evidence | Prerequisite |
| --- | --- | --- | --- |
| Tested | Slow-path register convention | The earlier low-single-digit time hypothesis was not borne out: +0.03% gate time, −0.04% instructions. Scratch allocation opportunity did not translate to a runtime gain. | Contract and implementation reviewed; retain `--slow-calls=save` opt-in, not default. |
| 2 | Globals without getters | About 0.8G gate instructions and 1.6G on SWI in the old profile; roughly 1% gate time inferred, with 10–15% instruction opportunities in zlib `-d` and lz4. | Establish exactly when filcc bypasses initialization/registration; `abi-findings.md` distinguishes a source reading from a GC stress test. |
| 3 | `memcpy` straight to `filc_memmove` | Old estimate: about 4% of SQLite's time, only about 0.4% of an eleven-workload geomean if nothing else changes. Wider inlining already changed the callers, so recount first. | Preserve the agreed bad-copy error observation, not only successful bytes. |
| Implemented | Compile-time gate for `-O` | No direct runtime gain; the single SQLite probe led to the three-file, three-trial guardrail above. | Keep both same-run ratios and the frozen optimized denominator; do not rebaseline away a regression. |

### Fresh instruction profile

`checks.py --categories --variants ref,O,O-lowers`, the same binaries,
callgrind on CCD1 **separately from** the timed runs. Gate totals, including the
runtime and libc: 27.54G instructions for filcc, 47.47G for `-O`, 44.30G
for shared lowers. Shared lowers removes 3.17G (6.7%); 2.46G is frame
stores and 0.50G frame loads. These are callgrind counts, not the native
PMU counts or a new time measurement.

| Category | Current `-O` excess over filcc, G | Share of excess |
| --- | --: | --: |
| Frame loads + stores | 6.98 | 35.0% |
| Runtime, libc, loader | 2.81 | 14.1% |
| Branch selection (compare, branch, constant, boolean) | 2.70 | 13.5% |
| Register moves | 2.56 | 12.9% |
| ALU + extensions | 2.20 | 11.0% |
| Checks | 1.95 | **9.8%** |

Checks were 9% of the pre-regions/pre-wide excess in item 19 and remain
only 9.8% now, not the largest lever. Matching filcc's check-category
count would remove only 4.1% of `-O`'s total instructions, before any
conversion to time. The table is not exhaustive; the denominator includes
negative excesses such as fewer pushes/pops.

SWI at 0.005 of its counts saves 2.27G **program** instructions with
shared lowers, but spends 2.17G more in other objects under callgrind.
GC execution under instrumentation is different: use the native 11-trial
timing and PMU counts above to judge its performance, not this profile's
almost-flat whole-process total. No GC-retention cause is established.

### Measurement record and reproduction

[Samples, categories and provenance](../bench/rebaseline-2026-11-10.json)
keep every native timing sample/event, the 21-trial control, the category
counts, exact binary store paths, input hashes, compiler source-tree hash
and unchanged Fil-C pin. The top-level `samples`/`events` are the eleven
gate workloads; `swipl` and `bzip2_repeat` hold the separate runs.
`run.py --markdown` can print the gate again from that file.

swa is a Ryzen 9 7950X3D, powersave governor, boost enabled, unchanged.
The site-deploy thread confirmed no heavy local builds were planned.
The final gate ran at 15:06:47–15:09:48 UTC with load 0.58–1.11 on
32 logical CPUs and core 22 at most 0.7% busy in 10-second samples;
`run.py` waited 3 s total for cores 6/22 to idle below 5%. SWI's load
was 1.41–2.81, sibling at most 0.1%, with ordinary services and brief
documentation checks elsewhere. This was not a reserved or isolated host.
An initial gate overlapping one compile on CCD1 gave 1.61 → 1.54; the
final gate above had no concurrent compilation or profiling. Callgrind
ran separately on cores 8–15/24–31, between SWI and the final gate.

Build just the candidate modes, without changing the toolchain:

```sh
nix build --impure -f nanofil/bench -o nanofil/bench/out --argstr only O,O-lowers
nix build --impure -f nanofil/bench/swipl.nix -o nanofil/bench/swipl --argstr only O,O-lowers
```

For the **exact** executables on swa, the comparison trees are retained
under `/home/mbrock/filnix-nanofil-perf-rebaseline/.amp/in/`: `cmp` for the
gate and `swcmp` for SWI. From that worktree's root:

```sh
python3 nanofil/bench/run.py --out .amp/in/cmp --ref .amp/in/cmp --swipl .amp/in/no-swipl --modes ref,O,O-lowers --trials 11 --cpu 6 --busy 0.05 --events cycles:u,duration_time --json gate.json
python3 nanofil/bench/run.py --out .amp/in/cmp --ref .amp/in/cmp --swipl .amp/in/swcmp --only swipl --modes ref,O,O-lowers --trials 11 --cpu 6 --busy 0.05 --events cycles:u,duration_time --json swipl.json
VALGRIND=/nix/store/i4dgw3l0d60xg2101370lhyamlc155mq-valgrind-3.26.0/bin/valgrind taskset -c 8-15,24-31 python3 nanofil/bench/profile/checks.py --builds .amp/in/cmp --bench .amp/in/cmp --swipl .amp/in/swcmp --variants ref,O,O-lowers --categories --work checks-work --json checks.json
```

Run profiling and compile probes separately from timing. A fresh build's
`ref` is not the historical denominator: preserve the reference paths in
the data file rather than silently substituting newly compiled filcc code.
The SWI benchmark recipe now supports `O-lowers` and passes library headers
explicitly, fixing the reproduced `gmp.h` build failure. No compiler,
runtime, default, ABI or toolchain pin changed in this re-baseline.

The dated rounds below are historical measurements, not current-default
claims. In particular, their check-count priorities and compile-time
budgets have been superseded.

## Round closed (October 2026, at `07b2b11`)

**Where `-O` stands.** On the quiet gate (swa, 7 trials, eleven
workloads) `-O` runs at **1.85× filcc `-O2`'s time** (2.92× its
instructions), and **1.81× (2.79×)** with `--checks=renew`, which M7 is
making the `-O` default. Every workload is within 1.4–2.4×. This round
began at 2.18× (3.23×) (`2ce8b0f`); the whole effort began at 4.61×
(6.30×) (`3576b51`).

**What this round's items gave** (geomean time, before → after):

- 8, cheap middle end (`--simplify=full`): 2.14 → 1.98.
- 5b-2a, pointer address words as register homes (`--registers=pointers`,
  the `-O` default, root ranges now checked): 1.98 → 1.86, Lua 20–25%;
  bzip2 `-d` is 1.5% slower, a known regression.
- M7's renewal with the replaced check's own pointer (`49cd76d`), on
  pointers: 1.85 → 1.81.
- Compile time and memory, output-identical: backend cuts (`89f557c`),
  shared analyses (`58ad70e`), `-O` within the 1 GB stack (`a12cc89`,
  items 10 and 11). `--registers-limit` is opt-in.
- Measured and not taken: local selection and copy patterns (item 12,
  none over 2%), phi-copy coalescing (under 0.3%), three-address `lea`
  selection (the removable part of two-address copies is 0.3–1.8%,
  mean 0.9%), `--registers=flow`, a renewal site filter.

**What is left, and whose it is.**

- **Check count** (the largest share): hoisting and merging checks
  needs M7's spatial/temporal split (docs/m7.md). M7's.
- **Calls** (12–16%, 36–43% in lz4 `-1`/`-d`): the Fil-C runtime's
  helpers and libc, the same in filcc's builds. The runtime's.
- **Register pressure and frame traffic**: what remains is two-address
  arithmetic and phi copies through shared shadows; each local fix
  measured under 2%.

`-O` now moves on to being a package-build mode (the `-O` survey).

## Summary (October 2026, at `f7197dc`)

**Where we are.** `-O` (with `--checks=reference`, where renewal goes
back to opt-in) runs the eleven gate workloads at a geomean of
**1.98× filcc `-O2`'s time** (2.89× its instructions; run-to-run
spread about ±0.03), quiet swa, 7 trials. The round started at
**4.61× (6.30×)** on the first ten workloads, at `3576b51`. All eleven
are within 1.45–2.5×. The target was 1.5–2×.

**How.** Each step's gate run, before → after. The workload set gained
SQLite at 3a's default and the reference pin changed once, so the steps
chain only approximately:

| Step | Geomean time (instructions) |
| --- | --- |
| Baseline, every value in a stack slot | 4.61 (6.30) |
| 1 switch dispatch by binary search | → 4.16 (5.76) |
| 2 branch selection | → 3.98 (5.38) |
| 3a whole-function scalar register homes (default; SQLite added) | → 3.23 (4.93) |
| 3b register operands, region checker | → 3.14 (4.49) |
| 5a-loads frame cells | 3.06 → 2.89 |
| 7a inline small constant `memcpy` | 2.87 → 2.67 |
| split float pools | 2.68 → 2.46 |
| 6a no borrow test in checks | 2.46 → 2.44 |
| 4 inlining small leaf functions | 2.44 → 2.34 |
| 3d a home per temporary (`--registers=temps`) | 2.35 → 2.24 |
| 9 phi shadows shared by position | 2.24 → 2.15 |
| punned union reads promote | 2.14 → 2.13 |
| 5b-1 `--registers=flow` (opt-in, not adopted) | 2.12 |
| 8 cheap middle end (`--simplify=full`, the `-O` default) | 2.14 (3.23) → 1.98 (2.89) |
| M7 check renewal (`--checks=renew`, opt-in; docs/m7.md), measured | 1.98 (2.89) → 2.00 (2.77) |
| 5b-2a pointer address homes (`--registers=pointers`, the `-O` default; bzip2 `-d` 1.5% slower) | 1.98 (2.89) → 1.86 (2.91) |
| M7 renewal after `49cd76d`, on pointers (`--checks=renew`) | 1.85 (2.92) → 1.81 (2.79) |

Every step is translation-validated or checked against the reference
path, and the reference stays selectable and snapshot-identical. No
check was weakened, and no root or GC invariant changed except item 9's
shadow sharing (option A, Oracle-reviewed).

**The gate now** (at `f7197dc`, quiet swa, 7 trials, cpu 6, ratio to
filcc `-O2`: time (instructions), with its min..max time range). At
`f7197dc` `-O` included simplify and check renewal; renewal goes back
to opt-in (`--checks=renew`) after the measurement below, so
`-O --checks=reference` is the `-O` that follows:

| Workload | filcc ms | `-O --checks=renew` | `-O` (`--checks=reference`) |
| --- | --: | --: | --: |
| zlib -6 | 135.0 | 2.32 (3.50) 2.28..3.98 | 2.36 (3.92) 2.32..2.36 |
| zlib -d | 19.6 | 1.81 (3.02) 1.79..1.82 | 1.81 (3.03) 1.80..1.85 |
| bzip2 -9 | 278.5 | 1.67 (2.06) 1.66..1.69 | 1.74 (2.33) 1.73..1.75 |
| bzip2 -d | 95.0 | 2.83 (2.62) 2.83..2.86 | 2.29 (2.92) 2.29..2.34 |
| lz4 -1 | 15.0 | 2.11 (10.16) 2.06..2.17 | 2.16 (10.18) 2.13..2.33 |
| lz4 -9 | 164.1 | 2.04 (2.60) 1.97..2.12 | 2.02 (2.65) 1.98..2.11 |
| lz4 -d | 13.9 | 2.57 (5.36) 2.49..2.62 | 2.49 (5.36) 2.44..2.61 |
| lua int | 50.2 | 1.95 (1.83) 1.95..1.96 | 2.00 (1.87) 1.96..2.42 |
| lua tab | 43.1 | 1.80 (1.77) 1.79..1.80 | 1.80 (1.82) 1.79..1.80 |
| lua str | 266.3 | 1.45 (1.51) 1.42..1.48 | 1.45 (1.54) 1.41..1.48 |
| sqlite | 660.0 | 1.84 (1.84) 1.83..1.86 | 1.89 (1.93) 1.89..1.94 |
| geomean | | 2.00 (2.77) | 1.98 (2.89) |

Renewal removes 4% of instructions (bzip2 `-9` 11%, zlib `-6` 11%) but
bzip2 `-d` runs 24% slower with it, on 10% fewer instructions (269 ms
against 218 ms, every trial). Without bzip2 `-d`, renewal is 0.99× in
time. Pinned down on swa (Ryzen 9 7950X3D, Zen 4), `BZ2_decompress`
linked alone, `-O` against `-O --checks=reference`:

| | `--checks=reference` | `-O` (renew) |
| --- | --: | --: |
| cycles | 1.05G | 1.31–1.37G |
| instructions | 4.21G | 3.78G |
| pipeline resyncs (`resyncs_or_nc_redirects`) | 0.03M | 7.1M |
| op-cache misses | 42M | 88M |
| branch misses | 5.0M | 5.1M |
| `BZ2_decompress` size, frame | 213 KB, 1296 B | 184 KB, 1712 B |

It is not layout. Shifting the function by 16–2048 bytes, aligning
every block to 16, 32 or 64, and moving every frame displacement by up
to 832 bytes leave both builds where they are (renew 1.28–1.45G, the
reference 1.04–1.06G). The 7.1M resyncs at roughly 40 cycles each are
the whole gap. They are memory-dependence mispredictions: with
speculative store bypass disabled (`prctl`, which on AMD also disables
predictive store forwarding) they fall to 0.01M in both builds, and
both run at 1.57G. Their samples sit in the frame-to-frame phi copy
blocks. Putting the full null and bounds tests back in front of each of
renew's 716 flag tests, in renew's own code, recovers only a third
(1.28G, 5.0M resyncs), so most of the cost comes from what renewal does
to the surrounding code (P1 kept live, a larger frame, different
copies), not from the flag test. M7's orb measured renewal 4% faster on
the same builds, so the effect is specific to this microarchitecture's
predictors. No cheap emission fix was found.

The
previous table (at `2ce8b0f`, 2.18 (3.23), before simplify and
renewal) is in git history.

**Measuring a change that grows or reshuffles the frame.** On swa's Zen
4, bzip2 `-d`'s time follows `BZ2_decompress`'s frame layout through
the memory-dependence predictor, not only its instruction count. Its
pipeline resyncs (`perf stat -e resyncs_or_nc_redirects`) were 0.03–0.1M
in every reference layout tried and 2–8M in renewal's. With speculative
store bypass disabled (`prctl(PR_SET_SPECULATION_CTRL,
PR_SPEC_STORE_BYPASS, PR_SPEC_DISABLE)`, which on AMD also disables
predictive store forwarding) the resyncs vanish in every build, which
identifies the predictor. So judge such a change by time on quiet swa,
and report bzip2 `-d`'s resyncs next to its instructions.

The renewal bisect (`NANOFIL_RENEW_SITES`, 2abf006) found no site or
small set that causes it, and the effect is not additive. Every 90-site
chunk of sites 0–630 stays at baseline. 630–716 gives 8.2M, but none of
its quarters does. Inside 673–716 the count jumps between 0.1M and 8.0M
as single sites are added or dropped. Those renewals barely execute. With
frame offsets normalized, the executed code equals the reference's
except for the renew sequences; only the frame differs (1312 → 1712
bytes, every slot moved). Pure layout changes of the reference build
(a frame shift, slot permutations, first-fit against other pointer
pooling, a moved stack) all stay at 0.09M or below, so the trigger is
not understood. Sites 0–690 keep all of renewal's instruction savings
(3.785G against 4.058G) at baseline resyncs, but a cutoff fitted to one
function on one CPU is not a rule, and renewal stays opt-in without one.

As data points (quiet swa, `f5bbb50`, bzip2 `-d`, minimum of 5 runs,
twice: cycles, instructions, resyncs):

| Build | cycles | instructions | resyncs |
| --- | --: | --: | --: |
| `-O` (`--checks=reference`) | 1.036–1.058G | 4.195G | 22–30k |
| `--checks=renew` | 1.432G | 3.785G | 8.46M |
| `--checks=guard` (M7 slice A, `51dd4eb`) | 1.436–1.438G | 3.718G | 8.72M |
| renew sites 0–690 | 1.017–1.022G | 3.784G | 40k |
| renew sites 0–716 | 1.322G | 3.785G | 6.08M |

Sites 0–690 run bzip2 `-d` 3–4% faster than the reference. Guard keeps
renewal's resyncs. On the gate, `-O` is 1.99 (2.90), renew 2.01 (2.77)
and guard 2.01 (2.75); guard leads on zlib `-6` (2.30 against 2.36) and
lz4 `-9` (1.97 against 2.16), and bzip2 `-d` (2.84 against 2.30) cancels
it.

**What remains, and why it stays** (shares of `-O`'s instructions, from
the profile at `04c7e7c` and the re-measurement under 5b):

- **Check count, 18–39%.** Each check is the pin's own sequence (6a);
  the gap is how many run. filcc merges and hoists checks (bzip2 `-9`:
  540M against 230M). Widening a check moves a trap before earlier
  stores and reports the wrong access. That is the observation-contract
  change campaign.md rules out, so 6c-2 was rejected. Hoisting needs
  M7's spatial/temporal split. This is the gap that stays.
- **Pointer frame traffic, 16–30%** at `04c7e7c`, stores included;
  64-bit frame-word loads alone are 6–17%. Each access reloads the
  pointer and lower from the frame. Forwarding is exhausted: 5b-1 reaches what
  is still in a register, at most 1.7%. What is left (2.5–11%, up to
  16% across calls) needs pointer homes in registers. That is register
  pressure in the hot functions (3d), plus GC root rules for lowers
  held in registers (5b-2, deferred). The loads hit L1, so time gains
  would be smaller.
- **Calls to extern helpers, 12–16%** in lz4 `-9`, Lua str and SQLite,
  and 36–43% in lz4 `-1`/`-d`. The Fil-C runtime's helpers (allocation,
  `memcpy`/`memset` of non-constant size, string and pollcheck slow
  paths) and libc are out-of-line calls through the ABI's frame
  protocol. The runtime's own instructions are 18–26% of lz4
  `-1`/`-d`, Lua str and SQLite. filcc's builds run the same runtime, so
  only the calling side is nanofil's to shrink: wider small-copy
  filters, and inlining across modules, which nanofil does not do.
- **Register pressure.** Sixteen registers hold scalar homes, scratch and
  the checks' operands. bzip2 `-d`'s `BZ2_decompress` keeps phi shadows
  in the frame (0.69G), and webs (3d) would not change that.
- Selection (5–15%: boolean tests, constant moves, `setcc`) and copies
  (4–13%) were each spread over many small patterns; the middle end
  (item 8) took the largest of them (3.23 → 2.89 instructions).

## The benchmark gate

[`bench/`](../bench) builds zlib 1.3.2 (`minigzip`), bzip2 1.0.8, lz4
1.10.0, Lua 5.4.7 and SQLite 3.51.2 (the amalgamation and shell of
[nix/sqlite.nix](../nix/sqlite.nix)) with filcc `-O2` (`ref`) and with nanofil in each
mode, through the same `nanofil-cc` wrapper the Nix checks use:

| Mode | nanofil options |
| --- | --- |
| `off` | none: the reference backend without the middle end |
| `O` | `-O`: pointer address homes, region operand selection, wide inlining, full simplification, combined checks and shared uppers; lowers remain owned per temporary |
| `O-lowers` | `-O --lowers=shared`: lever 3, still opt-in |
| `O-reuse` | `-O --checks=reuse` ([m7.md](m7.md)) |
| `O-noinline` | `-O --inline=none` |
| `O-refbranches` | `-O --branches=reference`: `-O` before item 2 became its default |
| `O-stack` | `-O --registers=stack`: the reference emission under the middle end (`--argstr only O,O-stack` builds a subset) |
| `O-call` | `-O --memcpy=call` |

The modes `O-local`, `O-function`, `O-operands`, `O-cells` and `O-flow`
of earlier tables measured register modes retired in October 2026
(register modes, below).

From the repository root, on swa (or any quiet x86-64 machine with perf):

```sh
nix build --impure -f nanofil/bench -o nanofil/bench/out
cd nanofil/bench && python3 run.py            # --trials N --cpu C --modes ref,O --only lua
```

`run.py` first runs every workload with every build and requires its
stdout to equal ref's byte for byte. Then it runs one warm-up round and
seven timed rounds; within a round each workload runs every mode in a
shuffled (seeded) order, pinned to one CPU under `perf stat`, which
counts user instructions and task-clock. Before each run it waits until
the pinned core and its SMT sibling are below 5% busy. It prints
medians, each mode's ratio to ref (time, with instructions in
parentheses, and the trials' min..max), the geometric means, and writes
the samples to `results.json`. A full run takes about ten minutes.

The inputs are built by Nix from pinned sources only: `text` is the
sorted C sources of the four tarballs, repeated to 4 MiB; `random` is
4 MiB of SHA-256 counter output. The workloads compress and decompress
them (decompression inputs are ref's own output) and run three Lua
scripts: [int.lua](../bench/int.lua) (an integer loop),
[tab.lua](../bench/tab.lua) (table reads) and
[str.lua](../bench/str.lua) (string formatting, sort, gsub), and SQLite
on [sqlite.sql](../bench/sqlite.sql): an in-memory database of 5,000
customers and 50,000 orders with joins, windows, a correlated subquery,
JSON, updates, FTS5 and a sort. At the current stocktake a saved-state
`-O` compile of preprocessed `sqlite3.c` takes 228 s and about 2.1 GiB
RSS on swa's core 14 with a 4 GB Prolog stack. Build only the modes you
compare (`--argstr only O,O-lowers`).

It is not part of `nix flake check`: timings need a quiet machine.

filcc is not deterministic: compiling the same file twice gives different
code (October 2026; zlib's `deflate.c`, bzip2's `blocksort.c`, lz4's
`lz4.c` and `lz4hc.c` all differ run to run, and three compiles of
`lz4.c` disassemble to 57,561, 57,729 and 57,594 lines). A rebuilt filcc
lz4 ran `-9` in 2.99G instructions once and 2.84G another time. The
cause is FilPizlonator's check order, which follows heap addresses
([abi-findings.md](abi-findings.md#filcc-output-depends-on-heap-addresses)). So pin
the reference: `run.py` and `profile.py` take filcc's builds from
`bench/ref/PROGRAM/ref` when it exists (`--ref DIR`), else from `out`.
Pin a program once, as a GC root, with

```sh
nix-store --add-root nanofil/bench/ref/sqlite/ref --realise $(readlink -f nanofil/bench/out/sqlite/ref)
```

and compare runs only against the same `ref` (run.py prints its path).

### Baseline (October 2026)

At [`ab05a5b`](https://github.com/mbrock/filnix/commit/ab05a5b682bb) on
swa (Ryzen 9 7950X3D, CPU 6), seven trials, median task-clock in ms with
user instructions:

| Workload | ref | off | O | O-reuse | O-local |
|---|--:|--:|--:|--:|--:|
| zlib -6 text | 133.4 ms, 1.96G | 1128.0 ms, 23.87G | 613.0 ms, 11.72G | 616.2 ms, 11.72G | 590.1 ms, 11.52G |
| zlib -d text | 17.8 ms, 0.19G | 106.9 ms, 2.38G | 59.8 ms, 0.89G | 58.1 ms, 0.89G | 54.0 ms, 0.87G |
| bzip2 -9 text | 273.6 ms, 4.67G | 2562.2 ms, 52.47G | 981.8 ms, 18.56G | 979.3 ms, 18.56G | 898.1 ms, 18.04G |
| bzip2 -d text | 93.4 ms, 1.43G | 527.5 ms, 11.90G | 581.1 ms, 6.63G | 580.0 ms, 6.63G | 547.0 ms, 6.42G |
| lz4 -1 random | 13.5 ms, 0.03G | 145.3 ms, 2.23G | 53.2 ms, 0.71G | 52.1 ms, 0.71G | 50.8 ms, 0.71G |
| lz4 -9 text | 164.2 ms, 2.99G | 4580.2 ms, 73.54G | 1066.1 ms, 17.91G | 1079.0 ms, 17.91G | 959.7 ms, 17.54G |
| lz4 -d text | 12.6 ms, 0.07G | 181.8 ms, 3.13G | 81.5 ms, 1.29G | 83.1 ms, 1.29G | 81.0 ms, 1.30G |
| lua int | 53.0 ms, 1.19G | 706.2 ms, 13.76G | 335.5 ms, 7.27G | 338.8 ms, 7.27G | 325.0 ms, 7.00G |
| lua tab | 42.7 ms, 0.98G | 431.8 ms, 9.86G | 266.4 ms, 5.66G | 265.2 ms, 5.66G | 256.4 ms, 5.46G |
| lua str | 263.2 ms, 3.53G | 2939.9 ms, 37.44G | 503.4 ms, 7.41G | 500.6 ms, 7.40G | 488.9 ms, 7.30G |

Ratio to filcc `-O2`, time (instructions):

| Workload | off | O | O-reuse | O-local |
|---|--:|--:|--:|--:|
| zlib -6 text | 8.45 (12.16) | 4.59 (5.97) | 4.62 (5.97) | 4.42 (5.87) |
| zlib -d text | 6.00 (12.32) | 3.36 (4.62) | 3.26 (4.62) | 3.03 (4.47) |
| bzip2 -9 text | 9.36 (11.23) | 3.59 (3.97) | 3.58 (3.97) | 3.28 (3.86) |
| bzip2 -d text | 5.65 (8.34) | 6.22 (4.65) | 6.21 (4.65) | 5.86 (4.50) |
| lz4 -1 random | 10.79 (74.92) | 3.95 (23.91) | 3.87 (23.90) | 3.77 (23.97) |
| lz4 -9 text | 27.90 (24.62) | 6.49 (6.00) | 6.57 (6.00) | 5.85 (5.87) |
| lz4 -d text | 14.45 (44.00) | 6.48 (18.22) | 6.61 (18.22) | 6.43 (18.23) |
| lua int | 13.32 (11.59) | 6.33 (6.12) | 6.39 (6.12) | 6.13 (5.89) |
| lua tab | 10.11 (10.05) | 6.24 (5.76) | 6.21 (5.76) | 6.00 (5.57) |
| lua str | 11.17 (10.59) | 1.91 (2.10) | 1.90 (2.09) | 1.86 (2.07) |
| geomean | 10.58 (16.40) | 4.61 (6.30) | 4.60 (6.30) | 4.36 (6.16) |

`-O` is 2–6× slower than filcc, 4.5× by the geometric mean, and the
time ratios follow the instruction ratios except where noted below.
`--checks=reuse` changes nothing after `-O` ([m7.md](m7.md)), and
`--registers=local` gains about 5%.

## Where the instructions go

### Method

Instruction-level attribution needs to know what produced each emitted
instruction. [`bench/profile/marks.patch`](../bench/profile/marks.patch)
makes a copy of the emitter put a local label before each IR
instruction, each ABI action, each part of a jump (branch test, phi
copies, poll, jump) and each frame-slot access (naming the slot's kind:
temporary, lower, phi shadow, thread, aux). The post-emission passes
(register homes, operands, cells) would see a mark as a block boundary,
so they run on the stream without marks, and the emitter writes the
marked stream they ran on after each function as comments.
[`remark.py`](../bench/profile/remark.py) aligns the two block by block
(labels survive the passes) and puts each mark back before the line its
pre-pass line became. The marked and unmarked binaries' `.text` are
identical (checked for all five programs at `04c7e7c`).
[`bench/profile`](../bench/profile/default.nix) builds the programs
with it at `-O` and gives each instruction its line in the marked `.s` as
DWARF line info. [`loc.awk`](../bench/profile/loc.awk) writes it, in
files of 2^20 lines, because valgrind keeps 20 bits of a line number
and `sqlite3.c`'s `.s` has 3.7M lines:

```sh
nix build --impure -f nanofil/bench -o nanofil/bench/out      # inputs and filcc builds
nix build --impure -f nanofil/bench/profile -o nanofil/bench/profile/out
cd nanofil/bench/profile && python3 profile.py                 # valgrind on PATH or $VALGRIND
```

`profile.py` counts the exact executed instructions per `.s` line with
cachegrind (`--cache-sim=no`) and classifies each line by the marker
before it and its form. If the patch stops applying after emitter
changes, regenerate it from a marked copy. Valgrind needs `--aspace-minaddr=0x100000000`: Fil-C's
ioctl wrapper asserts that an integer argument below 4 GiB is not a heap
pointer, and valgrind otherwise places the heap there. Cachegrind's
totals agree with perf's to within 0.1% for the compressors; Lua differs
by up to 1G instructions in GC threads, which this attribution counts as
runtime. IBS op sampling (`perf record -e ibs_op/cnt_ctl=1/u`) of the
same marked binary agreed within about 2 points per category, except that
macro-fused `test`/`jz` pairs count as one op there.

| Category | Instructions |
| --- | --- |
| scalar temps | `rbp` loads and stores of `w`/`l`/`s`/`d` temporaries and phi shadows: operand loads, result stores, phi copies |
| pointer temps | the same for `p` addresses, and temporaries moved at call sites |
| copies | moves between general registers outside checks and ABI sequences: what a home in a register still costs (since register allocation; not in the first profile) |
| checks | the access check sequence (`test`, `cmp`, upper load, `sub`, `jb`/`ja`, flags and alignment) |
| lowers | loads and stores of `lowers[]` entries: flight pointers, phis, call arguments |
| calls/frames | prologue, epilogue, frame push/pop, roots zeroing, origins, call sequences, getters, thunks |
| polls | pollchecks on back edges |
| selection | constant moves, `setcc`/`movzbl` of booleans, `test`/`jz` of them, unconditional jumps |
| ops | the operation itself: ALU instruction, memory access, address arithmetic, `movs`/`movz` extension |
| runtime | everything outside nanofil's code: libc, the Fil-C runtime, the GC |

### Result

At [`3576b51`](https://github.com/mbrock/filnix/commit/3576b5180f1b),
nanofil `-O`, billions of instructions (share of nanofil's total):

| Workload | filcc | nanofil -O | scalar temps | pointer temps | checks | lowers | calls/frames | polls | selection | ops | runtime |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| zlib -6 | 1.97 | 11.73 | 2.97 (25%) | 1.42 (12%) | 2.70 (23%) | 1.31 (11%) | 0.14 (1%) | 0.11 (1%) | 1.53 (13%) | 1.51 (13%) | 0.02 (0%) |
| zlib -d | 0.20 | 0.90 | 0.23 (26%) | 0.11 (12%) | 0.17 (19%) | 0.11 (12%) | 0.06 (7%) | 0.01 (1%) | 0.10 (11%) | 0.09 (10%) | 0.02 (2%) |
| bzip2 -9 | 4.69 | 18.56 | 4.08 (22%) | 2.12 (11%) | 5.20 (28%) | 1.72 (9%) | 0.36 (2%) | 0.17 (1%) | 2.06 (11%) | 2.83 (15%) | 0.03 (0%) |
| bzip2 -d | 1.43 | 6.63 | 2.21 (33%) | 0.69 (10%) | 1.34 (20%) | 0.64 (10%) | 0.06 (1%) | 0.06 (1%) | 0.80 (12%) | 0.80 (12%) | 0.02 (0%) |
| lz4 -1 rnd | 0.03 | 0.71 | 0.04 (6%) | 0.04 (5%) | 0.03 (4%) | 0.02 (3%) | 0.22 (31%) | 0.00 (0%) | 0.02 (3%) | 0.02 (3%) | 0.32 (45%) |
| lz4 -9 | 2.84 | 17.94 | 5.19 (29%) | 1.52 (8%) | 1.99 (11%) | 1.02 (6%) | 3.72 (21%) | 0.09 (0%) | 2.34 (13%) | 1.55 (9%) | 0.53 (3%) |
| lz4 -d | 0.07 | 1.32 | 0.07 (5%) | 0.06 (5%) | 0.08 (6%) | 0.04 (3%) | 0.32 (24%) | 0.00 (0%) | 0.05 (4%) | 0.06 (5%) | 0.62 (47%) |
| lua int | 1.19 | 7.37 | 2.01 (27%) | 0.47 (6%) | 0.67 (9%) | 0.44 (6%) | 0.07 (1%) | 0.05 (1%) | 2.67 (36%) | 0.88 (12%) | 0.11 (2%) |
| lua tab | 0.98 | 5.71 | 1.51 (26%) | 0.39 (7%) | 0.59 (10%) | 0.37 (6%) | 0.01 (0%) | 0.04 (1%) | 2.02 (35%) | 0.72 (13%) | 0.06 (1%) |
| lua str | 2.94 | 6.22 | 0.69 (11%) | 0.56 (9%) | 0.94 (15%) | 0.48 (8%) | 0.86 (14%) | 0.03 (0%) | 0.82 (13%) | 0.83 (13%) | 1.00 (16%) |

Per-function cachegrind counts on the filcc builds show the same
functions 4–7× smaller (`longest_match` 6.77G vs 0.97G,
`BZ2_decompress` 5.54G vs 1.10G, `luaV_execute` 7.05G vs 1.17G).

### Where we are now (04c7e7c)

At [`04c7e7c`](https://github.com/mbrock/filnix/commit/04c7e7cb1d09)
(`-O` is `--registers=temps`, `--inline=small`, phi shadows shared), the
same method, all eleven workloads, billions of instructions (share of
nanofil's total):

| Workload | filcc | nanofil -O | scalar temps | copies | pointer temps | checks | lowers | calls/frames | polls | selection | ops | runtime |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| zlib -6 | 1.97 | 8.02 | 0.17 (2%) | 0.85 (11%) | 1.07 (13%) | 2.42 (30%) | 1.08 (13%) | 0.14 (2%) | 0.11 (1%) | 0.95 (12%) | 1.22 (15%) | 0.02 (0%) |
| zlib -d | 0.20 | 0.62 | 0.02 (3%) | 0.07 (12%) | 0.09 (15%) | 0.15 (25%) | 0.09 (15%) | 0.06 (9%) | 0.01 (1%) | 0.03 (5%) | 0.08 (12%) | 0.02 (3%) |
| bzip2 -9 | 4.67 | 11.81 | 0.08 (1%) | 0.88 (7%) | 1.29 (11%) | 4.66 (39%) | 1.28 (11%) | 0.45 (4%) | 0.17 (1%) | 0.64 (5%) | 2.29 (19%) | 0.05 (0%) |
| bzip2 -d | 1.43 | 4.44 | 0.77 (17%) | 0.37 (8%) | 0.53 (12%) | 1.21 (27%) | 0.53 (12%) | 0.06 (1%) | 0.06 (1%) | 0.28 (6%) | 0.63 (14%) | 0.02 (0%) |
| lz4 -1 rnd | 0.03 | 0.32 | 0.00 (0%) | 0.02 (7%) | 0.01 (3%) | 0.03 (8%) | 0.01 (4%) | 0.14 (43%) | 0.00 (0%) | 0.01 (4%) | 0.01 (4%) | 0.08 (26%) |
| lz4 -9 | 2.84 | 9.71 | 0.76 (8%) | 1.27 (13%) | 0.78 (8%) | 1.83 (19%) | 0.78 (8%) | 1.48 (15%) | 0.09 (1%) | 1.32 (14%) | 1.20 (12%) | 0.21 (2%) |
| lz4 -d | 0.07 | 0.54 | 0.00 (1%) | 0.03 (6%) | 0.03 (5%) | 0.07 (13%) | 0.04 (7%) | 0.20 (36%) | 0.00 (0%) | 0.03 (5%) | 0.05 (9%) | 0.10 (18%) |
| lua int | 1.18 | 2.88 | 0.00 (0%) | 0.26 (9%) | 0.40 (14%) | 0.60 (21%) | 0.40 (14%) | 0.08 (3%) | 0.05 (2%) | 0.44 (15%) | 0.53 (18%) | 0.11 (4%) |
| lua tab | 0.96 | 2.18 | 0.00 (0%) | 0.19 (9%) | 0.32 (15%) | 0.53 (25%) | 0.33 (15%) | 0.00 (0%) | 0.04 (2%) | 0.32 (15%) | 0.42 (19%) | 0.02 (1%) |
| lua str | 2.60 | 4.78 | 0.02 (0%) | 0.18 (4%) | 0.40 (8%) | 0.85 (18%) | 0.41 (9%) | 0.75 (16%) | 0.03 (1%) | 0.31 (7%) | 0.63 (13%) | 1.21 (25%) |
| sqlite | 10.98 | 21.83 | 0.25 (1%) | 0.88 (4%) | 2.31 (11%) | 5.40 (25%) | 2.32 (11%) | 2.65 (12%) | 0.14 (1%) | 1.25 (6%) | 2.76 (13%) | 3.86 (18%) |

The campaign so far, `-O` against filcc `-O2`: nanofil's instructions
at `3576b51` and now, and the gate's time ratio (instruction ratio) at
[`ab05a5b`](https://github.com/mbrock/filnix/commit/ab05a5b682bb) and at
`04c7e7c` (item 9's gate):

| Workload | instructions then | now | time ratio then | now |
| --- | --: | --: | --: | --: |
| zlib -6 | 11.73G | 8.02G | 4.59 (5.97) | 2.48 (4.08) |
| zlib -d | 0.90G | 0.62G | 3.36 (4.62) | 1.91 (3.20) |
| bzip2 -9 | 18.56G | 11.81G | 3.59 (3.97) | 1.99 (2.52) |
| bzip2 -d | 6.63G | 4.44G | 6.22 (4.65) | 2.39 (3.11) |
| lz4 -1 | 0.71G | 0.32G | 3.95 (23.91) | 2.12 (10.62) |
| lz4 -9 | 17.94G | 9.71G | 6.49 (6.00) | 2.67 (3.41) |
| lz4 -d | 1.32G | 0.54G | 6.48 (18.22) | 2.86 (7.29) |
| lua int | 7.37G | 2.88G | 6.33 (6.12) | 2.13 (2.35) |
| lua tab | 5.71G | 2.18G | 6.24 (5.76) | 1.99 (2.26) |
| lua str | 6.22G | 4.78G | 1.91 (2.10) | 1.51 (1.62) |
| geomean of these ten | | | 4.61 (6.30) | 2.17 (3.44) |
| sqlite (added at `0879a72`; then is the old `-O` there) | | 21.83G | 2.67 (2.48) | 1.97 (1.99) |

With SQLite the geomean is 2.15 (3.27). Scalar frame traffic went from
22–33% of the compressors to 1–3%, except bzip2 `-d` (17%) and lz4 `-9`
(8%), where register pressure leaves phi shadows in the frame
(`BZ2_decompress`'s are 0.69G). Its replacement, moves between
registers, is 4–13%. Lua's switch chains are gone, the runtime's share
of lz4 `-1`/`-d` (its small `memcpy`s) went from 45–47% to 18–26%, and
checks fell only by 6a's borrow test: bzip2 `-9` ran 5.20G of them and
runs 4.66G.

Where the rest is, as a share of `-O`'s instructions:

- **Checks, 18–39%** outside lz4's call-bound runs, now the largest
  category. The sequence is the pin's own eight instructions (6a); the
  gap is their count, which filcc gets down by merging and hoisting
  checks, the class 6c-2 rejected for the observation contract
  (bzip2 `-9`: 540M checks, against filcc's 230M). No item is proposed;
  it is the gap that stays.
- **Pointer payloads and lowers, 16–30%** (lz4 `-1`/`-d` 7–12%). Every
  access reloads the pointer and its lower from the frame after a label
  or a check's `jcc`.
  Measured on the final `.s` (a forward must-analysis per function over
  its CFG, cachegrind counts per line): of the remaining loads of
  pointer and lower frame words, 49–84% read a word whose value was
  loaded or stored earlier on every path with no call or poll in
  between, and nearly all of those are still in the register that
  loaded or stored it. That is 4–12% of all instructions on nine
  workloads (table under 5b-1), reached only by forwarding across both
  labels and checks' `jcc`s. Allowing calls in between adds 5–40
  points of those loads, mostly in Lua and SQLite, but needs
  callee-saved registers. Stores are one address and one lower per
  definition plus pointer phi copies through shadows (zlib `-6` 0.4G,
  SQLite 0.6G).
- **Calls, 12–16%** in lz4 `-9`, Lua str and SQLite, 36–43% in lz4
  `-1`/`-d`. In lz4 `-9`, `LZ4_isLittleEndian` (0.74G) is never inlined:
  it reads a byte of a `U32` union, the local does not promote, and the
  inliner only admits callees whose locals promote. So `LZ4_NbCommonBytes`,
  `LZ4_count` and `LZ4HC_countBack` stay calls too. In lz4 `-1`/`-d` it is
  the small-`memcpy` filter and the `XXH32` helpers.
- **Selection, 5–15%**: boolean tests (`test`/`jz` 2–6%), constant moves
  (Lua 5.8%), boolean materialization (`setcc`/`movzbl` 0.4–2.6%) and
  jumps (0.6–1.9%).
- **Copies, 4–13%**, and in-place zero extensions (`movl %r11d, %r11d`,
  0.4–3.2%) among them.
- **Ops, 12–19%**, already close to filcc's whole count in the
  compressors. Multiplies by a power of two are 0.2–1.7%.

### Findings (3576b51)

- **Every value round-trips through the frame.** Scalar temporaries
  alone are 22–33% of the compressors' instructions; with pointer
  temporaries and lowers, frame traffic is 40–55%. A promoted loop
  variable costs four moves per phi per edge (value to shadow, shadow to
  phi), 12–19% of zlib `-6`, lz4 `-9` and bzip2 `-d`.
- **The phi copies also cost latency.** bzip2 `-d` is *slower* with `-O`
  (577 ms) than without (524 ms) despite 44% fewer instructions: its IPC
  halves (2.4 vs 4.8) and store-to-load forwards rise from 68M to 384M.
  Promotion turned memory variables into loop-carried store/reload chains
  through phi shadows. Register allocation removes them.
- **Lua's switch is a linear compare chain.** `dispatch_cases`
  (c_lower.pl) compares the opcode with each case in turn, about eleven
  instructions per case. Blocks that only compare with a constant and
  branch are 44% of `lua int` and 43% of `lua tab` (3.2G and 2.5G), 7% of
  `lua str`, and at most 1% elsewhere.
- **Checks are 9–28%**, nine instructions plus two frame loads per access.
  filcc's equivalent is four or five (`cmp lower; jb; cmp upper; jae`),
  with the null test and upper load hoisted out of loops.
- **Small functions are called, not inlined.** lz4 `-9` spends 3.6G
  (20%) in calls to `LZ4_read16`, `LZ4_read32`, `LZ4_isLittleEndian`,
  `LZ4_count` and friends, which clang inlines; Lua's `index2value` is
  similar. Each call pushes a frame, zeroes roots and stores origins.
- **Small `memcpy` goes to the runtime.** lz4 `-d` and `-1` spend 45–47%
  in `filc_native_zmemmove` and friends for 8- and 16-byte copies.
- **Boolean materialization.** A branch on a comparison computes
  `setcc`, `movzbl`, stores, reloads, `test`s and `jz`s, then jumps
  twice (`jz false; jmp true; false: jmp false`), even to the next block.
  That is 5–7% outside Lua and 20% in Lua's VM.
- **Polls are about 1%**; not worth changing.
- **ops alone are close to filcc's whole count** (zlib `-6` 1.51G vs
  1.97G, bzip2 `-9` 2.83G vs 4.69G). After the overheads go, the gap
  will be in checks, addressing and the middle end, not in the operations
  themselves.

## Register modes: inventory and retirement (October 2026)

Seven `--registers` modes have accumulated, one per step. Each step's
checker extends the previous one, and temps, the `-O` default, runs all
of them. So most intermediate modes add check time, snapshot modes and
configurations, but no trusted code of their own. Gate at `2ce8b0f`
(7 trials, all modes in one run): geomean time (instructions) ratio to
filcc `-O2`, and the `nanofil` check's step time for each mode (610 s
in all, from the last check's timings):

| Mode | What it is | Trusted code of its own | Untrusted code of its own | Still uses it | Check time | Gate | Dominated by temps? |
| --- | --- | --- | --- | --- | --: | --- | --- |
| `stack` | reference emission (no `-O` default, setjmp functions) | none: it is the reference | none | everything: difftests, snapshot `O.`, `O-stack` configurations | 41 s (`-O`) | 3.48 (4.23) | yes, kept as the reference |
| `local` (M6) | block-local validated scalar cache | `amd64_cache_check.pl`, 266 lines | `amd64_cache.pl` 152; `placed_lines(local)` 25 | 11 program configurations (bzip2, hello, lz4, zlib `local` and `O-local`; Lua `local-plain`, `local-optimized`; SQLite `reuse` = local + `--checks=reuse`); `tests/cache_check.pl` 475, `tests/registers.pl`; m7.md's GC fixtures with reuse | 97 s | 3.32 (4.06) | yes: more instructions and slower on all 11 (lz4 `-1`'s ranges overlap) |
| `function` (3a) | whole-function scalar homes, `split` pools | none: `check_regs` (lines 1–533 of `amd64_regs_check.pl`) runs in every allocating mode | the `split` pool choice (2 clauses in `frame_slots.pl`, 1 in `filc_amd64.pl`). The allocator stays: temps' first lowering runs it (`map`) | the "function corpus" step (the only allocating-mode corpus run); snapshot `F.` | 60 s | 2.58 (4.08) | yes, on instructions on all 11; time ties on lz4 `-1` and `-d` (ranges overlap) |
| `operands` (3b) | `function` with register operands, no cells | none: `check_operands/3` is temps' checker with no cells | `operand_cells(operands, …)`, 1 clause | snapshot `P.` | 36 s | 2.44 (3.50) | yes, instructions on all 11; time within noise only on lz4 `-1`/`-d` |
| `cells` (5a-loads) | `operands` with frame cells, `split` pools | none: the cell rules (`valid_cells/3`, cell stores) are temps' too | `split` pools (as `function`) | snapshot `C.` and `I.` (cells with inlining); the no-`-O` "registers cells" block | 67 s | 2.28 (3.38) | yes, instructions on all 11; time ties on lz4 `-1`/`-d` and Lua str |
| `temps` (3d) | `cells` on a frame with a home per temporary | (all of the above) | `temps_first/5`, own pools | the `-O` default | (the `-O` suites) | **2.18 (3.23)** | — |
| `flow` (5b-1) | `temps` with Rule 1 and label facts | 122 lines (`continued_jump/3`, `edge_facts/4`, `label_facts/5`, `well_formed_facts/4`, `fact_labels/2`) | about 200 lines in `amd64_regs.pl` | opt-in only; snapshot `W.` | about 25 s | 2.16 (3.21) | no: 1–2% faster on four workloads, +14% compile on `sqlite3.c` |

**Proposal.** Keep `stack` (the reference), `temps` (the default) and
the allocator, operand checker and cell checker that temps runs.
Retire as selectable modes:

1. **`local`.** This removes the only intermediate mode with trusted
   code of its own: `amd64_cache_check.pl` (266) and `amd64_cache.pl`
   (152), their 475 lines of checker tests, and 10 program builds. The
   SQLite `reuse` configuration becomes `-O --checks=reuse` on temps.
   `--checks=reuse` does not depend on local. m7.md's "GC fixtures with
   `--registers=local`" step becomes temps. `tests/registers.pl` tests
   immediate selection through `local`. The selection (`sel(local, …)`)
   is the allocating modes' too, so those tests move to temps emission.
   M6 stays in the record (archive/m6.md); the mode no longer runs.
2. **`function`, `operands` and `cells`.** No trusted code goes. Their
   checks run inside temps. This removes the `split` pool choice, three
   snapshot modes (`F.`, `P.`, `C.`; `I.` becomes temps with inlining),
   and about 100 s of check steps (163 s, less the two kept). Two steps are kept, retargeted to
   temps: the corpus run (today's "function corpus", the only corpus run
   through the register checkers) and the no-`-O` block. `-O
   --branches=reference --registers=local` is dropped, since `-O
   --branches=reference` already runs on temps.
3. **`flow`: the orchestrator's choice.** 5b forwarding is closed
   (re-measurement above), so flow is not a base for a later item; 5b-2
   would be function-wide pointer homes under `check_regs`, not facts.
   Either retire it (122 trusted lines, one snapshot mode, about 25 s),
   or make it the default for its 1–2% (its gate test passed with
   separated ranges on four workloads, at +14% compile time). Keeping it
   opt-in pays the cost and gets nothing. Recommended: retire it.

Net, with flow retired: about 390 lines of trusted checker code
(266 + 122), about 400 lines of untrusted code and 475 of tests;
`nanofil` check about 610 s → about 390 s; 10 fewer program builds;
snapshot modes 7 → 3 (`O.`, `T.`, `I.`): 5 outputs per input instead of 9.
Bench modes `O-local`, `O-function`, `O-operands`, `O-cells` go,
`O-stack` stays. The other axes (`--branches`, `--checks`, `--memcpy`,
`--inline`) are not part of this proposal.

**Outcome (approved and done).** The orchestrator approved all three,
flow included, with these conditions: the kept modes' outputs do not
change, every checker rule keeps its test, the removed modes' coverage
moves to temps, and a retired value fails loudly. In the commit after
`7fc3fa2`:

- *Unchanged outputs.* The snapshot's 2,965 outputs (no `-O`,
  `-O --registers=stack`, temps, and temps with inlining) and the `-O`
  assembly of `sqlite3.c` (59 MB) are byte-identical to `7fc3fa2`'s.
- *Removed:*
  - trusted, 377 lines net: `amd64_cache_check.pl` (266) and flow's
    Rule 1 and label facts in `amd64_regs_check.pl` (111);
  - untrusted, 359 net: `amd64_cache.pl`, flow's rewrite, the
    `local` placement and the `split` pool choice;
  - tests, 768 net: `cache_check.pl`, the cache tests in
    `registers.pl`, flow's 31 cases and plants, `bench-registers`.
- *Kept tested.* The function, operands and cells checkers stay because
  temps runs them, with all their fixtures and plants in
  `regs_check.pl`. Unit tests that compiled through `cells`, `function`
  or `operands` compile through temps; those that used `split` pools as
  a comparator use `own` or `shared`.
- *Coverage moved to temps:* difftest, ABI and GC stress (setjmp
  included), the ensure-aux trace, memcpy, checks and programs, all
  without `-O`; the corpus; and reuse with GC stress.
  `--checks=reuse` builds zlib, bzip2, lz4, hello and Lua with and
  without `-O`, and SQLite with `-O`. Before, SQLite's reuse
  configuration ran on local.
- *Refused.* `tests/registers.sh` (a check step) requires each retired
  value, by option and by `NANOFIL_REGISTERS`, to exit nonzero with no
  output and `registers=MODE was retired (docs/perf.md); registers must
  be stack or temps`. Planting `flow` back into the accepted list fails
  it: the mode then falls back silently to stack emission.
- *Check time.* The `nanofil` check went from 498 s to 396 s and from 95
  steps to 65. Program builds: 10 fewer, 5 more (`O-reuse` for zlib,
  bzip2, lz4, hello and Lua). Snapshot: 5 outputs per C input instead
  of 9.

## The plan

Ranked by expected yield over cost. Yields are shares of `-O`'s current
instructions from the profile, not measured results; overlapping items
do not add. Every item keeps the reference path (no `-O`, `--registers=stack`,
`--checks=reference`) selectable and byte-identical (snapshot gate),
adds fail-first tests for behaviour it changes, and is measured with the
gate above before it becomes a default.

| # | Item | Expected yield (instructions) | Cost | New safety decision |
| --- | --- | --- | --- | --- |
| 1 | Switch dispatch by binary search | 35–40% of Lua int/tab, 5% of Lua str | small | no |
| 2 | Branch selection: branch on flags, fall through | 5–7%; about 10% of Lua after 1 | small–medium | no |
| 3 | Whole-function scalar register allocation, register operands | up to 20–30%, less in call-heavy functions; more in time where phi chains limit IPC | large | no, under the conditions below |
| 4 | Inlining small functions | about 20% of lz4 `-9`, 5–10% of Lua str | medium | no; changes panic origins |
| 5 | Pointer register allocation | 15–23% of the compressors | large | **yes**: roots |
| 6 | Shorter check sequences | 4–11% | medium | **yes**: check implementation |
| 7 | Inline small constant `memcpy` | 45% of lz4 `-d` and `-1` | medium | **yes**: capability copying |
| 8 | Cheap middle end (folding, value numbering) | small, unmeasured | medium | no |

### Status (04c7e7c, updated at the retirement)

Closed, each the `-O` default unless it says otherwise:

| Item | What landed | Where |
| --- | --- | --- |
| 1 | switch dispatch by binary search | item 1 |
| 2 | branch selection: branch on flags, fall through | item 2 |
| 3a | whole-function scalar register homes | item 3, 3a result |
| 3b | register operands, with the region checker | 3b contract and result |
| 3c | indexed frame operands (lz4's `lea D(%rbp,%rax)` functions) | 3c |
| temps | a home per temporary (`--registers=temps`), the frame grown by at most 1.08× | 3d, temps as the `-O` default |
| 5a-loads | frame cells: loads forwarded from a register within a region | 5a-loads result |
| 6a | no borrow test after `upper − Size` | 6a |
| 6c-1 | checks of related pointers; `--checks=reuse`, opt-in (no time win) | 6c |
| 7 | small constant `memcpy` through a filter in front of the call | 7a result |
| 9 | phi shadows shared by position (option A: shadow lowers stay roots) | 9 result |
| inlining | small local leaf functions (`--inline=small`) | item 4 result |
| 5b-1 | `--registers=flow`: cells across checks' jumps and labels; opt-in, then retired (1–2%, +14% compile) | 5b-1, 5b re-measured |
| punned reads | promote reads a union through a narrower member (lz4) | punned union reads |
| 8 | the cheap middle end (`--simplify=full`) | 8: result |
| retirement | the register modes `local`, `function`, `operands`, `cells` and `flow` removed; `stack` and `temps` remain | register modes |

Rejected or dropped, and why:

| Item | Why |
| --- | --- |
| jump tables | after binary search and branch selection, compare-and-branch blocks are an upper bound of 6% of Lua int/tab (0.17G and 0.12G now) and 1% elsewhere, for a new IR terminator and a control-flow-integrity contract (index extension, the unsigned range test, label differences, every successor known to every checker) |
| store-side 5a (5a, full) | its measured ceiling: cell stores overwritten before a boundary are 2.8–3.8% of `rbp` stores, 0.3–0.5% of static instructions; dropped by the orchestrating thread |
| 6c-2, check widening | moves a trap earlier, before scalar stores that precede the failing access, and reports the first access instead of the failing one: the observation-contract change campaign.md rules out, for 2–4% |
| load reuse (6d) | reaches 0–2% of bzip2 `-9`'s checks: stores through other roots kill the facts, and the 2% needs a type-based alias rule Fil-C does not have |
| loop alignment | `.p2align` at backward-jump targets left the geomean at 2.97 against 2.97 and only moved layout noise, for 0.2% padding |
| webs (3d) | contract approved, then held: temps already beat its estimate, and what remains is register pressure |

Not proposed: 6b (at most 2%). Deferred: 5b, now proposed as 5b-1 below.

### 1. Switch dispatch by binary search

Lower a switch with more than four cases as a balanced binary search
over its sorted case values, comparing with the promoted controlling
type's signedness (`slt` or `ult` at its class), with linear equality
tests at leaves of up to four. `convert_int/3` reads each case value with
the type's signedness, so a numeric sort is the type's order. Duplicate
values after conversion are now rejected, as C11 6.8.4.2p3 requires and
clang does; before, the first case silently won. It is frontend lowering
into existing IR (`cmp`, `branch`), purely scalar, and changes no
observable behaviour of a valid program. Expected: 35–40% of `lua int`
and `lua tab`, 5% of `lua str`. Cost: small, in `c_lower.pl`'s
`dispatch//4`. Validation: difftests of switches over `int`, `unsigned`,
promoted `signed char`, `long` and `unsigned long` with values at each
type's extremes, against clang and the interpreter, with and without
`-O`; a unit test that every case of a 64-case switch is reached within
20 blocks; a reject test for duplicates; snapshot changes only where a
switch has more than four cases; the Lua gate.

*Implemented in this round; see [Results](#results-of-this-round).*

A jump table would go further. Each level of the binary search is a
compare and a hard-to-predict branch (about 7 levels for Lua's 83
opcodes); a table needs one bounds test and one indirect jump. It needs
a new IR terminator, a grammar change for the orchestrator to agree,
with interpreter, validator and emitter support. It is a control-flow
integrity question, not a capability one: the index must be explicitly
zero-extended (an incoming `w` word may have nonzero upper bits), the
range test must be unsigned after subtracting the minimum, the table
should hold label differences (no dynamic relocations), and every
checker must know every successor of the indirect jump.

### 2. Branch selection

Branch directly on a comparison's flags when its only use is the branch
that ends its block (`cmpl; jl`), and lay out the jump to the next block
as a fallthrough. Today a branch on a comparison computes `setcc`,
`movzbl`, stores, reloads, `test`s and `jz`s, then jumps twice. Every
binary-search level of item 1 pays that cost too, so this comes next.
Expected: 5–7%, about 10% of Lua after item 1. Cost: small to medium.
Validation: like M6's immediate selection, an opt-in selection checked
by emitted-form tests, difftests against clang and the interpreter, and
the gate; item 3's checker adds one pairing rule for it (a `jz` on a
register holding `zext(setcc(C, F))` is `j¬C` on flags F, with flags
live across the transfer).

*Implemented in this round; the `-O` default since its gate result, see [Results](#item-2-branch-selection).*

### 3. Whole-function scalar register allocation with register operands

Assign `w`/`l` temporaries, phis and phi shadows to registers for the
whole function: values live across any `call` instruction (calls, polls,
allocation, and the helpers inside fused pointer operations) in the five
callee-saved registers, the others also in `r10`/`r11`. Coalesce phis
with their shadows and inputs, sequentializing the parallel copy, so
most phi copies vanish and the rest are register moves. Then select
operations with register and immediate operands (`addl %r12d, %ebx`)
instead of loading into scratch registers and storing back. The thread
pointer, reloaded from its slot before every call and poll, can live in
a callee-saved register too, though that is under 1% of instructions.
`s`/`d` follow with XMM registers; `x` (x87) temporaries stay in memory.

Expected: most of the scalar-temp share where registers suffice. Five
callee-saved registers will not hold every call-crossing value of
call-heavy functions such as `luaV_execute` or `BZ2_decompress`, so the
first step is to estimate coverage per hot function from the profile's
per-slot counts. Time should gain more than instructions where phi
chains bound IPC (bzip2 `-d`). Cost: large.

Coverage, estimated by `bench/profile/coverage.py` on the marked `-O`
build (selected branches). A home is an rbp offset that no pointer
payload, lower or address-taking instruction touches. Liveness is per
offset over the function's control-flow graph, and a home crosses a
call when it is live after a call that returns. The script colours
homes greedily by executed instructions (cachegrind), without splitting
and with temps that share a slot merged into one node, so it
underestimates:

| Function (workloads) | Scalar home traffic | Live across a call | Covered | Covered if slow paths save `r10`/`r11` |
|---|--:|--:|--:|--:|
| `luaV_execute` (lua int, tab, str) | 1.92G, 26% of the function | 84% | 98% | 100% |
| `longest_match` (zlib -6) | 2.16G, 34% | 36% | 92% | 94% |
| `BZ2_decompress` (bzip2 -d) | 1.74G, 34% | 65% | 47% | 53% |
| `LZ4HC_InsertAndGetWiderMatch` (lz4 -9) | 3.68G, 52% | 68% | 70% | 70% |
| all four | 9.50G | | 76% | |

`frame_slots` already packs short-lived temps into a few hot slots
(`luaV_execute`'s five hottest homes carry 87% of its traffic), so few
registers go far: at most 6 of its homes are live at once. `BZ2_decompress`
is limited by pressure: a median of 22 and at most 26 homes are live at
once, the state its resumable decoder keeps across the loop.
`LZ4HC_InsertAndGetWiderMatch` is limited by real calls (`LZ4_read32`, `LZ4_count`, `LZ4HC_countBack`),
which inlining (item 4) removes. The last column assumes that poll,
store-barrier and ensure-aux slow paths, which are cold, save `r10`/`r11`.

It is not a new safety decision under four conditions, which Oracle
checked against the runtime and emitter. The runtime never inspects
mutator registers: stacks are scanned only through `top_frame` lowers,
and longjmp ends in native `_longjmp`, which restores callee-saved
registers for the setjmp caller as the ABI requires. Getters, thunks and
adapters that use `rbx`/`r12`/`r13` save and restore them.

- Functions that call setjmp keep reference emission, as in M6.
- Only `w`/`l` homes that never alias a `p` payload or lower (frame
  slot sharing can mix them) are eligible, as in M6. Putting pointer
  material in registers is item 5.
- Callee-saved registers are saved after the stack check and restored
  before every `leave`: success, exception and native returns.
- Allocated registers are disjoint from the emitter's scratch registers
  (`rax`, `rcx`, `rdx`, `rsi`, `rdi`, `r8`, `r9`). Check-fail blocks read
  `rax`/`rcx`. A phi written on a poll edge is live across the poll's call.

Validation extends M6's translation validation instead of trusting the
allocator, in the style of Rideau and Leroy's validated allocation. The
reference stream (every value in its slot) and the allocated stream must
have the same control skeleton and the same order of non-move
instructions. The allocator supplies an untrusted location map per
label. The checker computes its own width-aware liveness on the reference
stream (low and high halves separately, as M6 does, since a `w` value
can be stored at `l` width). At every transfer it requires equal values
for live homes, every non-allocatable register and the flags; at a label
it assumes fresh common values; a call clobbers caller-saved registers
to fresh shared values; at `ret`, callee-saved registers, `rsp` and
`rbp` must equal their entry values. Its control-flow graph must include
every local label (`..jnz.false`, poll and no-poll labels, `..exc`,
`..fail.*`), fallthrough, the stack-overflow jump and `ud2`, and reject
any unknown transfer. Operations pair by `amd64_contract.pl` form with
operand roles (subtraction order, two-address destinations, `div`'s
`rax`/`rdx`, `cl` counts, `setcc` partial writes, imm32 sign extension),
treating arithmetic as uninterpreted. Memory operands may name only
non-allocated homes, never the stale slot of an allocated one. Once
measured better, it replaces the region-local `--registers=local`.

*Step 3a (register homes, moves only) implemented as
`--registers=function`, the `-O` default since its gate result; see
[Results](#item-3a-whole-function-scalar-register-homes).*

#### Step 3b: register operands, and the region checker's contract

*Contract written before the implementation, for review.*

3a leaves values flowing through scratch registers: `movl %ebx, %eax;
movl %r13d, %ecx; cmpl %ecx, %eax` where `cmpl %r13d, %ebx` would do, and
`movl $1, %ecx; addl %ecx, %eax`. A rewrite pass over the 3a stream
(untrusted, `amd64_regs.pl`) forwards register and immediate copies into
the instructions that read them, retargets a scratch result into the home
it is copied to, and deletes copies left dead. The region checker
(`amd64_regs_check.pl`) relates the 3a stream A (already validated
against the reference R) to the rewritten stream B. It knows nothing of
the rewrite's rules.

**Lines.** A *move* is an `ins(mov,{l,q},[Src,reg(Y)])` term whose source
is a general register or an integer immediate, or `ins(movabs,q,[imm(I),reg(Y)])`,
where Y is not `rsp` or `rbp`; no move writes the flags. Every other line
is a *paired* line, and A and B must contain the same paired lines in the
same order. Moves may appear, disappear or differ freely. Every line of B
must have audited effects (`amd64_contract.pl`), as every line of A does;
the contract admits no high-byte registers (`%ah`).

**Immediates.** An immediate's value is I mod 2^W at its operation's
width W. A `q` operation other than `movabs` accepts only
−2^31 ≤ I < 2^31 (sign-extended; GNU as would otherwise turn `movq` into
`movabs` without sign extension, or reject it), an `l` one
−2^31 ≤ I < 2^32, `b` and `w` their own ranges, a shift count 0..255, and
`movabs` −2^63 ≤ I < 2^64. A symbolic immediate (`imm(Sym)`) is never a
move and is compared syntactically.

**Values.** Each stream has a symbolic state: the low and high 32 bits
of each general register, each XMM register as one value, and the
flags. A value is a ground term: `const(N)` (N in 0..2^32−1), `in(R,H,K)`
(the value of half H of R at region entry, K = shared or the stream's
name), `res(J,P,H)` (half H of output P of paired line J; an XMM or flags
output has one value, `res(J,P)`), and the width wrappers
`byte(V)`, `word(V)`, `merge8(Old,New)` and `merge16(Old,New)` for 8- and
16-bit reads and writes. Equality is syntactic (`==`); arithmetic is
uninterpreted.

- A move executes in its stream only. `movq` copies both halves,
  `movl` copies the low half and sets the high half to `const(0)`, an
  immediate sets constants (sign-extended to the high half for `q`;
  `movl $I` zero-extends).
- A paired line requires A's and B's lines to have the same mnemonic,
  size, operand count and audited effect shape: each position is a source
  or destination, GPR or XMM, at the same width, and operand kinds match
  per position, except that a source position may be a register in one
  stream and an immediate in the other. A line that is a boundary in
  either stream (below) must be syntactically identical in the other.
  Every operand that is not a register, immediate or memory operand
  (labels, `sym`, `plt`, directive arguments) must be identical. Then,
  position by position: a register or
  immediate source operand must have the same value in A and B at the
  operand's width (a register reads `byte`, `word`, the low half, or both
  halves; an immediate is its `const`s, sign-extended for `q`). A memory
  operand must have the same form, displacement and symbol, and base and
  index registers with equal 64-bit values. A two-address destination
  is also a source and is compared the same way. Implicit operands
  (`div`'s `rax`/`rdx`, `cltd`/`cqto`, flag reads of `jcc`, `setcc` and
  shifts) are fixed by the equal mnemonic and must have equal values; a
  `cl` shift count is an explicit operand, compared like any source.
  Then each written location gets `res` in both streams, at the
  position's location in each: a 32-bit register write sets the low half
  and `const(0)` high, 64 bits both halves, 8 and 16 bits
  `merge8`/`merge16` of *each stream's own* old low half (the source
  check compared only the low byte or word), an XMM write the XMM value,
  and flags the form defines become `res(J,flags)`. Flags a form
  preserves or leaves undefined (`btc`'s ZF, `imul`'s and `div`'s
  undefined flags) get stream-distinct symbols instead. The SSE
  arithmetic forms (`add`, `sub`, `mul`, `div` with `ss`/`sd`) preserve
  the flags; only the integer forms define or undefine them. Because the line
  is the same deterministic instruction on equal inputs, its defined
  outputs are equal.
- Memory is not modelled. Every memory access is a paired line, so both
  streams make the same accesses in the same order at equal addresses
  with equal stored values; a load's result is `res` and is shared.

**Regions.** A region is a maximal run of lines between *boundaries*:
labels, branches (`jmp`, `jcc`), `call`, `ret`, `leave`, `push`, `pop`,
`ud2`, and any write to `rsp` or `rbp`. Boundary lines are paired lines
(so they are identical and in the same order) and cannot be moves. A
region's start state:

- General register families live at the region start get the same
  `in(R,H,shared)` in A and B; dead ones get `in(R,H,a)` in A and
  `in(R,H,b)` in B, so a read B makes of a register that A treats as
  dead is caught. Home registers (`rbx`, `r12`–`r15`, `r10`, `r11`),
  `rsp`, `rbp` and XMM registers always start shared. (Amended by
  item 19, [below](#amendment-home-register-liveness-and-three-pairings-item-19):
  home registers follow liveness too.)
- The flags start shared if live, else as distinct symbols in A and B.
- After a boundary that does not fall through (`ret`, `ud2`, `jmp`), the
  lines up to the next boundary are unreachable: control enters the body
  only at its start and at labels, and boundaries are identical, so B has
  A's CFG. They must pair by mnemonic and size, but nothing is compared
  there, nor at the boundary that ends them; a label reached by a jump is
  covered by the jump's own region end, which compares everything live
  into its target. (Added during implementation: the exception block
  after a `ret` made identical streams fail.)

At each region end, just before the boundary line, A and B must agree,
on both halves of every compared general register, on: every home
register, `rsp` and `rbp`, every XMM register, each scratch register
family (`rax`, `rcx`, `rdx`, `rsi`, `rdi`, `r8`, `r9`) live after that
point, and the flags if live. The boundary line
is then checked as a paired line. At the function's end each `ret` is a
boundary, so B returns what A returns and preserves the callee-saved
registers as A does; 3a's checker proved A does.

**Liveness.** The checker computes scratch-family and flags liveness
itself from R; it never accepts liveness from the rewrite. It is the 3a
checker's liveness pass, extended by one bit per scratch family and one
for the flags: one liveness run per function, shared with 3a's where 3a
runs one. Functions 3a skips (empty map, no candidates) get that one run
with no home bits. If the CFG cannot be built (`successors/2` fails), B = A.
The scope is the implementation body only, not adapters, getters or
thunks. A read at any width uses the
family; a 32- or 64-bit write defines it; an 8- or 16-bit write uses and
defines it (it keeps the rest). Flags: read by `jcc` and `setcc`; defined by any writing line, shifts
included. (The contract first counted a shift, whose zero count keeps the
flags, as a read too. That kept the flags live from a `div`, whose flags
are stream-distinct, to every boundary before the next shift by `%cl`,
and rejected identical streams in zlib's `adler32_z`. A shift's output
flags are shared only if its input flags are equal, so unequal inputs
still give unequal outputs that a later read rejects.) A
`call` uses all seven scratch families (the checker does not know the
callee's arity) and defines them; `ret` uses `rax`, `rcx` and `rdx` (the
fast ABI returns two words in `rdx` and `rcx`; the contract first said
`rax` and `rdx`, and `tests/c/prog/structs.c` failed in operands mode
until the fixture `at_ret_rcx` and this fix); the
stack-overflow jump uses all; `ud2` uses none. This is the same CFG as
3a's, which rejects unknown transfers, so check-fail blocks make `rax` and
`rcx` live at the conditional jumps that reach them. The liveness carries
over from R to A because 3a changes no scratch or flag use or definition:
`substitute/3` replaces only the home operand of a `mov`, `movz*` or
`movs*`, and its inserted saves and restores, which take the live set of
their insertion point, move between callee-saved registers and save
slots. The 3a
checker already proved A is exactly that stream.

**Why the boundaries suffice.** Every path into a region comes through a
boundary: a label (any predecessor's end, which established equality of
everything live there), the line after a branch or call (that boundary's
region end), or function entry, where A and B are the same machine
state. Boundary lines are identical, so what they write lands in the
same place with equal values; in particular `rsp` is equal in A and B at
every instruction, so an asynchronous signal frame lands in the same
place. So at every region start, every live register is in fact equal in
A and B, which is what the shared `in` symbols assume, and a dead one is
not assumed equal. Within a region both streams execute the same paired
lines on values the checker proves equal, so each paired line computes
the same outputs and makes the same memory access. A `call` boundary
has equal arguments, memory and callee-saved registers on both sides, so
the callee behaves the same; the identical `call` line writes `res` to
the same caller-saved locations in both streams. Memory is equal except
for pushed return addresses, which differ between A and B; nanofil code
and the runtime never read them as data (an assumption: every `rip()`
operand the emitter produces is a data symbol). A collector or signal handler only
runs inside calls (polls are calls), and it reads only memory and
`lowers[]`, which are equal. Exceptions return through `leave`/`ret`,
boundaries like any other.

**Fallbacks and errors.** A setjmp function, or any line without
audited effects, keeps B = A. A failed check is an error, never a
silent fallback.

**Costs.** The checker is region-local symbolic execution, linear in the
function, plus eight bits per line in the shared liveness bitsets. It must not
raise the peak memory of `sqlite3.c` with `-O` (5.6 GB) by more than a
few percent; the measurement goes with the result.

**Fail-first fixtures** (`tests/regs_check.pl`), one per rule: a
forwarded read of a register redefined in between; a `movl` copy used at
64 bits; swapped `sub` operands; a different memory displacement or base
value; a deleted or added memory access; a scratch register live at a
region end left different (into a fail block, into a call, at `ret`);
flags read after a region start where they are dead; a read of a register
dead at region entry; a home register different at a label; an
immediate outside imm32 for `q`; `movq $0xffffffff` against `movq $-1`;
a retargeted `subq $16,%rsp` and a `jcc` with a different target (boundary
identity); a register operand swapped for a memory operand; `%ah`; an
8-bit write merged over different upper bits; `movl` against `movq`
into `%rdi` before a call.

Oracle reviewed this contract before implementation. Two blockers are
fixed in the text above: boundary lines were not required to be
identical (a retargeted `subq $16,%rsp` was accepted, leaving `rsp` 16
bytes off), and the `q` immediate rule did not match GNU as. The
should-fix items are folded in too: B's lines must be audited with A's
effect shape, partial writes merge per stream, both halves of every
compared register, preserved or undefined flags are not shared, and
liveness is computed by the checker, once per function.

#### Amendment: home-register liveness and three pairings (item 19)

*Implemented with item 19's lever 1; reviewed before it became the
default (below).* Two changes to the contract above, both in
`amd64_regs_check.pl`:

**Home registers follow liveness.** The liveness sets gain one bit per
home register (bits 8–14, `home_register_bit/2`), computed from the map
3a's checker validated (`operand_lives/5`). A home register is live
where a half of a home mapped to it is live in the reference. A
callee-saved register is also live wherever it holds the caller's
value: everywhere if the map does not save it; if it does, from the
body's start through its save (the *pre* phase) and at every `leave`
and `ret`, which come right after the restores. At a region start a
dead home register gets stream-distinct symbols, as a dead scratch
family does, and at a region end only live ones are compared. This lets
B use a free home register as scratch within a region. It is sound for
the same reason as for scratch families: a dead register is never
assumed equal, so any compared read of it rejects, and the reference
names no allocatable register (`preflight_regs`), so only substituted
moves, saves and restores reach them in A. `r10`/`r11` may hold garbage
at a call or `ret`; 3a's obligation already keeps homes out of them
across calls.

**Three more pairings** (`paired/7`), each the same result from equal
inputs:

| A | B | flags |
| --- | --- | --- |
| `xor`/`sub` of a register with itself, `l` or `q` | the same in any register | defined, shared |
| `add`, `and`, `or`, `xor`, `imul` of two registers | the operands swapped | as the form's (symmetric) |
| `add` of a register or imm32, `sub` of an imm32 | `lea` of the same size (`leal` is audited as a 32-bit write) whose base and index read A's two addends, or whose displacement is A's immediate (negated for `sub`) or the constant A's register addend holds | B's are kept, A's become new: any later read rejects |

A `leal` reads 64-bit base and index registers, but the low 32 bits of
the sum depend only on their low 32 bits, which the checker compares.
`rsp` and `rbp` are excluded as base, index and destination.

**Fixtures** (`tests/regs_check.pl`): `zero_*`, `swap_*` and `lea_*`
operand cases, and `home_case`s for a saved, unmapped register used as
scratch, an unsaved one clobbered, a mapped home live or dead at a
label, identical streams with a mapped home live across one, and a
callee-saved register clobbered after its restore or after `leave`.
Each of eleven planted checker bugs fails at least one: a zero idiom of
two registers, `sub` as commutative, `lea` defining the flags, an
unnegated `sub` displacement, an ignored displacement (base, and base
plus index), a constant register addend's value unchecked, unsaved
registers not live, mapped homes not live, and the callee-saved bits
dropped at `leave`/`ret` or at `ret` only.

**Review.** A reviewing subagent attacked the trusted side with about
30 streams of its own and twelve planted bugs. It found no stream B
the checker accepts that differs from A, and no GC or ABI assumption
broken (homes hold only `w`/`l`/`a` words; the collector reads no
register). It found two should-fix items: no fixture caught dropping
the callee-saved bits at `leave`/`ret` (a write to `rbx` after its
restore was then accepted), and this text was missing. Both are fixed
above. (The constant-addend displacement was added after the review,
with its own fixtures.) Notes, not fixed: `and`/`or`/`xor`'s undefined AF is modelled
as defined, as before this change, and nothing reads AF.

#### Step 3b: result

`--registers=operands` (opt-in; bench mode `O-operands`) runs 3a, then
the rewrite in `amd64_regs.pl` ("Step 3b"), then the region checker
`check_operands/3` in `amd64_regs_check.pl`. The rewrite works one region
at a time: a forward pass propagates register and immediate copies into
later moves, source operands and addressing registers, but never replaces
a home register's name with a scratch one. Moves into dead scratch
registers are deleted. A scratch result copied into registers is written
into the first of them: `op …,%S; mov %S,%H` and
`mov X,%S; op Y,%S; mov %S,%H` become `op …,%H` and `mov X,%H; op Y,%H`.
The liveness is the shared `body_analysis/4` run, extended by the scratch
and flags bits (one run per function; `operand_lives/4` maps it to A).

`LZ4HC_countBack`'s loop head, 3a then 3b:

```
movl %r13d, %eax          movl %r13d, %ebx
movq %rax, %rbx           movl %r12d, %r10d
movl %r12d, %eax          subl %r13d, %r10d
movl %ebx, %ecx           cmpl $3, %r10d
subl %ecx, %eax           jle .LLZ4HC_countBack.L37
movq %rax, %r10
movl %r10d, %eax
cmpl $3, %eax
jle .LLZ4HC_countBack.L37
```

Fixtures: 50 `operand_case`s and their kin in `tests/regs_check.pl`,
covering every rule listed above plus those Oracle's review of the result
asked for. Each of 32 planted checker bugs fails at least one of them.
The implementation found two errors in the contract, both fixed in the
text above: `ret` uses `rcx`, and a shift does not read the flags for
liveness. The first was a miscompile the checker accepted
(`tests/c/prog/structs.c`); the second rejected identical streams. A rewrite
bug that dropped a line's effects (so copies were not invalidated) was
rejected by the checker, as it should be. Oracle's review of the result
found no blockers. It found the fixture gaps, now closed. It also found
that SSE arithmetic was modelled as writing the flags, now fixed.

Gate (7 trials, cpu 6), ratio to filcc -O2, time (instructions), with the
trials' range of time ratios:

| Workload | `O` (3a) | `O-operands` (3b) | overlap |
| --- | --- | --- | --- |
| zlib -6 | 3.18 (5.62) 3.12..3.26 | 2.96 (4.64) 2.93..2.99 | no |
| zlib -d | 2.52 (4.22) 2.45..2.56 | 2.47 (3.84) 2.36..2.48 | yes |
| bzip2 -9 | 2.63 (3.61) 2.62..2.64 | 2.43 (3.02) 2.43..2.44 | no |
| bzip2 -d | 4.08 (4.20) 4.07..4.09 | 4.16 (3.67) 4.15..4.17 | no, slower |
| lz4 -1 | 3.37 (22.69) | 3.25 (22.03) | yes |
| lz4 -9 | 5.49 (5.87) | 5.43 (5.55) | yes |
| lz4 -d | 5.47 (17.46) | 5.34 (16.88) | yes |
| lua int | 3.43 (3.24) | 3.42 (3.04) | yes |
| lua tab | 3.25 (3.14) | 3.23 (2.96) | yes |
| lua str | 1.67 (1.92) | 1.65 (1.80) | yes |
| sqlite | 2.41 (2.47) 2.40..2.45 | 2.27 (2.26) 2.26..2.28 | no |
| geomean | 3.22 (4.92) | 3.14 (4.49) | |

3b removes 9% of the dynamic instructions (geomean), up to 17% (zlib -6,
bzip2 -9), but only 2.5% of the time: the copies it deletes were cheap
(move elimination at rename), and what remains is dominated by the
stack-slot pointer traffic 3b leaves alone. bzip2 -d is 2% slower with
13% fewer instructions. One limitation is in the contract: a call uses
every scratch register, so a dead copy into `rcx`, `r8` or `r9` before a
call survives. Knowing the call's argument registers would need the
emitter to state them, which is a contract change.

Compile time as first landed: `lvm.i` 3.65 s → 4.71 s (+29%),
`sqlite3.c` 122.1 s → 141.7 s user (+16%). Peak memory for `sqlite3.c`
is unchanged at 5.58 GB. The checker is about a quarter of the backend's
time and the rewrite a fifth.

Most of the checker's cost was choicepoints, not work. `put_slot/4` had
clauses for both `r/16` and `x/8` under each index, and `operand_write/5`
chose its role with a disjunction, so each paired line left a choicepoint
behind. A function's walk kept them all, and with them every state it had
built. The checker took 0.66 s on all of `lvm.i`'s functions alone but
1.2 s inside the compiler, with the module live, which points at garbage
collection over the retained states. Splitting `put_xslot/4` off, writing the
roles as clauses, and reading registers by width through clause indexing
make the walk deterministic. An identical line also reuses A's effects
rather than auditing B's again, and the rewrite skips forwarding when
nothing is held. The output is byte-identical (snapshot, all modes).
Backend time on `lvm.i` (CPU s, SWI):

| | function | operands, before | operands, after |
| --- | --- | --- | --- |
| backend | 1.45 | 3.04 | 2.11 |
| `check_operands/3` | | 1.20 | 0.21 |
| rewrite | | 0.33 | 0.25 |

`sqlite3.c` with `-O` (user time, after the C thread's frontend work):
function 60.0 s, operands 72.2 s (+20%, was +46%: 72.8 s → 106.1 s
measured before it). Peak RSS is 2.93 GB in both modes.

bzip2 -d is slower with fewer instructions because of code layout, not
because of what 3b emits. `BZ2_decompress` is one function of about 40k
lines, and its loops' alignment decides how often the op cache misses.
In function mode alone, padding the function's start with `.skip N`
moves its cycles between 1.81G and 2.07G, tracking
`de_src_op_disp.decoder` (micro-ops from the legacy decoder). With 3b's
passes added one by one, cycles go 1.75G (function), 1.94G (forwarding),
1.98G (+ dead moves) and 1.83G (+ retargeting): each changes the layout.
With `.p2align 5` at the 123 targets of backward jumps (the loop heads),
function mode runs 1.81G and operands 1.76G, and both stay put under
the same padding. The gate measures layout luck in one large function
here. Aligning loop heads would be a small emitter change.

Measured on the whole gate at [`3d3d251`](https://github.com/mbrock/filnix/commit/3d3d25182318)
(cells default), with `.p2align 4` before every backward-jump target in
every translation unit against the same build without it, 9 trials:
geomean 2.97 (4.57) without it and 2.97 (4.58) with it. No workload's
ranges separate. zlib `-d` 2.06..2.10 against 2.02..2.06 touch; bzip2
`-d` 3.62..3.65 against 3.59..3.66 overlap; lz4 `-9` moves the other way
(4.06 to 4.11). It adds about 0.2% instructions as padding. Not adopted:
it only moves the layout noise.

A fresh gate run at [`9bcbb67`](https://github.com/mbrock/filnix/commit/9bcbb67ec04d)
(7 trials, cpu 6, same compiler output; the binaries were relinked) bears
this out. bzip2 -d is now 3.71 (3.67) in operands mode against 4.17
(4.20) for `O`, where it was 4.16 against 4.08:

| Workload | `O` (3a) | `O-operands` (3b) |
| --- | --- | --- |
| zlib -6 | 3.18 (5.62) 3.14..3.21 | 2.98 (4.64) 2.95..3.01 |
| zlib -d | 2.50 (4.22) 2.42..2.53 | 2.47 (3.84) 2.39..2.51 |
| bzip2 -9 | 2.61 (3.61) 2.60..2.62 | 2.41 (3.02) 2.41..2.42 |
| bzip2 -d | 4.17 (4.20) 4.14..4.17 | 3.71 (3.67) 3.69..3.75 |
| lz4 -1 | 3.40 (23.11) | 3.27 (22.43) |
| lz4 -9 | 5.67 (5.87) | 5.50 (5.55) |
| lz4 -d | 5.40 (17.48) | 5.28 (16.88) |
| lua int | 3.58 (3.24) 3.52..3.62 | 3.60 (3.04) 3.53..3.64 |
| lua tab | 3.50 (3.14) | 3.48 (2.96) |
| lua str | 1.67 (1.92) | 1.64 (1.79) |
| sqlite | 2.40 (2.47) 2.39..2.41 | 2.27 (2.26) 2.26..2.27 |
| geomean | 3.27 (4.92) | 3.14 (4.49) |

No workload is slower outside the trials' range (lua int overlaps), and
the compile cost is now +20% on `sqlite3.c`. Proposed: make
`--registers=operands` the `-O` default, keeping `function`, `stack` and
`local` selectable.

### 4. Inlining small functions

Inline calls to small non-recursive functions before promotion, so the
callee's code is pizlonated and checked in place like any other code.
Exclude setjmp, VLAs and `alloca`, variadics and functions with local
storage. Expected: about 20% of lz4 `-9`, 5–10% of `lua str`, small
elsewhere. Cost: medium (renaming, source contexts, size limits). It is
an unchecked-IR transformation before pizlonation; validation is the
middle end's run-by-run refinement (`-O` difftest) and the gates. It
changes panic origins and stack traces (the inlined access reports the
caller's frame), an observation change to state and review with it.

#### 4. Contract (approved; implemented as `--inline=small`, the `-O` default)

**What inlining buys, measured.** filcc's own `-O2` against
`-O2 -fno-inline`, user instructions: lz4 `-9` 2.84G / 5.19G, lz4 `-1`
0.15G / 0.37G, Lua int 1.18G / 1.91G, tab 0.96G / 1.45G, str 3.51G /
3.99G, bzip2 `-9` 4.67G / 4.76G, zlib `-6` 1.96G / 1.96G. Checks are
not where it pays. On bzip2 `-9`, filcc without inlining runs 299M
checks, against 230M with it and nanofil's 539M. Its per-function
counts line up with nanofil's:

| bzip2 `-9` function | filcc `-fno-inline` | nanofil `-O` |
| --- | ---: | ---: |
| `copy_input_until_stop` | 35M | 129M |
| `mainGtU` | 84M | 85M |
| `mainQSort3` | 45M | 77M |
| `mainSort` | 42M | 64M |
| `sendMTFValues` | 36M | 62M |
| `generateMTFValues` | 29M | 46M |

So item 6c's hypothesis was mostly wrong: the check gap is inside
functions, chiefly reloaded fields such as `s->strm->avail_in` (load
reuse across pointer loads). Inlining's gain is call overhead.

A prototype (`/tmp`, not committed) inlined static, non-variadic,
non-setjmp leaf callees of at most 120 pre-promotion instructions into
callers of at most 2000, two rounds, hoisting direct-only allocations
as below. Gate, 5 trials, ratio to filcc, time (instructions), `-O`
against the prototype: lz4 `-9` 4.10 (4.71) / 3.20 (3.83), lz4 `-1`
2.42 (13.17) / 2.11 (9.67), lz4 `-d` 3.20 (8.40) / 2.92 (6.74), Lua str
1.59 (1.71) / 1.56 (1.66), SQLite 2.08 (2.07) / 2.21 (2.11), the rest
within 0.04; geomean 2.45 (3.63) / 2.36 (3.39). lz4 `-9`'s checks went
from 157M to 189M (filcc 111M) while its instructions fell from 13.2G
to 10.0G. Without the caller cap, SQLite was 2.62: `sqlite3VdbeExec`'s
frame grew from 0x1510 to 0x1c10 bytes and its hot loop spread over
more slots. Lua int and tab do not change, because their hot helpers
(`luaH_getint`, ...) are extern. sqlite3.c at `-O`: 1:44 and 2.27 GB
without, 1:57 and 2.30 GB with.

**Where.** A middle-end pass `inline`, first in `o1`, on unchecked IR
before promotion. Everything after it, pizlonation, checked-IR
validation, check reuse, emission and the register checkers, sees
ordinary code; no checked-IR contract changes. `--inline=none|small`
and `NANOFIL_INLINE` select it; `none` is the reference path, and
without `-O` it is off. nanofil-cc maps `-fno-inline` and `-O0` to
`none`. The snapshot pins the mode.

**Callee eligibility.**

- Defined in the module with `local` linkage. Extern callees are
  excluded: a shared library's exported definition can be interposed
  at load time. This loses Lua's `luaH_*`; a later round can admit
  extern callees in executables (`-fno-semantic-interposition`, as clang
  does by default for non-PIC code).
- No `va_args` instruction: its argument snapshot belongs to its own
  entry. This also excludes generic-only fixed callees (byval or
  float-pair structs, x87 returns, more than 16 words), which use the
  same snapshot (*review*).
- At least one reachable `ret`, and strict SSA (`strict_ssa/3`): a join
  phi with no predecessors is invalid, and a non-strict callee would
  cost the whole caller its promotion (*review*).
- `noinline` is not kept by the frontend (`func/5` has no attribute
  field), so it is ignored, unlike filcc; honouring it is an IR change
  for the orchestrator to agree first (*review*).
- No `setjmp` or other returns-twice call (`setjmp_func/1`). A call to
  `longjmp` is an ordinary call and is fine.
- No tuple return (`rets`), no dynamic-size `alloc` (VLA, `alloca`), no
  allocation over 256 bytes.
- No recursion: callees are taken bottom-up from the module call graph
  restricted to defined functions; a function in a cycle, a self-call
  included, is never inlined. At most two rounds (depth 2).
- Size: at most 120 unchecked instructions (jumps counted). Indirect
  calls never inline: the callee is unknown.

**Caller eligibility.** Not a setjmp function: it keeps reference
selection, and inlined temporaries would be live across returns-twice.
Not in a call-graph cycle: inlining into a recursive caller grows every
recursive frame, so stack overflow would come at a smaller depth
(*review*). At most 2000 instructions, and growing by at most half its
size or 120 instructions, whichever is more (*amended*: exactly 1.5×
would forbid inlining into any caller under 240 instructions). Both
caps are on the caller's size before the first round (*amended*: per
round, the second round would grant another half). A variadic caller
is fine. Both amendments were accepted with the implementation.

**Transformation.** Split the calling block at the call. Copy the
arguments into renamed parameters, rename every temporary and label of
the callee with a fresh prefix, place its blocks right after the
calling block, turn each `ret(V)` into a jump to a join block whose phi
takes V, and move the original jump to the join block, renaming the
calling block to the join block in its successors' phis. Labels and
temporaries are fresh against both functions' names (as
`pizlonate:fresh_name`), not a fixed prefix, which can collide in IR
text (*review*). Source contexts follow: the callee's origin IDs, temps
and labels are renamed into the caller's records, `inst(L, I)` sites are
re-indexed after the split, and `site(jump(L))` moves to the join block;
the prototype dropped them, which opt.pl does not allow. Block order
keeps every callee loop's back edge an edge to an earlier block, so
pizlonation still polls every cycle; edges into and out of the inlined
body are forward and not polled, as a call is not.

**Allocations** (revised after review). The prototype hoisted a
callee's entry allocations to the caller's entry and reset them with
stores at the original point. Review showed that this is unsound and
counterproductive, reproduced under the interpreter:

- An integer store keeps the word's capability (abi-findings.md), and
  any 8-aligned word of a 16-aligned object can hold a pointer, padding
  included. `int b; *(char **)&b = p;` read back on a second call trapped
  `null_capability` without `-O` and returned 0 with the prototype.
- Its direct-only test ignored phis and jumps, so it hoisted an escaping
  `return &x`: two calls returned the same object (`ret 1`, not 0).
- The 8-byte null stores gave slots two widths, which promotion rejects,
  so `long` and `double` locals stopped promoting. That probably explains
  lz4 `-9`'s checks rising from 157M to 189M (not verified).

The contract therefore does not hoist. Instead promotion learns to take
a constant-size allocation in any block, not only the entry, whose
escape class (`escape:alloc_classes/2`, which sees phi, jump and call
uses) is `local` and whose slots pass `slots_ok`: the alloc instruction
counts as a store of 0 to every slot, and its block joins the
definition blocks for phi placement. Under strict SSA every access goes
through the latest execution's address, so this is exact on its own,
and `passes([inline])` without promote stays correct (each allocation
stays a fresh heap object per execution). A callee is inlined only if
each of its entry allocations either promotes that way or escapes; an
escaping one is a heap object inlined or not, while a non-escaping one
that could not promote would turn a local object into a per-call heap
allocation. Allocations keep their order relative to the caller's own,
so the 4096-byte local-storage budget is not taken first by inlined
objects. Promotion is shared code, so this part is its own commit with
its own refinement tests, before inlining. **Landed:** promote.pl now takes a constant-size
local alloc in any block (unit `promote_nonentry_allocs`: a fresh 0 per
pass of a loop, a pointer from an earlier pass trapping as null in a
promoted and in a too-small, unpromoted object, and an address merged
in a phi staying a distinct heap object per pass). No C input changes,
since the frontend puts every local in the entry block; the snapshot
differs only in two IR fixtures' `-O` outputs.

**Function identity.** The callee's function object, getter, generic
entry and alias are still emitted unchanged, so its address,
comparisons of function pointers and indirect calls are unaffected.
Dropping static functions left unreferenced is out of scope.

**Observation changes**, the review point:

1. *Check failures in inlined code.* Today nanofil reports the
   function containing the access: "semantic origin: get; check
   scheduled at: get / outer / main". filcc `-O2` without `-g` reports
   only the function the code ended up in ("semantic origin: main;
   check scheduled at: main"); with `-g` it lists "get (inlined) /
   outer (inlined) / main" from `filc_inline_frame` nodes
   (`num_lowers_ish == UINT_MAX`, filc_runtime.h:459-563), measured
   with a small test. Proposal (A): report as filcc `-O2` without `-g`
   does, the caller's frame only. (B), follow-up: emit inline-frame
   check origins from provenance, so nanofil reports what filcc `-g`
   does, without file and line. Review confirmed the layout and found
   what (B) costs: chains per inline path ending at both the `c` and
   `n` function origins (the pass keys them by `CanCatch`); check
   origins and fail blocks per (path, kind); per-path origin stores
   before calls and polls, getter origins and `unreachable` origins;
   and an inline path per instruction surviving every later pass.
   The collector reads `num_lowers` through the chain, so a malformed
   one is a GC crash, not a wrong message. Driving it from provenance
   would let metadata decide panic text, so it needs an IR path marker,
   a grammar change. (A) is described as "as filcc does for the calls
   it inlines", which is where both compilers agree.
2. *Traces through calls from inlined code* lose the inlined frame, as
   with filcc without `-g`: panics in a callee or in the runtime
   (getters, allocation), and `zstack_scan`, which returns the frames to
   user code (*review*).
3. *Frames*: recursive functions are neither inlined nor inlined into,
   so recursion depth before stack overflow is unchanged.
4. *No trap moves or changes kind.* Every access keeps its check
   (pizlonation runs after), and every block order keeps a poll on
   every cycle, since pizlonation polls by block index. Each allocation
   stays fresh at each execution.

**Validation.**

- Unit tests for each exclusion: extern, variadic, setjmp in callee and
  caller, tuple return, VLA, recursion (self and mutual), size caps,
  indirect calls.
- `-O` difftest refinement on everything it already runs, plus a
  fixture for each hazard:
  - a callee called in a loop that reads its local before writing it;
  - an object with alignment under 8 holding a pointer, read back on a
    later call, and an access in heap padding (the review's
    reproduction);
  - a returned local, also through a phi (`c ? &x : &y`), `if (&x)` and
    `ptoi`; called in a loop, comparing the two pointers in the program
    (`refines/2` keys pointers by offset);
  - `long`, `double` and struct-field locals still promoting after
    inlining (count allocations and local objects);
  - a generic-only (byval) callee, a callee with no `ret`, label and
    temporary collisions in IR text;
  - a phi successor of the calling block; void and valued returns; a
    callee with a loop;
  - both sides of the 120, 2000 and growth caps; a recursive caller;
    `passes([inline])` alone;
  - an inlined out-of-bounds access, its function lines compared with
    filcc `-O2`'s in a panic-text harness (progtest reduces every
    panic to "trap").
- Native: progtests and run-c under `FUGC_SCRIBBLE=1 FUGC_VERIFY=1`.
- Plants: no phi rename, admitting an escaping allocation to
  non-entry promotion, promoting without the alloc's zero, admitting
  recursion or setjmp callers, no growth cap, fixed-prefix names. Each
  must be caught.
- **Review.** Oracle reviewed this contract and the prototype: block
  placement, polls, function identity, GC roots and frame sizes, and
  (A) as the origin policy hold. Its two blockers, the store reset and
  the escape test, replaced the allocation design above; its other
  findings are marked *review*.
- Snapshot limited to `-O` outputs, the gate (no workload slower beyond
  its trial range, SQLite included), the ten checks, and sqlite3.c's
  `-O` compile within 25% of its time and memory.

#### 4: result (`--inline=small`, the `-O` default)

`src/inline.pl` is the pass, first in `o1(small)` (opt.pl);
`--inline=none|small` and `NANOFIL_INLINE` select it (main.pl), and
without `-O` it is off. nanofil-cc passes `--inline=none` for
`-fno-inline` and `-O0`. It is the `-O` default; `--inline=none` keeps
the uninlined path, which the bench's `O-noinline` mode and the Nix
check's `-O inline=none` difftests, ABI+GC run-c and progtests (GC
stress) run. The snapshot pins `--inline=none` in its four existing `-O`
modes and adds `I.`, frame cells with `--inline=small`.

Departures from the contract, none of them a safety rule (the first
two are now in the contract's caller rule):

- *Growth cap*: a caller may grow by half its size **or by 120
  instructions, whichever is more**. Exactly 1.5× forbids inlining
  anything into a caller under 240 instructions (wrappers, most
  `static` helpers' callers), where frame growth is negligible.
- Both caller caps, 2000 and the growth, are on the caller's size
  **before the first round**. A first version measured them per round,
  so round 2 granted another half; `inline_small` caught it (`k300`).
- In plain mode every callee alloc must promote: an unpromoted plain
  stack alloc would live until the caller returns.
- A callee label can be the join's base name: the join takes the first
  of `join`, `join_`, ... that no callee name and no caller name uses.
- Splits and callee records are collected while the blocks are walked
  and applied to the caller's records in one pass: rewriting the record
  list per inlined call was quadratic on SQLite's largest functions.
- difftest gives the inlined module twice the original's fuel: each
  inlined call adds a join block.
- `va_args` alone excludes a variadic callee (`variadic_func/1` is the
  same test).

**Panic origins** (decision (A)). Under `--inline=small` a check that
fails in inlined code reports the function the code ended up in, as
filcc `-O2` without `-g` does. Measured on an out-of-bounds read in
`get`, called from `sum`, called from `main`, all static but `main`:

| build | semantic origin | check scheduled at |
| --- | --- | --- |
| filcc `-O2` | `main` | `main` |
| nanofil `-O --inline=none` | `get` | `get`, `sum`, `main` |
| nanofil `-O --inline=small` | `main` | `main` |

The rest of the safety message (the pointer, "expected 4 bytes") is
the same. (B), inline frames as filcc `-g` reports them, stays a
follow-up that needs an IR path marker, a grammar change. progtest
reduces every panic to "trap", so this comparison is recorded here
rather than kept as a test.

**Tests.** Unit `inline_small`: eligible calls inline (a loop body
with a phi successor, a fresh zero per call in a loop, a returned local
through a phi and `ptoi`, depth 2, a name collision with the round's
prefix that the renamed body would redefine, a callee label `join`);
each exclusion keeps its call and leaves `users` unchanged (recursive,
variadic, extern, 300-byte and dynamic allocs, setjmp callee and
caller, no `ret`, recursive caller); both sides of the 120, 2000 and
growth caps; every run keeps its outcome under `passes([inline])` and
`o1(small)`. Unit `inline_contexts`: the exact sites after two inlined
calls in one block. `tests/c/inline.c`: static callees in loops with
`long`, `double` and struct locals, a returned local's address, void
returns and loops; a byval callee and a union local only local storage
takes stay calls. Plants, each caught: no phi rename, no zero for a
promoted alloc, admitting a recursive caller, a non-leaf callee, a
setjmp caller or callee, `va_args`, dynamic allocs; no growth cap,
per-round growth, each cap one higher; fixed-prefix names; no reapplied
split, a wrong shift. Two plants first survived and tightened the test:
dropping the leaf rule (the inlined recursive body still held one call,
hence the `users` equality), and fixed prefixes (the IR allows a
redefinition, so the collision now clobbers a value read after the
call).

**Gate** (5 trials, ratio to filcc, time (instructions); the `O`
binaries are 812a745's, whose C outputs the snapshot shows unchanged):

| workload | `-O` | `-O --inline=small` |
| --- | --- | --- |
| zlib -6 | 2.57 (4.21) | 2.60 (4.21) |
| zlib -d | 2.02 (3.38) | 2.04 (3.38) |
| bzip2 -9 | 2.07 (2.66) | 2.06 (2.66) |
| bzip2 -d | 3.62 (3.40) | 3.75 (3.40) |
| lz4 -1 | 2.42 (12.92) | 2.25 (10.71) |
| lz4 -9 | 4.07 (4.71) | 2.91 (3.71) |
| lz4 -d | 3.08 (8.32) | 2.88 (7.24) |
| lua int | 2.25 (2.49) | 2.25 (2.49) |
| lua tab | 2.09 (2.40) | 2.08 (2.40) |
| lua str | 1.58 (1.71) | 1.53 (1.64) |
| sqlite | 2.07 (2.07) | 2.07 (2.04) |
| geomean | 2.44 (3.62) | 2.34 (3.42) |

SQLite is unchanged (2.07..2.11 against 2.06..2.07): measuring the caps
on the pre-inlining size is what fixed the prototype's 2.08 → 2.21.
lz4 `-9` gains more than the prototype did (4.10 → 3.20 there). bzip2
`-d` is 4% slower over 11 trials (3.61 against 3.76) with the same
4.85G instructions. Its hot functions (`BZ2_decompress`,
`unRLE_obuf_to_output_*`) are the same size in both binaries, and only
compress-side functions and `main` grew. Legacy-decoder micro-ops rise
from 0.75–0.76G to 0.79G: this is the layout sensitivity measured under
3b, not inlined code. zlib's +1% is within its range.

**sqlite3.c `-O` compile**, under the 4 GB stack limit its builds use
(`NANOFIL_STACK_LIMIT`): `--inline=none` 90.6 s user, 1:37 wall,
1.46 GB peak RSS; `--inline=small` 105.0 s (+16%), 1:52, 1.46 GB.
Under SWI's default 1 GB limit both also finish, at 2.28 and 2.27 GB.
The
pass itself takes about 5 s; the rest is the 18% more blocks (66k to
78k) that later passes and the backend handle. Reaching that took three
changes to a first version that was quadratic and overflowed SWI's
default 1 GB limit with 200 MB live: per-call rewriting of the caller's
records (now one pass), linear ordsets for the module's 3,000 names,
the caller's names and the cycle search (now assocs; 17 s to 4.4 s
under the profiler), and the first round's garbage, which SWI's limit
counts as allocated (collected between rounds, as main.pl does between
stages; peak RSS was 2.14 GB without it).


**Default.** It became the `-O` default once the conditions held:
SQLite within its range, the compile within 25%, every other workload
faster or unchanged in instructions (bzip2 `-d`'s time is layout).

Not inlined yet, measured: `escape.pl` classes a `d` load as escaping,
so `double` and struct-with-`double` locals stay heap objects with or
without inlining (`mix` in `tests/c/inline.c` keeps three); that is a
promotion limit, not an inlining one. Lua's hot helpers are extern.

### 5. Pointer frame traffic — needs review

The original idea: keep `p` addresses, and then lowers, in registers
between safepoints. It is a **safety decision**: a lower held only in a
register is invisible to the collector. The proposed rule was that every
`call` is a safepoint, with no exemptions (polls, `filc_allocate`,
ensure-aux and the store-barrier slow path included: an exited thread's
frames are scanned, and a filcc callee may spill a callee-saved register
to the unscanned native stack), and that at each one every live
pointer's lower is in its `lowers[]` entry. Measurements after 3b change
the plan.

#### Where the frame traffic is now

Cachegrind on `-O --registers=operands` builds assembled with `-g`, each
`(%rbp)` access attributed through the emitter's frame layout (slot keys
per offset: `lower(…)` entries, `storage(pointer,…)` and pointer phi
shadows, scalar homes left in the frame). Share of all instructions:

| Workload | total | lowers ld | lowers st | addresses ld | addresses st | scalars ld+st | redundant loads in a region |
| --- | --: | --: | --: | --: | --: | --: | --: |
| zlib -6 | 9.11G | 8.4% | 6.2% | 7.4% | 4.9% | 6.8% | 10.3% (12.9%) |
| zlib -d | 0.75G | 8.0% | 6.3% | 7.1% | 4.9% | 19.2% | 14.6% |
| bzip2 -9 | 14.13G | 7.9% | 4.5% | 7.8% | 4.2% | 3.8% | 8.9% (13.1%) |
| bzip2 -d | 5.24G | 7.2% | 5.0% | 6.3% | 4.1% | 23.3% | 13.2% (15.9%) |
| lz4 -9 | 15.76G | 3.7% | 4.2% | 4.0% | 2.6% | 23.2% | 9.7% (9.9%) |
| lua int | 3.59G | 7.2% | 5.2% | 5.7% | 3.7% | 23.9% | 16.0% (17.9%) |
| lua tab | 2.90G | 7.4% | 5.4% | 5.9% | 3.9% | 22.8% | 16.4% |
| lua str | 5.39G | 5.1% | 6.0% | 5.0% | 3.5% | 1.8% | 5.3% |

"Redundant loads in a region" is an upper bound: loads of a frame word
already loaded or stored earlier in the same region (straight-line code
between labels, jumps and calls), whatever its class. In brackets, the
same if the jumps to check-fail blocks did not end a region.

Three findings:

- **Register pressure, not pointer class, is the limit.** Adding pointer
  address slots to 3a's candidates (scratch experiment; all outputs equal)
  *adds* instructions: zlib -6 −2.6%, bzip2 -9 +1.4%, bzip2 -d +3.5%,
  lz4 -9 +0.3%, lua int +0.3%. With seven allocatable registers, pointer
  homes displace scalar homes. A pointer needs two registers (address
  and lower). `luaV_execute` maps 211 of its 305 homes and
  `BZ2_decompress` 277 of 603; the scalar homes left in the frame are
  their 23–24%.
- **One excluded function is 23% of lz4 -9.** 3a maps none of
  `LZ4HC_InsertAndGetWiderMatch`'s 139 homes: the preflight rejects any
  function with an indexed frame operand, and the function computes
  `lea D(%rbp,%rax)` into local storage. Scalar homes left in the frame
  cost 3.58G of lz4 -9's 15.76G there. Item 3c below.
- **A tenth or more of all instructions reload a frame word in the same
  region.** Region-local forwarding of frame words needs no register
  across a call, so it adds no register pressure and no root decision.

So item 5 becomes two steps. 5a forwards frame words within regions,
which keeps `lowers[]` exactly as the reference has it at every boundary.
5b, pointers in registers across calls, waits until more registers are
free (live-range splitting or regional use of the scratch registers),
because today it loses.

#### 3c. Indexed frame operands

The only indexed `rbp` operands come from `local_check`
(`filc_amd64.pl`): `lea (8-Aux)(%rbp,%rax),%rdx` and
`lea -Payload(%rbp,%rax),%rax` after the range check, where `%rax`
holds the access's constant offset `Off`. The first proposal (accept an
indexed `lea` whose displacement misses every mapped home and save slot)
bounds nothing: the address is `rbp+D+X` for any X. Oracle's review
found that, and a simpler fix with no new trust. When `Off` is in range
and aligned, the emitter emits `lea (-Payload+Off)(%rbp)` and
`lea (8-Aux+Off)(%rbp)` after the same check (otherwise the success path
is unreachable and the indexed form stays). 3a's existing rule for a
non-indexed `lea` then sees the exact address, and the checker does not
change. Expected: most of lz4 -9's 23% in `LZ4HC_InsertAndGetWiderMatch`.
Cost: small, in the shared `filc_amd64.pl`; the snapshot changes where
locals are accessed. Checks and trap behaviour are unchanged.

#### 5a. Frame words: forwarding loads first

Oracle reviewed the contract below before implementation and found two
blockers in it. (1) The prologue's `lea -FrameBase(%rbp)`, published to
`thread->top_frame`, is a `lea` of a cell, so every function would fall
back. (2) Step 3 is false for the header words. `signal_pizlonator` tests
the stack limit before deferring a signal and, near it, panics with
`filc_thread_dump_stack`, which walks `parent` and dereferences
`origin` at an arbitrary instruction (filc_runtime.c:1795-1812,
2449-2452, 7015-7031). A B that used either word as scratch could make
the panic print from a B-chosen address. The rest of step 3 holds at the
pin: other threads scan this one's frames only while it is not entered
(soft handshakes and stop-the-world wait for that), nanofil code always
runs entered and exits only inside runtime calls, other signals are
deferred to pollchecks, and synchronous faults kill the process without
reading the frame.

So the first step is the smaller **5a-loads**. Cell stores stay paired
lines as in 3b (same order, equal values); only cell loads become moves,
which may disappear or be replaced by a register holding the cell's
symbolic value. Frame memory is then identical in A and B at every
instruction: no observer argument (step 3) is needed, nor region-end
comparison of cells. The only trust is 3a's: nothing but nanofil's own
`rbp`-relative operands reaches a cell within a region (the published
header pointer and `rsp`-relative red zone and argument areas
included). It targets exactly the measured "redundant loads" column.
Cells are listed by key class (`lower(…)`, `storage(scalar|pointer,…)`,
phi shadows, `thread`, `aux`, the `retbuf` pointer slot), never
`parent`/`origin`, locals, wide or save slots, and the checker verifies
they are 8-aligned and disjoint from each other, from locals, wide
slots, save slots and mapped homes. A cell's state is reset to the
shared start value at every region start; a paired 4-byte store writes
the low half and keeps each stream's high half; a non-GPR or odd-width
access of a cell makes the function keep cells as plain memory, and the
implementation reports how often. Fixtures: Oracle's list, plus the
ones below that apply to loads.

Dropping stores (the full contract below) is a second step, after
5a-loads is measured, with the header words excluded and step 3
reworded to name the stack-overflow panic as the one in-region reader.

#### 5a-loads: result

`--registers=cells` (opt-in; bench mode `O-cells`) is operands mode with
frame cells. The emitter lists the cells (`regs_mode/3` in
`filc_amd64.pl`: lowers[], the scalar and pointer pools, phi shadows,
thread, aux, retbuf and stack-aux roots) and the other frame ranges;
`check_operands/4` keeps stores paired and treats whole 32- and 64-bit
cell loads as moves of the cell's value, reset at every boundary. The
rewrite forwards a load to the register that still holds the cell
(`cell_forward/4`), then 3b's passes propagate the copy and delete it
where dead. 13 `cell_case` fixtures; each of 9 planted checker bugs
fails one. Static frame loads drop 16–35% on `lvm.i`, `decompress.i`,
`deflate.i` and `lz4hc.i`; the backend is 2–4% slower than operands
mode (a first version scanned the body per cell for `lea`s and was
+90% on `decompress.i`).

Gate after 3c (7 trials, cpu 6), ratio to filcc -O2, time (instructions):

| Workload | `O` | `O-cells` |
| --- | --- | --- |
| zlib -6 | 2.92 (4.61) 2.90..2.95 | 2.60 (4.36) 2.58..2.62 |
| zlib -d | 2.14 (3.61) 2.07..2.18 | 2.07 (3.48) 1.95..2.09 |
| bzip2 -9 | 2.43 (3.03) 2.42..2.43 | 2.14 (2.81) 2.13..2.15 |
| bzip2 -d | 4.12 (3.67) 4.11..4.13 | 3.69 (3.49) 3.67..3.70 |
| lz4 -1 | 3.42 (22.07) | 3.44 (21.97) |
| lz4 -9 | 4.32 (5.01) | 4.04 (4.90) 4.02..4.95 |
| lz4 -d | 5.23 (16.86) | 5.25 (16.80) |
| lua int | 3.62 (3.04) 3.51..3.88 | 3.46 (2.94) 3.33..3.46 |
| lua tab | 3.48 (2.96) 3.35..3.48 | 3.25 (2.83) 3.15..3.29 |
| lua str | 1.61 (1.79) | 1.57 (1.74) |
| sqlite | 2.28 (2.26) 2.27..2.30 | 2.14 (2.17) 2.14..2.16 |
| geomean | 3.06 (4.42) | 2.89 (4.26) |

Time improves more than instructions (−5.6% against −3.6%): the loads
removed were store-to-load forwards on the critical path. lz4 -1 and
-d are runtime-dominated (small `memcpy`, item 7) and unchanged. The
3c column here is `O` against the previous gate's `O-operands`: lz4 -9
5.50 (5.55) → 4.32 (5.01), zlib -d 2.47 → 2.14.

#### 5a, full: frame words in the region checker (dropped)

**Dropped, by decision of the orchestrating thread (October 2026), on the
measurement below. Do not reopen without a new measurement.**

**Measured ceiling, before writing the corrected contract: too small to
pursue.** Regions end at every label, jump and call (`boundary_line/2`
in `amd64_regs_check.pl`). With every cell compared at each boundary,
a cell store can be dropped only if a later store to the same cell in
the same straight-line stretch overwrites it first. In the cells-default
`-O` output at [`3d3d251`](https://github.com/mbrock/filnix/commit/3d3d25182318),
those stores are:

| Program | Share of `rbp` stores | Share of static instructions |
| --- | --- | --- |
| zlib | 2.8% | 0.30% |
| bzip2 | 3.8% | 0.50% |
| lz4 | 3.3% | 0.36% |
| Lua | 7.3% | 0.74% |

Repeated `origin` stores were the other target; they are excluded now.

Stores of cells that the function never reads again are 0.9–2.3% of
static instructions. That figure includes `lowers[]` roots, which must
stay. Dropping the rest would need cell liveness across boundaries, a
different contract in which the collector observes only `lowers[]` and
the stack-overflow panic only the header. Neither is proposed. The text
below is kept as the record of the first review; implementing it as
written is blocked by the two findings above 5a-loads.


*Contract written before the implementation, for review.*

A **cell** is an 8-byte frame word at an `rbp` displacement D listed by
the emitter: every plain slot of `layout/4` (scalar homes 3a left in the
frame, pointer address slots, phi shadows), every `lowers[]` entry, the
filc_frame's `parent` and `origin` words, and the thread and aux slots.
Not cells: local storage (payload and aux), wide slots, callee-save
slots, return buffers, and anything in a setjmp function (excluded, as
in 3a). The metadata gives the cells, and the checker verifies:

- D is 8-aligned, cells are disjoint, and no cell overlaps a save slot or
  a mapped home.
- Every `rbp`-relative operand that overlaps a cell is a whole access
  of that cell: `mem(D,rbp)` in a `mov` of 4 or 8 bytes, or in a paired
  line as an 8- or 4-byte source or destination at exactly D. Anything
  else overlapping a cell (a byte or word access, an indexed operand
  reaching it by its displacement, a `lea` of it) makes the function
  keep B = A for cells, that is, cells stay paired memory as in 3b.

**State.** Each stream's symbolic state gains a value per cell, two
32-bit halves like a general register. At every region start every
cell is `in(cell(D),H,shared)` in both streams. Cells are not dead or
live: all of them are compared at every boundary.

**Lines.** A *cell move* is a move (3b's definition) with a cell as
source or destination: `movq D(%rbp),%R` copies both halves into R,
`movl D(%rbp),%R` copies the low half and zeroes R's high half,
`movq %R,D(%rbp)` and `movq $I,D(%rbp)` (I in imm32, sign-extended) set
both halves of the cell, and `movl %R,D(%rbp)` or `movl $I,D(%rbp)` sets
the low half and *keeps* the high half (a memory store does not
zero-extend). Cell moves execute in their own stream, like register
moves, and may appear, disappear or differ. A paired line with a cell
operand must have the same cell at that position in both streams; as a
source it compares the cell's value at the operand's width, as a
destination it writes `res` into the cell in both streams, with 3b's
rules for widths. Every other memory operand is paired as in 3b and
never addresses a cell (below).

**Region end.** In addition to 3b's comparisons, A and B agree on both
halves of every cell at every boundary.

**Why the boundaries suffice.** 3b's argument gives equal registers,
equal non-cell memory and identical boundaries. For cells:

1. At function entry the frame is the same memory in both streams. At
   every later region start, the previous boundary compared every cell,
   so the shared start values are true.
2. Within a region, only rbp-relative operands of nanofil's own code
   touch a cell. Every other access goes through a pointer: checked
   accesses stay inside the bounds of the object they check, and no
   object's bounds cover a cell (local storage is laid out beside the
   cells, with exact bounds); the unchecked accesses nanofil emits
   address the thread, aux arrays and object headers, never the
   frame. This is the assumption 3a makes for homes, now for every
   cell.
3. Nothing else observes the frame within a region. The collector
   reads `lowers[]` and the frame header when it scans this thread's
   stack: at its own safepoints, which are calls, or from another thread
   while this one is exited, which happens only inside a call. Signal
   handlers are deferred to pollchecks, which are calls. Check failures
   leave through a jump (a boundary) into a block that calls the fail
   function. `ud2` and the stack-overflow jump are boundaries. So
   between boundaries a cell's memory may differ between A and B, but
   at every point where anything else can see it, it is equal.
4. Because cells are compared at every boundary, B keeps every
   `lowers[]` store A makes before a call, in time for the call: the GC
   sees the same roots at every safepoint as with the reference. This
   is not root reduction. A stale or missing lower is caught at the
   next boundary, not trusted.

**What it allows.** Within a region, B may replace a cell load by a
register that holds the cell's value (forwarding), drop a store that a
later store in the region overwrites before any boundary, and drop a
store of the value the cell already holds (for example a repeated
`origin` store). Across a boundary, nothing changes.

**Liveness.** The rewrite needs free registers to hold forwarded cell
values: scratch families dead over the stretch, from 3b's shared
liveness. The checker needs no cell liveness, since it compares every
cell.

**Costs.** One state entry per cell, built lazily: a cell gets an entry
when a region first touches it, and a region end compares only the
cells either stream touched since the region started; the others hold
the shared start value in both. That keeps the checker linear in the
function and leaves peak memory at 3b's. Expected yield: the
"redundant loads in a region" column is the upper bound, 5–16% of
instructions; the rewrite gets the part for which a scratch register is
free, plus dropped repeated stores. Cost: medium (checker extension and
a forwarding pass in the rewrite).

**Fail-first fixtures**, one per rule: a forwarded load of a cell stored
in between by another register; a cell store dropped before a call, a
`jcc` and a label (one each, a `lowers[]` entry among them); a `movl`
store forwarded as if it zero-extended the cell; a load forwarded from a
register clobbered in between; a cell accessed at a byte width, by an
indexed operand reaching it and by a `lea` of it (each must fall back to
B = A for cells); a cell overlapping a save slot or a mapped home in the
metadata; two overlapping cells.

#### 5b. Pointers in registers across calls (deferred)

Only after more registers are free. It needs the safepoint rule above,
plus two checker obligations: each live lower's `lowers[]` entry
symbolically equals its register at each safepoint, and lower material
never enters a home that item 3 treats as scalar.

#### 5b-1. Contract (approved; implemented opt-in as `--registers=flow`): cells across `jcc`s and labels

**Why this form.** The profile at `04c7e7c` (Where we are now) puts
pointer payloads and lowers at 16–30% of `-O`'s instructions. The reach
is in their loads: 5a-loads forwards a frame word from a register only
within a region, and every label and `jcc` ends a region, so each block,
and each access after a check, reloads the pointer and lower it checks. Measured on the final `.s`
with a forward must-analysis per function (scratch, not kept;
cachegrind counts per line), the loads of pointer and lower frame words
whose value is still, on every path, in the register that last loaded or
stored it, with no call or poll since (labels and `jcc`s not killing):

| Workload | pointer and lower loads | in that register | of which into that same register | share of all instructions (same register / any) | if calls did not kill |
| --- | --: | --: | --: | --: | --: |
| zlib -6 | 1.00G | 0.75G | 0.67G | 8.3% / 9.3% | 0.89G |
| zlib -d | 0.09G | 0.08G | 0.07G | 11.3% / 12.3% | 0.09G |
| bzip2 -9 | 1.25G | 0.67G | 0.62G | 5.3% / 5.7% | 0.91G |
| bzip2 -d | 0.50G | 0.30G | 0.28G | 6.4% / 6.8% | 0.38G |
| lz4 -1 | 0.01G | 0.003G | 0.001G | 0.3% / 0.9% | 0.01G |
| lz4 -9 | 0.78G | 0.35G | 0.25G | 2.6% / 3.6% | 0.47G |
| lz4 -d | 0.03G | 0.010G | 0.008G | 1.5% / 1.9% | 0.03G |
| lua int | 0.44G | 0.31G | 0.30G | 10.4% / 10.8% | 0.41G |
| lua tab | 0.33G | 0.25G | 0.24G | 10.9% / 11.5% | 0.32G |
| lua str | 0.37G | 0.20G | 0.15G | 3.1% / 4.2% | 0.33G |
| sqlite | 2.29G | 1.36G | 1.12G | 5.1% / 6.2% | 1.86G |

A load into the register that already holds the value is deleted; one
into another register becomes a move that forward/3 then propagates.
That needs no register allocation: the value is already there. Pointer
*homes* (registers holding addresses instead of frame slots) need the
registers the scalar homes use; 3d measured that adding them loses
(register pressure), and the hot functions use every allocatable
register somewhere. Moving lower stores from definitions to safepoints
changes when the root set holds an object, which is the invariant
Oracle declined to add for phi shadows (option B, item 9). So the first
step keeps every store and every root and forwards loads across `jcc`s
and labels.

Oracle's review (below) found that the checker also resets B's state at
every `jcc` fallthrough, so label facts alone reach much less than the
table. Rerun with each mechanism alone, the same loads as a share of all
instructions:

| Workload | label facts only | `jcc` continuation only | both |
| --- | --: | --: | --: |
| zlib -6 | 0.8% | 1.7% | 9.3% |
| zlib -d | 1.1% | 1.1% | 12.3% |
| bzip2 -9 | 0.6% | 2.0% | 5.7% |
| bzip2 -d | 1.1% | 2.1% | 6.8% |
| lz4 -1 | 0.0% | 0.0% | 0.9% |
| lz4 -9 | 1.6% | 0.4% | 3.6% |
| lz4 -d | 0.4% | 0.0% | 1.9% |
| lua int | 0.5% | 1.5% | 10.8% |
| lua tab | 0.7% | 1.7% | 11.5% |
| lua str | 0.9% | 0.5% | 4.2% |
| sqlite | 0.6% | 0.9% | 6.2% |

They are not additive: a block loads its pointer and lower before its
checks, each check ends in `jcc`s to its fail block, and the next
block's reload follows the last of them. A label fact can only be
established after that `jcc`, and the continuation alone stops at the
label. So 5b-1 is both, and the table's "both" column is its upper
bound.

**Mode.** Opt-in `--registers=flow`: temps mode with both rules below.
It becomes the `-O` default only after a gate run where it wins time and
compile time stays within budget. `stack`, `local`, `function`,
`operands`, `cells` and `temps` keep their streams, checker paths and
snapshot outputs; the snapshot gets one new mode for `flow`.

**Rule 1: `jcc` continuation (changes 3b's region rule, in `flow` only).**
A `jcc`'s fallthrough has one predecessor and the `jcc` writes nothing.
After `region_end/3` at a `jcc` (both streams agree on what is live, as
today), the walk continues with A's and B's states and the cell map
unchanged instead of `region_start/4`. Labels, `jmp`, calls, `ret` and
every other boundary reset as today. In the rewrite, regions span
`jcc`s: forwarding and `cell_forward/4`'s held map continue past them,
and dead-move deletion and retargeting treat each `jcc` as a merge
point whose live-out includes its `In` (the taken edge's needs).

**Rule 2: label facts (the certificate).** For each local label L of
the body, identified by its position in A (GNU numeric labels such as
`1` repeat; `target/3` resolves `1f`/`1b` by index, and so does every
fact lookup), the rewrite proposes Facts(L): pairs (R, D), register
family R holds the whole 64-bit value of cell D on entry to L. The
checker requires, before using them:

- *Well-formed:* at most one fact per family; each D a key of
  `valid_cells/3`'s map (a cell, and not addressed by any `lea`); each R
  a scratch family (`rax`, `rcx`, `rdx`, `rsi`, `rdi`, `r8`, `r9`), never
  `rbx`, `rsp`, `rbp` or `r10`–`r15`, which `region_end/3` compares at
  every boundary; R not live in A at L (`In` bit clear).
- *Complete edges:* no line of the body names L other than as a direct
  jump target (no `rip(L)` operand). Indirect jumps, `jmp` to a PLT
  symbol and calls into the body already make `successors/3` fail, so
  such a function is never allocated. Data outside the body does not
  name a body label (`.L<fn>.` naming); the contract relies on that.
- *Edge check:* at every jump to L (resolved by `target/3` on A's
  indices) and at the fallthrough into L, in B's state *before* the
  boundary and with the region's current cell map (not the reset one),
  each (R, D) in Facts(L) has `reg_get(R, SB) == cell_value(D, CS)`.
  Lines in state `none` are unreachable and make no edge.
- *Assumption:* at L, after `region_start/4`, B's R is set to
  `cell_value(D, empty)`, the cell's shared start value, which is the
  same symbol as A's and B's memory there.

Rule 1 lets a fact be established after a block's last check and lets a
label after a `jcc` fallthrough carry facts (the fallthrough is then an
ordinary edge with the continued state).

**Rewrite (untrusted).** The held map flows over the body's CFG: at each
label, the intersection of the maps on its incoming edges (a fixpoint
over back edges), killed by calls and every boundary the checker resets,
by writes to the register and by any write to the cell, minus families
live in A at L. A region's end liveness adds the facts of the label it
falls or jumps into (for a `jcc`, the taken target's), so the moves
that establish them stay. Before emitting, a must-analysis over the
final B reconfirms each label's facts and drops the ones it cannot, so
a rewrite bug costs a reload, not a build failure (`regs_asm` throws on
a failed check).

**Soundness.** Stores stay paired, so frame memory, `lowers[]`
included, is identical in A and B at every instruction. Rule 1 is exact
symbolic execution along the only edge into the fallthrough. For Rule
2, on every executed edge into L the checker proved R equal to the
cell's current content; nothing between an edge and its label writes
memory or R, so at L, R equals the cell, which is what the assumption
says. Induction over the executed trace, from function entry (shared
state, no facts). A call or poll resets B's registers, so no fact
survives one unless a load after it re-establishes it.

**GC.** No root changes, and nothing depends on when FUGC scans:
`lowers[]` holds the reference's values at every instruction. A register
holding a lower is a copy proven equal to its slot wherever B reads it.
The runtime writes `lowers[]` only in setjmp/longjmp, and setjmp
functions are not allocated; it writes `top_frame->origin` only inside
calls, and the origin is no cell. Signals are deferred to pollchecks,
which are calls. Oracle found no root or GC decision here.

**Expected yield.** An upper bound of 4–12% of instructions on nine
workloads (the "both" column; lz4 `-1`/`-d` 1–2%), most of it loads into
the register that already holds the value, which are deleted. Less where
a fact register is live in A at the label or a path writes it. Time less
than instructions: these loads hit L1. Letting facts cross calls would
add 5–40 points of these loads in Lua and SQLite; that is a later step
(5b-2, callee-saved registers and 3a's save rules), as is allowing
r10/r11 when they are not homes, which changes `region_end/3`'s
invariant and needs its own review.

**Cost.** Medium: Rule 1 is about three lines in the trusted walk plus
regions spanning `jcc`s in the rewrite; Rule 2 is the facts, their
well-formedness and edge checks, and the rewrite's fixpoint.
`sqlite3VdbeExec` (73k lines) bounds the compile cost; measured on
`sqlite3.c` against temps before it can be the default.

**Validation.**

- Checker fixtures (fail-first), refused unless marked:
  - a fact established on both predecessors (accepted); a loop-carried
    fact over a back edge without a poll (accepted) and with one;
  - one predecessor not holding the value; a store from another register
    to D on one path, with R holding the start symbol (B1's stale edge);
    a `movl` store to D on one path; a non-`mov` write to D (`add` to
    memory, `lock cmpxchg`); a call on one path;
  - a fact register live in A at L; a fact in `rbx` or `r10`–`r15`; two
    facts on one family; a fact on a non-cell or a `lea`'d word; L named
    by a `rip(L)` operand;
  - two labels `1` with different facts and a `jmp 1b`/`1f` checked
    against the wrong one;
  - a label after a `jcc` fallthrough with facts (accepted under Rule
    1); consecutive labels `L1: L2:` with facts on both;
  - a 32-bit load establishing a 64-bit fact with an unknown high half,
    and accepted where the cell's high half is a known 0;
  - Rule 1: a register written in the fallthrough and compared at the
    next boundary; flags across a `jcc` continuation.
- Plants in the checker, each caught by a fixture: skip the edge check;
  check edges against the reset cell map; key facts by name; skip the
  `rip(L)` rule; let facts survive a call; ignore A's liveness of R;
  reset at `jcc` in the checker but not the rewrite (a compile error).
  In the rewrite: no successor facts in end liveness (a compile error in
  difftest without the reconfirmation pass).
- Difftests of the fixtures, the filc IRs and `c/*.c` in `flow`,
  including a use-after-free across a label that must trap the same way;
  progtest and `run-c` under `FUGC_SCRIBBLE=1 FUGC_VERIFY=1`; the
  snapshot with only the new mode's outputs changed; the 13 nanofil
  checks plus nanofil-python; the gate with alternating trials; the
  profile rerun to confirm the loads moved.

**Review (Oracle, October 2026): sound with fixes, all folded in above.**
B1: the edge check must use the region's current cell map; checking
after the reset accepts a stale fact. B2: facts keyed by position, since
numeric labels repeat (the x87 sequences). B3: certificate
well-formedness (one fact per family, D a valid cell). B4: the checker
resets at every `jcc` fallthrough, so the rewrite must too, or Rule 1
must be adopted; Rule 1 was recommended and the label-only bound
measured above confirms it is needed. Its two items for the
orchestrating thread: Rule 1 changes 3b's region rule in the trusted
checker; freeing r10/r11 changes `region_end/3`'s invariant and is not
part of 5b-1.

#### 5b-1. Implementation (opt-in)

Approved by the orchestrating thread with both decisions: Rule 1 in
`flow` only (every other mode's checker keeps the same rule: the
snapshot's other six modes are identical), and `flow` the `-O` default
only after a gate win with separated ranges and at most +15% compile
time on `sqlite3.c`.

- *Checker* (`amd64_regs_check.pl`): `check_operands/5` takes `cells`
  (every existing caller, through `check_operands/4`) or `flow(Facts)`.
  `continued_jump/3` is Rule 1; `edge_facts/4` runs at every boundary
  before the reset, with the region's current cell map (B1);
  `label_facts/5` sets the fact registers after `region_start/4` and
  requires them dead in A. `fact_labels/2` admits a label only when it
  is defined once, is not numeric, and no line names it other than as a
  direct jump target (B2 and the `rip(L)` rule: facts on any other label
  are refused, so position keying is not needed). `well_formed_facts/4`
  checks one cell per scratch family and a valid, non-`lea`'d cell
  (B3).
- *Rewrite* (`amd64_regs.pl`, untrusted): regions span continued `jcc`s
  (their `In` joins the region's uses); `flow_facts/4` iterates the held
  map of `cell_forward/6` over the regions to a fixpoint (optimistic,
  at most 64 rounds, then no facts), meeting the incoming maps at each
  admitted label and dropping families live in A there; the end
  liveness of a region and the uses of its continued `jcc`s gain their
  targets' fact registers so the establishing moves stay (B4). The
  reconfirmation pass was not built: a wrong fact is a compile error
  (`regs_asm` throws), which the rewrite plant below shows.
- Two rewrite bugs found while validating, both refusals, not
  miscompiles: two cells proposed for one family (the checker's B3 test
  refused it; now one per family), and a label that may not carry facts
  starting its region from "top", which hid its edges from the meet
  (found on `sqlite3.c`; regression case `no_fact_label_region`, fails
  with the old rule). A third was cost only: the fixpoint compared held
  maps as assoc trees, which may differ for equal contents.

**Validation.** 31 checker cases in `tests/regs_check.pl`
(`flow_spec/4`), each also run with no facts and in `cells` mode to show
that the positives depend on their facts or on Rule 1: past a `jcc`
(accepted; refused in `cells`), into the taken target, into a label
that falls through from a `jcc`, past a `jmp`; facts on a jump, a
fallthrough, two edges, after a `jcc`, a loop back edge (accepted), a
loop with a poll, R clobbered on the fallthrough or the jump edge, a
call or poll between load and label, byte and dword writes to R, `movl`
and `add` to the cell, B1's stale symbol, consecutive labels, a 32-bit
load with a known-zero high half (accepted) and an unknown one, R live
in A, `rbx` and `r10`, two cells on one family, a non-cell, a `lea`'d
cell, a numeric label, a `rip`-named label, a label defined twice. Plants
(each restored; the unit suite fails on all but one):

| Plant | Cases that flip |
| --- | --- |
| Rule 1 widened to labels | `past_jcc_into_label`, `fact_live_register` |
| Rule 1 state carried into the taken target | `past_jcc_into_taken`, `fact_across_poll` |
| jump edges not checked (one incoming edge dropped) | `fact_clobbered_jump`, `fact_stale_symbol` |
| fallthrough edges not checked | 8 cases (clobber, call, poll, partial writes, cell writes) |
| facts kept across a call | `fact_across_call` |
| a 32-bit store preserves the 64-bit cell | `fact_movl_cell_store` |
| edge check against the reset cell map (B1) | 6 positive cases |
| facts keyed by name | `fact_numeric_label`, `fact_named_label`, `fact_twice_defined` |
| R's liveness in A at L ignored | none: redundant, `region_end/3` already compares a live R |
| rewrite: no successor facts in end liveness | 2 of 30 `c/*.c` difftests fail the check (compile errors) |

Difftests of the fixtures, filc IRs and `c/*.c`, `run-c` and progtest
under `FUGC_SCRIBBLE=1 FUGC_VERIFY=1`, and the ensure-aux trace all pass
in `flow`. In `flow` and `temps` alike, the nine IRs that `nix/check.nix`
does not list for difftest (they need `run-c.sh`) fail to link. The
snapshot changes only the 593 new `W.` outputs; the other 4,744 are
identical. All 562 C inputs exit the same in `flow` as in `temps`. The
Nix check gained an `-O flow` block (difftest, ABI+GC, ensure-aux,
programs).

**Compile time** (`sqlite3.c`, one core each): `temps` 144.7 s, `flow`
165.3 s (+14.3%, within the +15% budget; 183 s before the fixpoint
fixes). Static frame loads into registers: 280,039 → 266,701 (−4.8%).

**Gate** (`run.py --modes ref,O,O-flow --trials 7`, cpu 6, load 2; ratio
to filcc -O2, time (instructions), min..max range):

| Workload | `-O` (temps) | `-O --registers=flow` | ranges |
| --- | --: | --: | --- |
| zlib -6 | 2.47 (4.08) | 2.49 (4.06) | overlap |
| zlib -d | 1.91 (3.20) | 1.90 (3.19) | overlap |
| bzip2 -9 | 1.99 (2.52) | 1.95 (2.48) | separated, flow faster |
| bzip2 -d | 2.38 (3.11) | 2.35 (3.09) | separated, flow faster |
| lz4 -1 | 2.10 (10.63) | 2.12 (10.54) | overlap |
| lz4 -9 | 2.66 (3.41) | 2.54 (3.40) | overlap |
| lz4 -d | 2.72 (7.19) | 2.77 (7.25) | overlap |
| lua int | 2.13 (2.35) | 2.07 (2.32) | separated, flow faster |
| lua tab | 1.98 (2.26) | 1.97 (2.24) | overlap |
| lua str | 1.51 (1.61) | 1.49 (1.61) | overlap |
| sqlite | 1.98 (1.99) | 1.94 (1.98) | separated, flow faster |
| geomean | 2.14 (3.27) | 2.12 (3.25) | |

Instructions fall 0.5–1.5%, far below the 4–12% bound. Flow wins time
with separated ranges on four workloads and loses on none with separated
ranges. Compile time is within budget, but the yield is too small to call
this a win, so `flow` stays opt-in. The annotated hot block of bzip2's
`copy_input_until_stop` shows why. The lower stays in `rcx` across the
checks, so Rule 1 works, but the address is reloaded from `-0x48(%rbp)`
into `rax` after every access, because `add $0x6c,%rax` turned `rax` into
the field address. No forwarding reaches that: the value is in no
register. Reaching it means giving the base its own register, which is
5b-2's register pressure question, not another rule (re-measured
below).

#### 5b, re-measured literally (after 5b-1)

The bound under 5b-1's contract (4–12% of instructions) came from a
scratch analysis that kept a register as holding a frame word until
the next move into it. An arithmetic write such as `add $0x6c,%rax`
after `mov -0x48(%rbp),%rax` did not count as a write, and the annotated
bzip2 block above is that case. Rerun with the value still in the
register taken literally, at `2ce8b0f`, on the final binaries' disassembly with callgrind's
per-instruction counts:

- any write to a register family at any width kills what it holds;
- a store that overlaps a frame word kills that word;
- a `lea` of a word excludes it;
- calls kill every register;
- the meet is the intersection over all predecessors.

The loads counted are 64-bit loads of frame words into general
registers in nanofil's functions. Each is attributed to the first
class that applies. Shares are of all instructions:

| Workload | still in that register, `-O` | frame-word loads, flow | still in that register, flow | in another register, flow | loaded before, in no register, flow | same, if calls kept callee-saved registers |
| --- | --: | --: | --: | --: | --: | --: |
| zlib -6 | 1.4% | 1.03G (13.0%) | 1.2% | 0.4% | 8.2% | 11.3% |
| zlib -d | 1.0% | 0.11G (17.3%) | 1.0% | 0.2% | 11.3% | 16.0% |
| bzip2 -9 | 1.3% | 1.18G (10.2%) | 1.0% | 0.2% | 4.3% | 7.4% |
| bzip2 -d | 1.7% | 0.64G (14.5%) | 1.5% | 0.2% | 9.1% | 12.5% |
| lz4 -1 | 0.7% | 0.02G (5.9%) | 0.1% | 0.0% | 0.8% | 5.7% |
| lz4 -9 | 1.7% | 0.95G (11.0%) | 1.1% | 0.7% | 3.9% | 8.1% |
| lz4 -d | 0.8% | 0.05G (9.4%) | 0.4% | 0.2% | 2.5% | 8.0% |
| lua int | 1.3% | 0.44G (15.5%) | 0.5% | 0.1% | 9.5% | 13.8% |
| lua tab | 1.3% | 0.33G (14.8%) | 0.6% | 0.2% | 9.7% | 13.2% |
| lua str | 0.9% | 0.45G (9.5%) | 0.6% | 0.7% | 3.5% | 7.7% |
| sqlite | 0.9% | 2.55G (12.0%) | 0.5% | 0.4% | 5.6% | 10.0% |

So forwarding had at most 0.7–1.7% to win, and flow takes 0.1–0.8
points of it. The 0.1–1.5% flow leaves are labels its facts do not
reach, which were not investigated further.

The large class is the last two columns: words loaded before and
unchanged in memory, but in no register. Here 2.5–11%, and up to 16%
counting calls. Forwarding cannot reach them. They need a register that
holds the value across the code that overwrites the one it was loaded
into, which is pointer homes. That is register allocation (5b-2, with
its GC root rules), and 3d measured that adding pointer homes to the
scalar ones loses to register pressure in the hot functions. These
loads also hit L1, so time gains are well below the instruction share.

**Decision:** no more 5b forwarding work; 5b-1 is the end of that line.
5b-2 stays deferred. If it is taken up, the last two columns bound it,
and it needs its own contract and review.

#### 5b-2. Contract (reviewed): pointer addresses as register homes

**Measured first.** A scratch build that adds every pointer address slot
(`storage(pointer, I)`) and pointer phi shadow to temps' candidates, as
64-bit homes, at `f7197dc` (with renewal) and against that build's `-O`
(instructions only, swa loaded): the geomean is 2.78 against 2.77. Lua
int and tab drop 4% (1.83 → 1.76, 1.77 → 1.70), and lua str 1.51 → 1.49.
bzip2 `-9` and `-d` rise 5% (2.06 → 2.17, 2.62 → 2.74), and zlib, lz4 and
SQLite move by ±2%. This is 3d's finding again. A pointer is used
through rax:rcx (checks, flight loads), so a home in rbx–r15 turns
`movq D(%rbp), %rax` into `movq %rbx, %rax`: one instruction for one,
a load become a move. Each pointer home also displaces a scalar home,
which does cost instructions. Any gain is therefore latency, and the
item is judged by time on quiet swa, with bzip2 `-d`'s resyncs (above).

**What changes.** The candidate set of temps' allocator (3a), one new
home class, and one new checker obligation:

- A pointer address slot or pointer phi shadow becomes a home of a new
  class `a` (a pointer's address word), not a relabelled `l`. Every
  access to it must be a whole 64-bit move (3a's existing candidate
  rule; a `lea` of it, or any other width, excludes it). Class `p`
  stays refused, as `tests/regs_check.pl`'s `pointer_home` asserts.
- Lowers are never homes. The frame header, the `lowers[]` entries
  (including `lower(storage(pointer, I))` and `lower(shadow_slot(p,
  I))`), stack-aux roots and jmpbuf roots keep the reference's stores
  and loads exactly. `regs_mode`'s cells may still forward their loads
  within a region (5a-loads), as today.
- **Checked, not trusted: no mapped home overlaps a root word.** The
  weight-bearing property is that no home is a root: mapping one would
  turn its stores into register writes and leave `lowers[]` stale, and
  the collector would miss the object. Today only class `p`'s refusal
  keeps pointer-related slots out, and `valid_map` checks classes only.
  So `regs_metadata` gains the frame record's byte range,
  `[-FrameBase, -FrameBase + 16 + 8·NLowers)` from `layout/4`, plus the
  stack-aux root ranges, and `valid_map` rejects any mapped home (any
  class) that overlaps them, and any class-`a` home anywhere else than
  a pointer slot the emitter named. A fail-first test: a home at a
  `lowers[]` offset, of class `l` or `a`, makes `check_regs` fail.
- Layout. Mapped slots keep their offsets, but in functions over
  `own_frame_limit` temps lowers twice and pools scalar slots by the
  first map (filc_amd64.pl's temps lowering), so pointer homes change
  scalar slot sharing, offsets and frame size there, in
  `BZ2_decompress` and `luaV_execute` among others. Judge it by time
  and bzip2 `-d`'s resyncs (the frame-layout note above).

**Why roots and GC do not change** (staging runtime 0.687,
`filc-staging-ref-src`). `struct filc_frame` is `{parent, origin,
lowers[]}` (`filc_runtime.h:591`), reached only through `top_frame`;
nanofil's address slots lie outside it. The collector's frame scan
(`filc_runtime_inlines.h:413–460`) reads `lowers[]` and the stack-aux
arrays by value. FUGC is precise and non-moving, so address words are
never scanned or updated. The only writer of `lowers[]` is `zlongjmp`'s
restore of the setjmp frame (`filc_runtime.c:8127`, from the snapshot at
8040–8041), and setjmp functions are excluded (regs_asm's
`excluded(setjmp)`), which is exactly the hazard the comment at
8001–8010 names: state in callee saves travels back in time while state
in spills does not. Unwinding walks `origin` and returns normally;
`zthread_exit` clears `top_frame`; fiber swaps and signal delivery
(deferred to `filc_exit` and polls, or restored by sigreturn) keep
callee-saved registers like any call. Every lower is stored to its
rooted entry at the same instructions as in the reference, so the root
set at each safepoint (every call, pollcheck, `filc_allocate`,
ensure-aux, store-barrier slow path) is the reference's. The address in
a callee-saved register across a call is preserved by the SysV ABI, as
scalar homes are (3a's trusted fact). No lower is ever held only in a
register.

**Checks and traps.** No check, check operand or fail path changes.
Every fail block passes `%rax`/`%rcx` to its reporter
(`filc_optimized_access_check_fail`, renew's, and
`filc_optimized_stack_access_check_fail`), with a static origin, and no
fail path reloads the pointer from its slot. Renew and reused accesses
reload P1 through a move the checker proves equal to the slot. So each
check reads the same address and lower and traps at the same
instruction with the same origin.

**Validation.** The register checker validates every function as for
scalar homes, with the root-range obligation above. Its trusted inputs
are unchanged in kind: the emitter's home classes and frame ranges, now
including the record range, which `layout/4` computes for the frame
push itself. Tests: the fail-first checker test above; the snapshot
with a new mode for the option; the Nix check's `-O` suites run with
`NANOFIL_OPT='-O --pointer-homes'`, including GC-stress runs
(`FUGC_SCRIBBLE=1 FUGC_VERIFY=1`) of `run-c.sh gc pointer-effects
lower-donor exceptions`, with evidence from the `.s` that `gc`'s
`build`/`sum` hold a pointer home in a callee-saved register across the
collecting call; a C test where an object is reachable only through a
pointer held in a home across `zgc_request_and_wait()` and then
accessed under `FUGC_SCRIBBLE`; and the progtests.

**Delivery.** Opt-in as `--pointer-homes`, valid only with
`--registers=temps` (refused with other register modes). It becomes the
`-O` default only if quiet time improves the gate without a regression,
with bzip2 `-d`'s resyncs reported. Pointer pool slots are pooled, so
one home covers several pointers' live ranges: a pressure cost on top of
3d's.

**Not in this contract (5b-2b).** Caching a lower in a second register,
write-through so `lowers[]` still holds it, would also remove lower
loads. It needs: `lowers[]` never changes behind the function (true
outside longjmp, and the collector marks frame lowers by value without
rewriting them, `filc_runtime_inlines.h:459`); no helper receives a
`lowers[]` entry's address (today only `filc_jmp_buf_recreate`, in
setjmp functions); and a cache-style checker obligation, since
`substitute/3` replaces a slot rather than shadowing it: every read of
the register follows a store of the same value to the slot, with no
external write between. It waits for a measured gain from 5b-2a.

Reviewed by Oracle (October 2026): sound; its two blockers (the
root-range check above in place of a trusted claim, and citations from
the staging runtime) are folded in.

#### 5b-2a. Measured on quiet swa, then implemented (`--registers=pointers`)

**The scratch build, timed.** The same scratch build, rebased on
`f5bbb50` (`-O`, `--checks=reference`), against that `-O`, on quiet
swa (load under 1, cpu 6, 7 trials, ratio to filcc `-O2`: time
(instructions)):

| Workload | `-O` | scratch pointer homes |
| --- | --: | --: |
| zlib -6 | 2.36 (3.92) | 2.15 (3.89) |
| zlib -d | 1.79 (3.03) | 1.65 (3.05) |
| bzip2 -9 | 1.74 (2.33) | 1.71 (2.45) |
| bzip2 -d | 2.30 (2.92) | 2.33 (3.04) |
| lz4 -1 | 2.12 (10.40) | 2.08 (10.50) |
| lz4 -9 | 2.16 (2.65) | 1.99 (2.69) |
| lz4 -d | 2.50 (5.36) | 2.36 (5.41) |
| lua int | 2.01 (1.87) | 1.54 (1.80) |
| lua tab | 1.85 (1.82) | 1.46 (1.75) |
| lua str | 1.44 (1.54) | 1.41 (1.56) |
| sqlite | 1.89 (1.93) | 1.85 (1.96) |
| geomean | 1.99 (2.90) | 1.84 (2.92) |

Time falls 7.5% on 0.7% more instructions. It is latency, not
instruction count. Lua int's cycles fall 24% (466M → 355M) on 4% fewer
instructions, with resyncs at about 3.6k in both builds: the hot
pointers of `luaV_execute` no longer make a loop-carried store → load
chain through the frame on every use. bzip2 `-d` stays at the
reference's resyncs (22k, against 22–30k for `-O`), at 4% more
instructions and 2% more cycles (1.074G against 1.036–1.058G).

**Implementation.** `--registers=pointers` (or `NANOFIL_REGISTERS`),
opt-in: temps with each pointer pool slot's address word and each
pointer phi shadow as a home of class `a`. Over the contract, two
choices:

- It is a register mode rather than a separate option, so it is valid
  only as temps is, and `--registers=temps` selects temps without it.
  `--registers-limit` applies to it as to temps.
- The root ranges reach the checker as `root(Offset, Bytes)` entries in
  the metadata's home list: the frame record (`[-FrameBase,
  -FrameBase + 16 + 8·NLowers)`, which holds every root, stack-aux and
  jmpbuf roots included) and each local object's payload and aux. Temps
  and pointers both pass them, so the check also guards scalar homes.

Evidence:

- `tests/regs_check.pl`: class `a` accepted, beside a root accepted,
  and inside `lowers[]` (classes `a` and `l`) or overlapping a local
  refused. Without the overlap test in `valid_map`, the
  `address_home_in_lowers` case fails (fail-first).
- The bug the review named, planted in the emitter: offering
  `lower(storage(pointer, _))` slots instead of `storage(pointer, _)`
  makes the compile of `tests/c/basic.c` fail with "register home
  translation check failed". With the overlap test also removed, the
  same bug compiles silently.
- `tests/filc/gc.ir`'s `build`, compiled with `--registers=pointers`:
  the new node's address stays in `%r12` (callee-saved) across `call
  pizlonatedFI134_c_gc`, which collects every 2000 iterations, while its
  lower is stored at `-152(%rbp)`, inside the record (`-176..-129`), at
  the reference's instructions. Under `FUGC_SCRIBBLE=1 FUGC_VERIFY=1`
  its list of 20000 nodes, reachable only through that frame, sums
  correctly. This is the contract's C test, already in the suite.
- run-c (interop, gc, variadic, float, setjmp, pointer-effects,
  lower-donor, exceptions, reuse-gc) and the 158 progtests under GC
  stress, and the Nix check's `pointers:-O` register step (difftest,
  ABI+GC, ensure-aux exits, memcpy, checks, programs).
- The snapshot gains a fourth `-O` mode, `P.` (pointers with inlining);
  every other output is identical.

**The implementation, timed** (`607d751` with M7's `49cd76d`, quiet swa,
load about 1, cpu 6, 7 trials; ratio to filcc `-O2`: time
(instructions)):

| Workload | `-O` | `--registers=pointers` | `--checks=renew` | `--checks=guard` |
| --- | --: | --: | --: | --: |
| zlib -6 | 2.38 (3.92) | 2.16 (3.89) | 2.27 (3.46) | 2.28 (3.34) |
| zlib -d | 1.79 (3.03) | 1.64 (3.05) | 1.79 (3.02) | 1.78 (3.01) |
| bzip2 -9 | 1.77 (2.32) | 1.73 (2.45) | 1.70 (2.05) | 1.72 (2.03) |
| bzip2 -d | 2.30 (2.92) | 2.33 (3.04) | 2.20 (2.61) | 2.22 (2.58) |
| lz4 -1 | 2.03 (10.16) | 2.14 (10.33) | 2.02 (10.18) | 2.01 (10.19) |
| lz4 -9 | 2.10 (2.65) | 2.17 (2.69) | 2.08 (2.60) | 2.18 (2.53) |
| lz4 -d | 2.57 (5.36) | 2.39 (5.41) | 2.46 (5.36) | 2.60 (5.36) |
| lua int | 2.01 (1.87) | 1.54 (1.80) | 1.95 (1.83) | 1.95 (1.83) |
| lua tab | 1.84 (1.82) | 1.47 (1.75) | 1.84 (1.77) | 1.85 (1.77) |
| lua str | 1.42 (1.54) | 1.39 (1.55) | 1.43 (1.50) | 1.45 (1.51) |
| sqlite | 1.87 (1.93) | 1.84 (1.96) | 1.83 (1.83) | 1.85 (1.84) |
| geomean | 1.98 (2.89) | 1.86 (2.91) | 1.94 (2.76) | 1.97 (2.74) |

Pointer homes are 6% faster on the geomean and became the `-O` default
(`--registers=temps` keeps scalar homes only). lz4's two apparent losses
are noise: rerun with 21 trials, lz4 `-1` is 2.21 → 2.18, `-9` 2.07 →
2.01 and `-d` 2.64 → 2.54. bzip2 `-d` is slower in every run (2.30 →
2.33 twice, 2.34 → 2.38 over 21 trials, about 1.5%; cycles 1.060G →
1.071G, resyncs at baseline, 26k → 22k), on 4% more instructions.
That is a known regression of the default, not noise, accepted for 6%
overall and 20–25% on Lua.

bzip2 `-d` (minimum of 5 runs, twice: cycles, instructions, resyncs):

| Build | cycles | instructions | resyncs | frame |
| --- | --: | --: | --: | --: |
| `-O` | 1.059–1.060G | 4.212G | 26–27k | 1296 B |
| `--checks=renew` | 1.016–1.017G | 3.774G | 36–37k | 1312 B |
| `--checks=guard` | 1.026–1.027G | 3.706G | 34–36k | 1328 B |
| `--registers=pointers` | 1.070–1.073G | 4.334G | 22–23k | 1328 B |

With `49cd76d` (renew reads the replaced check's pointer, not P1)
renewal's frame is back near the reference's and its resyncs at
baseline: renew is now 4% faster than the reference on bzip2 `-d` and
2% on the geomean, guard 1%.

**Renew and guard on the pointers base** (`fae7737`, `-O` being
`--registers=pointers`; quiet swa, 7 trials):

| Workload | `-O` | `--checks=renew` | `--checks=guard` |
| --- | --: | --: | --: |
| zlib -6 | 2.16 (3.89) | 2.18 (3.50) | 2.03 (3.28) |
| zlib -d | 1.66 (3.05) | 1.67 (3.04) | 1.65 (3.03) |
| bzip2 -9 | 1.71 (2.45) | 1.61 (2.17) | 1.63 (2.14) |
| bzip2 -d | 2.33 (3.04) | 2.25 (2.75) | 2.26 (2.71) |
| lz4 -1 | 2.13 (10.56) | 2.14 (10.60) | 2.18 (10.57) |
| lz4 -9 | 2.08 (2.69) | 1.93 (2.64) | 1.85 (2.58) |
| lz4 -d | 2.41 (5.41) | 2.38 (5.41) | 2.53 (5.41) |
| lua int | 1.54 (1.80) | 1.50 (1.75) | 1.57 (1.75) |
| lua tab | 1.47 (1.75) | 1.45 (1.70) | 1.45 (1.70) |
| lua str | 1.42 (1.54) | 1.39 (1.50) | 1.43 (1.51) |
| sqlite | 1.84 (1.96) | 1.78 (1.86) | 1.80 (1.87) |
| geomean | 1.85 (2.92) | 1.81 (2.79) | 1.82 (2.76) |

bzip2 `-d` (minimum of 5 runs, twice): `-O` 1.069–1.071G cycles, 4.334G
instructions, 22–24k resyncs, frame 1328 B; renew 1.032G, 3.918G,
41–43k, 1360 B; guard 1.030–1.034G, 3.851G, 41–43k, 1376 B. Renew is 2%
faster than `-O` on the geomean and slower nowhere beyond noise; guard
is 1.6% faster but loses on lz4 `-d` (2.41 → 2.53).

#### Punned union reads in promote (after 5b-1)

lz4's `LZ4_isLittleEndian` writes a union as a word and reads a byte, so
its alloc stayed memory in every inlined caller. Promote now treats an
unstored `b`/`h` load inside an `h`/`w` slot as the slot's value shifted
right by 8 × offset, then extended (promote.pl's header; fail-first test
`promote_punned_reads`). Gate after it (7 trials, cpu 6, idle), `-O`
time (instructions) ratio to filcc -O2: lz4 -9 2.66 (3.41) → 2.35 (3.07),
lz4 -d 2.72 (7.19) → 2.72 (6.82), lz4 -1 2.10 (10.63) → 2.22 (10.53)
(ranges overlap); the others are unchanged within noise. Geomean
2.14 (3.27) → 2.13 (3.22); `flow` 2.11 (3.20).

### 6. Check sequences — needs review

Select a shorter check with the same failure behaviour: the same fail
function, arguments and origin, the rights test (`-2(%rcx)`) and the
alignment test. The `sub`/`jb` pair guards a borrow in `upper − size`;
it can be dropped only from `upper ≥ lower ≥` the heap's minimum address
`> size`. A `ptr + size` form must catch the carry, since after `l`
arithmetic the address is arbitrary. Reusing a loaded upper bound must
end at every call, since `free` sets `upper = lower`. Hoisting checks
out of loops needs M7's spatial/temporal split ([m7.md](m7.md#limits)).
Expected: about 40% of the check share, 4–11%. Review each sequence
against the check's contract before adoption.

#### 6, measured (October 2026): the count of checks, not their length

Cachegrind on the `-O` build after 7a, with check sequences recognized
in the `.s` and filcc's counted at the address level (jumps to blocks
that call `filc_optimized_access_check_fail`):

| Workload | Check sequences, share of instructions | Borrow `jb`, share |
| --- | --: | --: |
| zlib -6 | 28.8% | 3.0% |
| zlib -d | 24.8% | 2.6% |
| bzip2 -9 | 37.1% | 3.8% |
| bzip2 -d | 24.5% | 2.5% |
| lz4 -9 | 10.5% | 1.1% |
| lz4 -d | 9.5% | 0.9% |
| lua int | 18.8% | 1.9% |
| lua tab | 19.9% | 2.0% |
| lua str | 16.0% | 1.5% |

- **The pin's own sequence is eight instructions:** `test lower; je;
  cmp lower,ptr; jb; mov -16(lower),u; add $-Size,u; cmp u,ptr; ja`
  (filcc -O2, staging pin). It does not hoist the null test or the upper
  load out of a loop with a poll. nanofil's is the same plus the borrow
  `jb` after `sub $Size`. The profile's earlier "four or five" was the
  hoisted form, which this pin does not produce; the yield estimated
  above from it was too high.
- **The gap is the number of checks.** bzip2 -9 runs 539M checks under
  nanofil `-O` against 230M under filcc. filcc inlines (`mainQSort3` and
  `mainSort` into `BZ2_blockSort`, `copy_input_until_stop` into
  `handle_compress`) and keeps struct fields in registers. nanofil
  checks every reload of `s->field`: `copy_input_until_stop` alone runs
  129M checks, against 41M in filcc's whole `handle_compress`.
- **Same-object checks.** A check whose lower repeats an earlier check's
  lower in the same label- and call-free stretch is 24% of checks in
  zlib -6, 26% in bzip2 -9, 9–14% in bzip2 -d and Lua, and 1% in lz4 -9.
  Skipping only their null tests saves 0–2% of instructions.

#### 6a. Contract: no borrow test after `upper − Size`

**Change.** `access_check//2` emits
`test %rcx,%rcx; jz F; cmp %rcx,%rax; jb F; mov -16(%rcx),%rdx;
sub $Size,%rdx; cmp %rdx,%rax; ja F`, followed by the write and
alignment tests unchanged. Only the `jb F` after `sub` goes, and only
when Size ≤ 16; a larger check keeps it, on every path. The
failure block, its arguments (`%rax`, `%rcx`), the origin, the order of
the remaining tests and the trap text are unchanged. This is the pinned
pass's own sequence. It is emitted where instruction selection is on
(the `local` selection, which every `-O` register mode except `stack`
uses). No `-O`, and `-O --registers=stack`, keep the borrow test byte
for byte, as the reference.

**Why the test is dead.** It fires only when `upper < Size`. The check
proves `lower ≤ ptr ≤ upper − Size`, which equals the runtime's
`ptr ≥ lower ∧ ptr < upper ∧ Size ≤ upper − ptr` when `upper ≥ Size`
(the bounds argument in 7a). Three facts give `upper ≥ Size`:
1. **Sizes.** Pizlonate's checks have Size ∈ {1, 2, 4, 8, 10}
   (`access_size_align/3`; 10 is `x`, a long double, whose 16-byte cell
   exists only for `va_arg`, which does not go through `access_check`).
   `check_reuse` only deletes checks whose proof subsumes them, and
   fused checks have offset 0, so neither widens a check. Checked-IR
   input may state any `0 < Size ≤ 2³¹−1` (`tests/filc/check-range.ir`,
   unit test `native_check_range`, the regression tests of 37ba5f5,
   which added the borrow test); those sizes keep the `jb`, so the
   argument needs only Size ≤ 16. `local_check` and the 7a filter have
   their own sequences, and the filter keeps its borrow test.
2. **Lowers.** A nonnull lower is the lower of a real object: lowers
   are created only by the runtime (allocation, globals, function and
   special objects, mmap objects) and are never forged, since integer
   to pointer gives a null lower (GIMSO). The object's header, `upper`
   at `-16(lower)` and `aux` at `-8(lower)`, sits in the 16 bytes below
   it, so `lower ≥ 16`. The check itself reads that header. This
   assumes, as the check already does, that the lower in `%rcx` is
   rooted: an unrooted lower could point into reused memory, which would
   be unsound with or without the `jb`.
3. **Upper.** `upper ≥ lower` for every object at every time. A free sets
   `upper = lower`, including a concurrent free on another thread; the
   racy read sees either value, and both satisfy it.

So for Size ≤ 16, `upper ≥ lower ≥ 16 ≥ Size`, and `upper − Size` cannot
borrow. The pin omits the borrow test more widely, for merged constant
ranges too (`s->a[0] + s->a[599]` becomes one check with `$-4800`,
FilPizlonator.cpp:4111-4116), on an unstated assumption; 6a relies only
on its own ≤ 16 bound, not on the pin. A null
lower is caught first by the unchanged `test`/`jz`.

**What does not change.** The check still runs before every access, as
in the reference. No check, poll or root is removed or moved. The
checked IR and its validator are untouched: this is instruction
selection inside one check.

**Validation.**
- **Fail-first unit test.** Under `-O`, a checked load of Size 1, 8 or
  10 has no `jb` after `sub`, and still has `test`/`jz` and `ja`;
  `check(0, 17, …)` and `check(0, 2147483647, …)` keep the `jb`. The
  reference sequence keeps it for every size.
- **Matrix, at sizes 1, 2, 4, 8 and 10.** Must pass: ptr = lower and
  ptr = upper − Size. Must trap with text byte-identical to the
  reference build: one past the end, Size − 1 bytes before the end,
  below lower, a freed object (upper = lower) and null.
  `check-range.ir` and `native_check_range` keep passing on every path.
- **Plants.** Emit `sub $(Size+16)` (caught by the must-pass cases);
  drop the `ja` instead of the `jb`; drop the `jb` for every size
  (caught by `check-range.ir`'s `wide(16)`).
- **Gates.** Snapshot changes only `-O` outputs. All Nix checks. The
  bench gate, where the expected yield is the borrow column above.

Expected yield: the borrow column, 1–4% of instructions.

**Review.** Oracle confirmed the runtime half at the pin: every nonnull
lower has a real 16-byte header below it (special, function, ordinary,
aligned and mmap objects, closures, the free singleton, nanofil's data
and function objects), and every write of upper keeps upper ≥ lower,
free and munmap included. It found two blockers, both fixed above:
checked-IR input reaches `access_check` with sizes up to 2³¹−1, which
the borrow test exists for (37ba5f5), and a long double access is 10
bytes, not 16. The size guard, the must-pass boundary cases, the
plant that drops the `jb` everywhere and the rooting assumption come
from its review.

**Result.** Implemented as `borrow_check//3` in `filc_amd64.pl`,
tested by unit `borrow_test_sizes` and `tests/checks.sh` (70 cases,
in `check.nix` by default and per registers mode); the three plants
were caught as stated (18 and 25 matrix cases, and `check-range.ir`).
Snapshot: 513 of 3312 outputs differ, all in the allocating `-O`
modes. Gate on swa, ratio to filcc, time (instructions), before → after:

| Workload | before | after |
| --- | ---: | ---: |
| zlib `-6` | 2.60 (4.36) | 2.57 (4.21) |
| zlib `-d` | 2.04 (3.48) | 2.05 (3.38) |
| bzip2 `-9` | 2.12 (2.78) | 2.04 (2.66) |
| bzip2 `-d` | 3.55 (3.49) | 3.66 (3.40) |
| lz4 `-1` | 2.42 (13.01) | 2.43 (12.90) |
| lz4 `-9` | 3.96 (4.77) | 3.91 (4.71) |
| lz4 `-d` | 3.19 (8.41) | 3.18 (8.39) |
| Lua int | 2.28 (2.54) | 2.26 (2.49) |
| Lua tab | 2.15 (2.46) | 2.11 (2.40) |
| Lua str | 1.58 (1.74) | 1.57 (1.71) |
| SQLite | 2.12 (2.13) | 2.09 (2.07) |
| geomean | 2.46 (3.70) | 2.44 (3.62) |

Instructions fall 0.2–4.3%, as estimated. bzip2 `-d`'s time rose
while its instructions fell, which is layout (the M7 noise floor).

#### 6b (not proposed)

**6b, null tests of a lower already tested in the stretch:** at most 2%.
With the `lower ≤ ptr` test and alignment, it is the sound spatial-only
subset of reuse (a capability's lower never changes). It needs
lower-equality facts across derived pointers in the emitter. Not worth
a contract now.

#### 6c, fewer checks: measured before the contract

The 24–26% "same lower" share above was measured over straight-line
stretches between labels and calls, keyed by where `%rcx` was loaded
from. With `-O` each field access has its own flight from the struct
pointer, so most of those checks are of one object but of *different*
fields. M7's reuse rule can only delete a check whose range an earlier
proof subsumes, and a new field always extends the range. Two
prototypes, measured with the gate (`O-reuse` builds, outputs byte for
byte as filcc's; instructions against today's `-O`):

| Workload | `-O` | 6c-1: offsets | 6c-1 + 6c-2: widening |
| --- | ---: | ---: | ---: |
| zlib `-6` | 8269M | −3.4% | −6.1% |
| zlib `-d` | 654M | 0.0% | −7.2% |
| bzip2 `-9` | 12421M | −1.0% | −5.1% |
| bzip2 `-d` | 4852M | −1.4% | −4.5% |
| lz4 `-1` | 396M | 0.0% | −0.2% |
| lz4 `-9` | 13376M | 0.0% | −0.1% |
| lz4 `-d` | 608M | −1.2% | −0.1% |
| Lua int | 2941M | 0.0% | −3.9% |
| Lua tab | 2313M | 0.0% | −3.6% |
| Lua str | 6014M | +0.2% | −0.3% |
| SQLite | 23052M | −1.3% | −3.2% |
| time geomean (ratio to filcc) | 2.44 | 2.46 | 2.43 |

- **6c-1, related pointers** ([m7.md, round 3](m7.md#related-pointers-round-3)):
  M7's rule, matching a check's pointer to an earlier proof's pointer
  when both are single-definition flights from one root with constant
  offsets, rather than only the same SSA pointer. The validator's
  safety rule does not change. Yield 0–3.4%; it needs `--checks=reuse`
  to become the `-O` default to do anything by default.
- **6c-1 result.** Implemented (m7.md round 3); `--checks=reuse` stays
  opt-in. Gate after it, 7 trials, ratio to filcc, time (instructions),
  `-O` against `-O --checks=reuse`: zlib `-6` 2.58 (4.21) / 2.58 (4.07),
  bzip2 `-9` 2.07 (2.66, 2.06..2.07) / 2.05 (2.63, 2.05..2.06), bzip2 `-d`
  3.77 (3.40) / 3.90 (3.35, separated, worse), lz4 `-9` 4.10 / 3.93 with
  identical instructions (layout; ranges overlap), SQLite 2.07 (2.07) /
  2.06 (2.05), the rest within 0.02; geomean 2.45 / 2.46. Reuse cuts
  instructions by up to 3.4% but wins time with separated ranges on no
  workload, which was the bar for making it the `-O` default.
- **6c-2, widening within a stretch: rejected** (prototype only). The
  first check of an object in an invalidator-free stretch is widened
  to cover the later fields, which 6c-1 then deletes. This is what the
  pin does (`$-4800`). It adds about 2–4% (table above). A trap then
  comes earlier in the block, before scalar stores that precede the
  failing access, and reports the first access rather than the failing
  one. That is the observation-contract change campaign.md says not to
  make, and 2–4% does not justify it; do not rediscover it.
- **The rest of the gap** is elsewhere. bzip2 `-9` runs 539M checks
  under `-O` against filcc's 230M, and 6c-1 plus 6c-2 remove about 75M
  of them. Per function (callgrind on filcc, cachegrind on nanofil),
  filcc's `handle_compress` runs 41M checks where nanofil's
  `copy_input_until_stop`, `add_pair_to_block` and
  `copy_output_until_stop` run 158M. filcc's `BZ2_blockSort` runs 92M
  and its `mainGtU` 30M, against nanofil's 245M in `mainQSort3`,
  `mainSort`, `mainSimpleSort` and `mainGtU`. Its `BZ2_compressBlock`
  runs 65M against nanofil's 129M in `sendMTFValues`,
  `generateMTFValues` and `bsW`. Each filcc function inlines the
  nanofil ones it is compared with. So the hypothesis, not yet
  measured, is that the rest comes from what a call boundary kills
  (inlining, item 4), from pointer fields reloaded per access
  (`s->strm->avail_in`, which needs load reuse), from merging across
  blocks, and from variable-index pairs like `block[i]`, `block[i+1]`.

#### 6d. Load reuse across pointer loads: measured, not proposed

The hypothesis under item 4 was that bzip2 `-9`'s check gap is
reloaded fields such as `s->strm->avail_in`, which removing the
repeated load (and with it its check) would reach. Measured on 539M
checks, it reaches almost none of them.

*Method* (scratch, not kept): bzip2 built with `-O`, its output and
12.42G instructions equal to the gate's, a symbol at every block label,
and callgrind's entry count for each block. For each block of the
checked IR, an analysis counts the checks that guard a load whose value
an earlier load or store of the same address still provides. Address
means the root pointer's value number plus a constant offset, with the
same type. A repeated load takes the earlier value's number, so
`s->strm->avail_in` chains. Facts cross plain forward edges, as M7's
check reuse does, and no poll edge. Calls, allocations, getters,
atomics and every other non-pure instruction kill all facts. The kill
rule for stores varies:

| stores kill | checks reached |
| --- | ---: |
| every fact (K1) | 0.0M (0%) |
| facts unless same root and disjoint bytes (K2) | 0.0M (0%) |
| as K2, pointer and scalar stores separately (K3, TBAA-like) | 11.0M (2.0%) |

All of K3's gain is in `copy_input_until_stop` (8.4M of 129M) and
`copy_output_until_stop` (2.6M). The block counts sum to the gate
binary's 539M checks.

*Why.* In the hot loops each field's first load is in the loop header.
Within an iteration, a store through another root (`s->block[i] = ch`)
kills `s->strm` under any rule that does not assume types. Across
iterations, the only way to remove the load is to hoist it and its
check to the preheader. filcc gets its `copy_input_until_stop` count
(35M without inlining) by check scheduling: one merged range check of
`s` at entry covers `s->nblock`, `s->nblockMAX` and the rest, which the
loop then reads unchecked. It still reloads and checks `s->strm` every
iteration. That is 6c-2's class, hoisting and merging that move a trap
earlier, which is rejected. K3's 2% needs a type-based alias rule,
and Fil-C has none: the pass drops `!tbaa`, and memory is bytes
(docs/ub.md, 6.5p7). So load reuse gets no contract. What remains of
the check gap is check scheduling, not reloads.

### 7. Small constant `memcpy` — needs review

An inline copy must preserve what `filc_memmove` does: null, bounds and
write checks on both pointers; copying aux for in-phase words, and
clearing the destination's aux where out of phase or partly overwritten;
aux allocation (an exit, so a safepoint) and the barrier. The smallest
safe version copies inline only when neither object has an aux pointer,
the runtime's "nothing to do" case, and calls the runtime otherwise.
Expected: 45% of lz4 `-d` and `-1`.

#### 7a. Contract: a filter in front of the unchanged call

The inline code is a *filter* placed before the existing call, not a
replacement for it. It either takes the fast path, when the runtime
would succeed and would do nothing for aux, or jumps to the call exactly
as `-O` emits it today. Every failure, every aux case, the barrier, aux
allocation and the panic text and origins stay the runtime's, reached
the same way. The only new claim is that the fast path's effect equals
the call's in the cases the filter admits.

**What the runtime does (pin, `filc_runtime.c`).** glibc's `memcpy` and
`memmove` (`pizlonatedFI28870___GI_memcpy`/`__GI_memmove` in
`libc.so.6666`) push a frame and call `zmemmove`, which reaches
`filc_native_zmemmove` and then `memmove_impl` (5659). Then:

1. `count == 0` returns.
2. A null object for either pointer goes to `memmove_fail`.
3. `CHECK_BOUNDS_FAST` (2376) runs on both pointers:
   `ptr >= lower`, `ptr < upper`, `count <= upper - ptr`.
4. `CHECK_WRITE_FAST` (2392) runs on the destination only:
   `flags & (READONLY | FREE | SPECIAL_MASK)`, mask `0x786`. The
   source gets no flag test. A freed object has size 0 (`upper =
   lower`), so step 3 already rejects it.
5. Below `FILC_MAX_BYTES_BETWEEN_POLLCHECKS`, `memmove_size_specialized`
   (5534) copies the bytes with `filc_memmove_small` (overlap-safe), with
   no exit and no poll.
6. It then reads both aux pointers and calls `memmove_aux_with_ptrs`.
   That does nothing when neither object has aux, or when only the
   source has aux and the offsets are out of phase.
7. The call returns `dst`.

**Scope.** The filter applies to `call(R, global(F), [arg(p,D), arg(p,S),
arg(l,const(N))])` under these conditions:
- F is `memcpy` or `memmove`. That includes `__builtin_memcpy` and
  `__builtin_memmove`, which `library_builtin/2` maps to them, and
  `__builtin___memcpy_chk` with size `(size_t)-1` when `__memcpy_chk`
  is undeclared (c_types.pl:1887-1892, 2122-2136).
- 1 ≤ N ≤ 16.
- No function in the module is emitted with symbol F. F is the
  assembler symbol, so asm labels and aliases count; a `gnu_inline`
  extern body emits nothing and does not count.
- The function is compiled with `-O`, and `--memcpy=call` is not given.

`--memcpy=call` is the new selectable reference. `nanofil-cc` passes it
for `-fno-builtin`, `-fno-builtin-memcpy`, `-fno-builtin-memmove` and
`-ffreestanding`.

Treating F as the standard function is the C library-reservation
assumption that clang makes: filcc lowers these calls to `llvm.memcpy`
and never calls libc's `memcpy` for them. An interposed `memcpy`
(`LD_PRELOAD`, or a definition in another translation unit) is no
longer called for small constant copies, as with filcc. `N = 0` and
other sizes keep the call.

**Sequence.** D is `(dp, dl)` and S is `(sp, sl)`. Only rax, rcx, rdx,
rsi, rdi, r8 and r9 are used: they are not allocatable, and the call
clobbers them anyway. r10 and r11 are allocatable, so the checker's
preflight rejects any stream that names them.

```
    test dl,dl ; jz slow
    cmp  dl,dp ; jb slow                 dp >= dl
    mov  -16(dl),u ; sub $N,u ; jb slow  upper >= N
    cmp  u,dp ; ja slow                  dp <= upper - N
    movabs $0x0786ffffffffffff,u
    test u,-8(dl) ; jnz slow             flags & 0x786, and aux pointer
    (the same for S, with mask $0x0000ffffffffffff: aux only)
    loads from sp, then stores to dp, at the offsets below
    R := D (if the result is used)
    jmp  done
slow:
    the call exactly as emitted today: origin store, arguments,
    call, exception test, result moves
done:
```

- **Bounds.** For N ≥ 1, `dp >= dl ∧ upper >= N ∧ dp <= upper − N` holds
  exactly when step 3 holds: `dp <= upper − N` gives `dp < upper` and
  `N <= upper − dp`. Conversely, step 3 gives `dp + N <= upper`, so
  there is no borrow. The test order is today's `access_check`.
- **Flags and aux in one read.** The word at `-8(lower)` holds the aux
  pointer in its low 48 bits (`FILC_OBJECT_AUX_PTR_MASK`;
  `PAS_ADDRESS_BITS` is 48) and the flags above them. The masked `test`
  is zero exactly when the destination's flags have none of
  READONLY | FREE | SPECIAL_MASK and its aux pointer is null; the
  source's mask tests only the aux pointer. `movabs` and `test q` are
  already audited, with defined flags (amd64_regs_check.pl:691-693,
  977-980). A `shl $16; jnz` form was rejected in review: `shl` leaves
  the flags shared only when its input flags are, and after the
  previous `jcc` they are not, so the region checker would fail the
  compile (`shift_keeps_flags` in tests/regs_check.pl).
- **Accepted set.** The filter accepts a subset of the cases where steps
  2–4 pass and step 6 is "nothing to do". It is stricter in one place:
  it requires the source to have no aux, even out of phase.
- **Copy.** Every load comes before any store, so overlap gives
  `memmove` semantics, as `filc_memmove_small` does.
  - N ∈ {1, 2, 4, 8}: one access of N bytes at offset 0.
  - N = 3: 2 bytes at 0 and 2 bytes at 1.
  - N ∈ {5, 6, 7}: 4 bytes at 0 and 4 bytes at N − 4.
  - N ∈ {9, …, 16}: 8 bytes at 0 and 8 bytes at N − 8.
  - All accesses are plain unaligned integer moves inside `[ptr, ptr +
    N)`, which the bounds test has just admitted.

**Why the fast path equals the call.** In the single-threaded case, the
call's observable effects under the filter are these:
- N payload bytes of D are replaced by S's N bytes as they were before
  the copy.
- No aux word is read or written.
- No allocation, exit, poll or barrier happens.
- The result is D.

The fast path has the same effects. Two things are lost:
- **The safepoint at the call.** Removing a poll does not change
  semantics, filcc inlines the same way, and nanofil polls every
  backward edge (pizlonate.pl:24-26), so no loop loses its safepoint.
- **The call's frame push and origin store.** These matter only to a
  panic stack trace during the copy. The fast path cannot panic through
  a Fil-C check, and the origin is per function, not per call site
  (filc_amd64.pl:833-840).

A hardware fault on mapped memory, such as SIGBUS reading a
file-backed mapping past EOF, happens on both paths, with different
stack traces.

**Races.** The runtime reads bounds before the copy and aux after it;
the filter reads both before the copy. With concurrency, the fast path
is exactly a checked N-byte integer load from S followed by a checked
N-byte integer store to D. nanofil already emits that sequence for
`*(uN *)d = *(uN *)s` under the same check. So the fast path adds no
reachable state.
- **A concurrent pointer store to D** that installs D's aux after the
  filter reads it leaves that word with our bytes and the other
  thread's capability. That is the intval/capability tearing already
  allowed for an integer store racing a pointer store
  (`gimso_semantics.md` "Simplified Rules"). Accesses through the torn
  pointer are still checked against a real object's bounds.
- **A concurrent pointer store to S** after the filter's read: the
  copy carries bytes without lowers, as if the copy ran first.
- **A concurrent free** after the bounds test: the copy still
  completes, as the runtime's own note at `memmove_size_specialized`
  allows ("still safe to finish the memcpy"). Free does not unmap, and
  with no safepoint in the fast path the lower stays rooted. `munmap`
  of an mmap object remaps the range as anonymous read-write memory
  (filc_runtime.c:9930-9977), so neither path faults.
- **Aux before the copy has precedent.** filcc's own inline copy reads
  the aux base before it copies (`accessDataForOperand` before
  `RealMemmove`, FilPizlonator.cpp:7671-7672, 7882-7885).
- **No atomic boxes.** With aux null at the filter's read, no word of
  either object was in atomic mode then. A later atomic store races as
  it would with an integer access.

**Frame and checker.**
- D and S are heap or global lowers. Non-escaping locals cannot reach a
  call; they escape and become heap allocations, and no native stack
  address becomes a lower (campaign.md, M5). So the inline accesses
  cannot touch frame cells. That is 3a's existing trust, that only
  `%rbp`-relative operands reach the frame; nothing new.
- The sequence is part of the reference stream R, so the register
  allocator and the region checker treat it like any other code. Its
  internal labels and jumps are ordinary CFG edges. `slow` keeps the
  call, so the call is still a boundary on that path.
- Every opcode it uses (`test`, `cmp`, `sub`, `shl`, `mov`, `testw`
  with a memory operand, and `jcc`) needs an audited entry in the
  checker's effect table. Any that is missing is added with a fixture.

**Review.** Oracle checked every claim against the pin and found no hole
in the accepted set, the bounds equivalence or the race argument. One
blocker, the `shl` step above, is fixed. The text fixes are folded in:
the register list, scoping by symbol and the `_chk` route, panic
identity only against `--memcpy=call`, the hardware-fault caveat, and
the extra fixtures. glibc's `memcpy` and `memmove` were checked by
disassembling `libc.so.6666` at the pin: each pushes a frame, calls
`zmemmove`, and returns `dst` in `rdx`/`rcx`. `nanofil-cc` does not
parse `-fno-builtin` yet; mapping it to `--memcpy=call` is part of the
change.

**What is not claimed.** The filter does not inline any aux case, does
not change failure behaviour, and does not inline sizes above 16 or
non-constant sizes. A wider version that copies aux words inline, as
the pass's `emitOptMemmove` does with `FinishMemmoveSmall1–5`, needs
its own contract.

**Validation.**
- **Fail-first unit test.** `-O` on `memcpy(d, s, 8)` emits no call on
  the fast path and keeps the call on `slow`; `--memcpy=call` and
  non-`-O` keep today's output.
- **Runtime matrix (`tests/memcpy_small.c`, a difftest).** Run it
  against `--memcpy=call` and filcc. It covers:
  - N = 1…16, each with dst and src misaligned by 0–7 and overlapping
    in both directions;
  - null dst or src, one past the end, one byte too long, a pointer
    below lower, a read-only dst (string literal), a freed dst or src;
  - dst with aux (holds a pointer) in and out of phase, src with aux in
    and out of phase, and copying a pointer through `memcpy` then
    dereferencing it;
  - a defined `memcpy` in the module, which must be called;
  - `-fno-builtin`.

  Also covered:
  - `__builtin___memcpy_chk(d, s, 8, (size_t)-1)`, with and without
    `__memcpy_chk` declared;
  - a function as source, `(char *)main`, and `malloc(0)`;
  - a read-only string literal as source, which stays on the fast path;
  - a global holding pointers as destination;
  - a used result (`p = memcpy(...); p[n]`), including its bounds;
  - exact overlap `d == s`;
  - N = 0, N = 17 and a variable N, which keep the call;
  - an allocated function whose D and S live in callee-saved registers;
  - the pointer-through-`memcpy` case under `FUGC_SCRIBBLE` and
    `FUGC_VERIFY`.

  Output, panic text and exit status must be byte-identical to
  `--memcpy=call`. Against filcc, success output must match and a
  failing case must panic; the texts differ, because filcc's inline
  check fails through `filc_optimized_access_check_fail` and the
  runtime through `memmove_fail`.
- **Checker fixture.** The real filter sequence in an allocated function
  is accepted by `check_operands/4`. A planted `shl`/`jnz` variant, or
  one naming r10, is rejected.
- **Gates.** Snapshot changes are limited to `-O` default outputs that
  contain small constant copies. All Nix checks pass, and the bench
  gate covers lz4 `-1` and `-d`.

#### 7a: result

Implemented as contracted: `copy_filter`/`copy_join` actions around an
eligible call (`small_copy/5` in `filc_abi.pl`), expanded by
`copy_filter//7` in `filc_amd64.pl` when the copy choice is `inline`, the
`-O` default (`--memcpy=call|inline`, `NANOFIL_MEMCPY`). Without `-O`,
and in setjmp functions, the output is unchanged: the snapshot differs in
20 of 3306 outputs, all `-O` (5 programs in each of the four pinned `-O`
modes).

Tests:
- **Unit test `small_copy_filter`.** The filter appears in an allocated
  function, which the region checker accepts. Call mode, 17 bytes and a
  module defining `memcpy` keep only the call. It fails without the
  change.
- **`tests/memcpy.sh`.** 14 failing cases (dst or src with aux,
  read-only dst, freed dst or src, out of bounds on each side, null dst
  or src lower, a function as source, `malloc(0)`, the result's bounds),
  each at N = 1, 8, 9 and 16. Every case must give byte-identical stdout,
  stderr and status under `-O` and `-O --memcpy=call`, pids and
  addresses aside, and must trap exactly when filcc's build traps. It
  runs in the Nix check by default and under every `--registers` mode.
- **`tests/c/prog/memcpy-small.c`**, a progtest against filcc, also
  under GC stress. It covers every N from 1 to 16 at every pair of
  misalignments, copying and overlapping memmove in both directions
  (`d == s` included). It also covers pointers copied through `memcpy`,
  a global holding pointers as destination, holders made by a
  clang-built companion and copied whole and in part, a string-literal
  source, the result's bounds, and N = 0, 17, a variable N and
  `__builtin___memcpy_chk`.

Planted bugs:

| Plant | Caught by |
| --- | --- |
| Destination mask without the aux bits | `dst-aux` at all four sizes (the pointer survives where the runtime clears it) |
| Source mask 0 | `src-aux` and progtest (the copied pointer loses its capability) |
| Destination mask without READONLY and FREE | `readonly` at all four sizes |
| Each store right after its load | progtest, 790 overlapping moves wrong |
| `mov; shl $16; jnz` in place of the masked test | the region checker rejects it ("register operand translation check failed") |
| A copy register in r10 | the unit test |

A destination mask without the SPECIAL bits is not observable: special
objects have upper = lower, so the bounds test sends them to the call
first. The runtime has the same redundancy, and the bits stay as the
contract states.

filcc's own inline check, for a memcpy source below its lower,
panics through a failed assertion in `filc_optimized_access_check_fail`
("Should not be reached") rather than a safety error. That is a panic all
the same; `memcpy.sh` counts it as a trap.

Gate (7 trials, cpu 6), ratio to filcc -O2, time (instructions). `O-call`
is `-O --memcpy=call`, the previous default:

| Workload | `O-call` | `O` |
| --- | --- | --- |
| zlib -6 | 2.60 (4.36) | 2.60 (4.36) |
| zlib -d | 2.05 (3.48) 2.01..2.34 | 2.11 (3.48) 2.10..2.12 |
| bzip2 -9 | 2.14 (2.81) | 2.14 (2.81) |
| bzip2 -d | 3.56 (3.49) 3.55..4.02 | 3.73 (3.49) 3.72..3.76 |
| lz4 -1 | 3.37 (21.92) 3.15..3.42 | 2.44 (13.00) 2.18..2.53 |
| lz4 -9 | 4.03 (4.90) 4.00..5.19 | 3.93 (4.77) 3.89..3.94 |
| lz4 -d | 5.15 (16.82) 4.96..5.26 | 3.14 (8.50) 2.96..3.26 |
| lua int | 3.43 (2.94) | 3.43 (2.94) |
| lua tab | 3.23 (2.83) | 3.26 (2.83) |
| lua str | 1.60 (1.75) | 1.57 (1.75) |
| sqlite | 2.14 (2.17) | 2.13 (2.16) |
| geomean | 2.87 (4.26) | 2.67 (3.81) |

lz4 `-d` halves its instructions and lz4 `-1` loses 40%. zlib `-d` and
bzip2 `-d` run the same instruction counts and move by layout, as
before (item 3b's note on bzip2 -d).

### Where scalar frame traffic remains, and split float pools

Measured after 7a (cachegrind on the `-O` build with `as -g`, each `.s`
line's count joined with the class of the frame slot it touches, from
nanofil's own layout). Shares are of each workload's executed
instructions:

| Workload | Scalar homes left in the frame (with phi shadows) | Mostly in | Homes shared with `d` temps | Pointer address and lower slots |
| --- | --: | --- | --: | --: |
| bzip2 -d | 23.8% | `BZ2_decompress` 21.6% | – | 18.6% |
| lz4 -9 | 10.7% | `LZ4HC_InsertAndGetWiderMatch` 10.4% | – | 14.7% |
| zlib -6 | 6.1% | `longest_match` 5.5% | – | 22.3% |
| bzip2 -9 | 2.1% | `mainSort`, `mainQSort3` | 1.3% | 18.6% |
| lua int | 2.8% | `luaV_execute` | 16.0% | 19.7% |
| lua tab | 3.0% | `luaV_execute` | 15.6% | 20.1% |

Lua's 16% was in `luaV_execute`'s three hottest pooled scalar slots.
Each held hundreds of `w`/`l` temporaries and a few `d` ones (Lua
numbers), and one float alias makes a home ineligible (M6's rule, which
the checker keeps). So the allocating modes (`--registers=function`,
`operands`, `cells`) now lower with split pools:
`frame_slots:temp_slots/9` gives `s` and `d` temporaries a float pool,
and frame cells include it. The reference layout (no `-O`,
`--registers=stack` and `local`) keeps shared pools and is unchanged.
The snapshot differs in 75 of 3312 outputs, all in the three allocating
`-O` modes. Unit test `split_float_pools` fails when split pools behave
as shared.

Gate (7 trials, cpu 6), ratio to filcc -O2, time (instructions);
`O-memcpy` is `-O` after 7a:

| Workload | `O-memcpy` | `O` |
| --- | --- | --- |
| zlib -6 | 2.60 (4.36) | 2.60 (4.36) |
| zlib -d | 2.12 (3.48) | 2.07 (3.48) |
| bzip2 -9 | 2.14 (2.81) | 2.13 (2.78) |
| bzip2 -d | 3.74 (3.49) | 3.68 (3.49) |
| lz4 -1 | 2.40 (13.03) | 2.35 (13.03) |
| lz4 -9 | 3.94 (4.77) | 3.95 (4.77) |
| lz4 -d | 3.14 (8.41) | 3.15 (8.41) |
| lua int | 3.45 (2.94) 3.42..3.45 | 2.28 (2.54) 2.25..2.30 |
| lua tab | 3.29 (2.83) 3.21..3.30 | 2.15 (2.46) 2.10..2.16 |
| lua str | 1.59 (1.74) | 1.58 (1.73) |
| sqlite | 2.13 (2.16) | 2.15 (2.13) |
| geomean | 2.68 (3.81) | 2.46 (3.70) |

What is left for live-range splitting is the first two rows' pressure
and calls: `BZ2_decompress` keeps 22–26 homes live at once, and
`LZ4HC_InsertAndGetWiderMatch` keeps homes live across calls to small
functions, which item 4 removes. Pointer slots, at 15–22% everywhere, are
item 5b's.

### 3d. Live-range splitting: webs, not edge moves

#### Measured first (October 2026, after inlining became the default)

`bench/profile/split.py` estimates two ways of giving the homes 3a
leaves in the frame registers, on the marked build. One caveat applies
to every profile of the marked build: its marker labels come before the
stack check and split every region, so `allocated_stream/4` excludes
every function from 3a, and 3b and cells do nothing either. The marked
build is the stack reference with `-O`'s other passes. That is what an
allocator starts from, but cells already forward some of these loads in
`-O`, so the yields below overstate the gain. The estimate also models
homes approximately: it finds them by `%rbp` offset rather than from the
metadata, tracks whole words rather than halves, and leaves out
noreturn calls. It ranks the options; it does not predict the result. Both estimates and coverage.py's
colour by executed instructions (cachegrind), callee-saved registers for
values live across a returning call, and `r10`/`r11` for the others.
They admit only whole moves of a home, 3a's rule.

- **Whole homes** is what 3a does: one register for a home's whole life.
- **Loops** splits at natural loops of backward jumps, outermost first.
  Each loop colours the leftover homes it references with registers no
  home occupies inside it. A home pays one move per execution of each
  entry and exit edge it is live across, which is an upper bound, and is
  kept only if its traffic in the loop is larger.
- **Webs** splits each home into its webs: the connected parts of its
  live range, joined along the CFG edges it is live across. Webs are
  coloured instead of homes. A web needs no moves, because its home is
  dead wherever it meets another web.

| Function (workload) | Scalar home traffic | Whole homes | Loops | Webs | Homes → webs |
| --- | --: | --: | --: | --: | --: |
| `BZ2_decompress` (bzip2 -d) | 1.742G, 35% of the function | 47% | 48% (0 moves) | 59% | 559 → 5049 |
| `LZ4HC_InsertAndGetWiderMatch` (lz4 -9) | 3.774G, 49% | 70% | 68% (0.004G moves) | 84% | 152 → 663 |
| `longest_match` (zlib -6) | 2.163G, 35% | 92% | 84% | 93% | 40 → 185 |
| `luaV_execute` (lua int) | 1.032G, 29% | 99% | 99% | 100% | 220 → 4769 |
| `mainGtU` (bzip2 -9) | 0.894G, 33% | 84% | 36% | 98% | 21 → 368 |
| `mainSort` (bzip2 -9) | 0.675G, 34% | 82% | 98% | 99% | 58 → 557 |

On this build the loop estimate starts without 3a's whole-function
homes, so it loses to them where traffic lies outside loops (`mainGtU`).
Its assignments needed almost no edge moves. What they found is the same thing webs find, less completely. `frame_slots` packs
unrelated short-lived temporaries into a few hot slots (a median of 2
webs per home, up to thousands of webs in a large function), and 3a's
one register per slot cannot use a register that is free only where one
of those temporaries lives. Values that cross loop boundaries are not
the limit in any of these functions.

So item 3d is webs. Splitting with edge moves is item 3e and is
deferred. The loop estimate above colours only homes a loop references,
so it never spills a value that lives through a loop unused, and that
is the main thing edge moves buy. Counted directly in `BZ2_decompress`:
its four largest loops (2281 to 8654 instructions) have no homes live
through them unreferenced. Its third-hottest loop (245 instructions,
0.91G Ir) has 19 such homes and references only 7, and those 7 carry
0.19G of scalar traffic. A 92-instruction loop (0.23G Ir) has 18. Their
entries are rare, so spilling around them is nearly free. The ceiling
for 3e on bzip2 -d is therefore those loops' traffic, about 0.2–0.25G
(4%), on top of webs. 3e needs moves, landing pads for critical edges
and a checker that accepts inserted lines. It comes after 3d's result,
if the gate still shows the gap.

**Expected yield.** This is traffic moved from frame slots to registers,
over whole homes. It is an upper bound, because the estimate colours by
the real execution counts and the allocator by loop depth:

| Workload | Traffic moved | Share of the workload's instructions |
| --- | --: | --: |
| bzip2 -d | +0.20G | 3.4% |
| lz4 -9 | +0.53G | 4.0% |
| bzip2 -9 | +0.23G | 1.4% |
| zlib -6 | +0.02G | 0.2% |
| lua int | +0.01G | 0.2% |

That is less than bzip2 -d's 24% suggested. 41% of `BZ2_decompress`'s
scalar traffic (0.72G, about 12% of bzip2 -d) stays in the frame under
webs too. Most of it is pressure in the large loops, with a median of 21
homes live at once against 7 allocatable registers and none of them
unreferenced. Splitting cannot fix that part (3e reaches the small inner
loops, above). Memory operands for frame homes
(`addl -8(%rbp), %eax`, which removes the load but not the access) or
more allocatable registers would be needed, and both are instruction
selection.

Instructions barely move when a slot move becomes a register move. 3a's
lesson is that the gain is time: it cut the geomean 15% with flat
instructions, because store-to-load forwarding chains through frame
slots bound IPC. 3b's operand rewrite then folds many of the new
register moves. Expect a few percent of time on bzip2 -d and lz4 -9 and
nothing elsewhere. bzip2 -d's time is also layout-sensitive (step 3b's
result), so the result is judged against a padding sweep. At
`0230f1d` (`-O`, cells and inlining), `.skip N` before `BZ2_decompress`
for N = 0, 16, …, 112 gives the same 4.851G instructions (±0.0001G) and
cycles from 1.652G to 1.757G (6%), the median of 5 trials each, on cpu 6.
Legacy-decoder micro-ops move with them, from 0.76G to 0.88G. A
change inside that band is layout. To count as a gain, webs must move
the whole band.

Gate at `0230f1d` (7 trials, cpu 6, median ms, instructions): `-O`
against `-O --inline=none` is lz4 -9 488 against 639 (10.52G against
13.37G), lua str 398 against 416, sqlite 1360 against 1378, and equal
within noise elsewhere. This is the baseline 3d is measured against.

#### First: a home per temporary (`--registers=temps`), no checker change

The webs come from `frame_slots` pooling unrelated temporaries into one
home, the same kind of cause as the float pools. So before any new
trusted analysis, the layout stops pooling them: `temp_slots/9` with
pools `own` gives each `w`/`l` temporary its own home. 3a's per-home
allocation and checker then see each temporary's live range as a home,
and 3b and cells run unchanged. Only the layout changes, and it is not
trusted. The reference layout (no `-O`, `stack`, `local`) and the other
allocating modes keep their pools, and the snapshot's 4032 existing
outputs are byte-identical. The new `T.` mode adds 576.

Four versions were measured. bzip2 -d is the hard case: one function
of 55k instructions, bound by the op cache, whose cycles track
legacy-decoder micro-ops in every variant.

1. *Every temporary its own home.* This cut instructions everywhere
   (geomean 3.42 → 3.27), but bzip2 -d ran slower (gate 3.74 → 4.07,
   with a padding band of 1.70–1.91G against base's 1.65–1.76G).
   `BZ2_decompress`'s frame grew from 5.5 KB to 25.6 KB, and with 22
   values live at once, many homes stay in that frame, spread across
   it.
2. *A cap of 1024 own homes per function* kept `BZ2_decompress` pooled,
   but cost Lua its gain: `luaV_execute` is over the cap, and it gains
   because nearly every home gets a register, so its large frame is
   never touched.
3. *Two lowerings, frame-resident homes pooled.* If more than 256
   homes stay in the frame, the function is lowered again with those
   pooled, as split pools them, and placed first, near `%rbp`. This
   fixed bzip2 -d (band 1.65–1.81G against base's 1.59–1.82G, 4.550G
   instructions against 4.851G). But the homes that got a register
   kept their own slots, never touched, so frames grew 3.7× across
   bzip2 (`sendMTFValues` 0.9 → 20.5 KB), and deep recursion would
   reach the stack-overflow trap sooner. This version shipped opt-in in
   `d20067b`.
4. *Two lowerings, grouped by register (kept).* The second lowering
   pools every temporary by where the first allocation put it: those
   left in the frame together (placed first), and those given a
   register together with the others given the same register. Same-
   register temporaries never interfere, so 3a gives each shared home
   that register again. The frame then holds about one home per
   register in use plus the pooled remainder, as in cells mode. The
   first lowering only proposes the map (`regs_asm/6`'s map mode: 3a's
   allocator, no check, no operand rewrite), because its lines are
   dropped. Only the second, emitted stream is checked, by 3a's checker
   and 3b's, unchanged. Functions with at most 16 scalar homes (128
   bytes) keep one lowering and their own homes.

Frames under 4, across bzip2's main files: 31.9 KB in total against
29.6 KB for cells (1.08×; version 3 was 109 KB), median 208 against 160
bytes. `BZ2_decompress` is 5584 bytes against 5552, and bzip2 -d keeps
its instruction drop (4.559G).

Recursion depth before the stack-overflow trap (8 MiB stack, to 1%):

| Program | filcc -O2 | `-O` (cells) | `-O --registers=temps` |
| --- | --: | --: | --: |
| small recursive function (`1 + f(n - 1)`) | 173,056 | 74,240 | 65,024 (0.88×) |
| recursive function with ~20 temporaries | 65,024 | 34,560 | 34,560 (1.00×; 17,280 with a 256-home threshold) |
| Lua, Lua-level recursion | 499,712 | 499,712 | 499,712 |
| Lua, recursion through `pcall` (C) | 196 | 196 | 196 |

Lua's limits are its own (`LUAI_MAXSTACK`, and the C-call count), not
the machine stack. The small function is under the 16-home threshold:
its frame grows from 96 to 112 bytes. The threshold bounds any
function's growth at 128 bytes.

Gate (7 trials, cpu 6), ratio to filcc -O2, time (instructions), with
the trials' range of time ratios:

| Workload | `O` | `O-temps` | ranges |
| --- | --- | --- | --- |
| zlib -6 | 2.59 (4.21) 2.56..2.62 | 2.44 (4.02) 2.41..2.46 | apart |
| zlib -d | 2.04 (3.38) 2.01..2.25 | 1.96 (3.22) 1.94..1.98 | apart |
| bzip2 -9 | 2.06 (2.66) 2.05..2.12 | 1.99 (2.53) 1.99..2.00 | apart |
| bzip2 -d | 4.04 (3.40) 4.04..4.07 | 3.81 (3.19) 3.79..3.84 | apart |
| lz4 -1 | 2.27 (10.69) 2.16..2.33 | 2.22 (10.64) 2.15..2.29 | overlap |
| lz4 -9 | 2.99 (3.71) 2.89..3.01 | 2.56 (3.37) 2.53..2.69 | apart |
| lz4 -d | 2.77 (7.24) 2.72..2.92 | 2.76 (7.18) 2.70..2.91 | overlap |
| lua int | 2.26 (2.49) 2.25..2.67 | 2.14 (2.35) 2.12..2.15 | apart |
| lua tab | 2.09 (2.40) 2.09..2.13 | 1.99 (2.26) 1.98..2.04 | apart |
| lua str | 1.51 (1.63) 1.45..1.54 | 1.50 (1.61) 1.48..1.55 | overlap |
| sqlite | 2.06 (2.04) 2.05..2.11 | 1.98 (1.99) 1.98..1.99 | apart |
| geomean | 2.35 (3.41) | 2.24 (3.27) | |

bzip2 -d flipped against version 3's gate (3.66 → 3.78 there): `O`'s
binary, relinked, drew a worse layout (4.04), with the same instruction
count. That function's time is link layout, as above.

The instruction drop matches or exceeds the webs estimate (lz4 -9:
0.97G against 0.53G estimated; bzip2 -d: 0.30G against 0.20G), because
3b then folds the new register moves too.

**Costs.**

- *Compile.* `sqlite3.c`, user time, each run alone: cells 106.5 s,
  temps 138.3 s (+30%). By threshold: 0 homes 143.2 s, 16 138.3 s, 256
  126.2 s (but 2× depth loss on the 20-temporary function). The second
  lowering costs a backend pass on each function above the threshold.
  An explicit collection before every second lowering cost 4×, so it
  is done only for functions with more than 1024 homes.

  Then three cuts, each leaving every output byte-identical (the
  snapshot's modes, `sqlite3.c` in cells and temps). They are measured
  in `perf stat` user instructions, because user time on this compile
  varies by up to 8% between identical runs, and instruction counts by
  under 1%:

  1. Map mode runs only the allocation: no preflight, allocated stream,
     successors or check, since its stream is dropped. It also analyses
     only the lines a home can depend on: labels, control flow, calls,
     `lea` and lines with a memory operand. Every other line falls
     through and touches no home, so home liveness, interference, loop
     depths and references are unchanged; only the scratch and flags
     bits differ, and the allocation masks them off.
  2. The second lowering reuses the first's fused blocks and live
     ranges (`temp_slots/9` with pools `own(Groups, Ranges)`). The groups
     change only which slots the ranges share, and building the ranges
     was 6.3 s of the 7.0 s of frame layout.
  3. `body_analysis` and the allocator's references find the homes an
     access overlaps by 8-byte word (`halves/5`), not by an assoc lookup
     per byte offset. This is shared code, so cells gains too.

  | `sqlite3.c -O` | instructions | user (pinned, alone) |
  | --- | --: | --: |
  | cells at `77c1c56` | 1,749G | 106.5 s |
  | temps at `77c1c56` | 2,320G | 138.3 s |
  | cells now | 1,655G | 107 s |
  | temps now | 1,954G | 125 s |

  Temps is now 1.18× cells by instructions (1.17× by time), and 1.12×
  the cells compile at the start of this work. What remains is temps'
  own: the map pass, about 16 s (selecting the own lowering 3.2 s, line
  effects 1.4 s, the allocation 11 s), and the second lowering, 0.5 s.
  The map pass's cost is spread over all 1374 two-lowering functions
  (`sqlite3VdbeExec` is 2.3 s; the largest seven are 4.7 of 22 s). So
  the threshold is not the lever. Skipping the second lowering when it
  could save at most 16 homes against the split pools gave 1,977G
  against 1,986G at the time; thresholds of 24 and 32 homes gave 1,956G
  and 1,938G.
- *Memory.* With the 4 GB stack limit the `sqlite3.c` builds above
  use, peak RSS is 2.28–2.39 GB for temps against 1.46 GB for cells.
  (After cut 3, cells reads 1.83 GB with the same output and fewer
  instructions.) Under the default 1 GB limit, which the Nix checks
  use, cells at `77c1c56`, cells now and temps all peak at 2.28 GB and
  finish. So the difference is how far SWI lets its stacks grow between
  collections, not live state temps would have to re-key: garbage
  collection takes 7.1 s in temps against 6.5 s in cells. Temps fits the
  default stack.
- *Trust.* Nothing new is trusted. The map-only first pass is a layout
  choice whose lines are never emitted.

Fail-first: unit test `own_scalar_homes` fails when own pools behave as
split, and when `own(Groups)` ignores the groups; `temps_frame` (the
~20-temporary function's frame is no larger than cells') fails when the
second lowering is skipped. Under `-O --registers=temps` the difftests
and progtests pass, and one Nix check configuration runs them.

What remains for 3d (webs with a new checker) is the part temps cannot
reach without the frame growth: functions where pressure leaves many
homes in the frame. The second lowering pools those again, so
`BZ2_decompress` keeps 3a's limits there.

#### Temps as the `-O` default

Approved after the compile cuts above, as 1.17–1.18× today's cells and
1.12× the cells the budget was set against, with memory within the
default stack. `-O` now selects `--registers=temps`. `--registers=cells`
stays selectable. The snapshot's existing `-O` modes keep their explicit
`--registers` (cells in C. and I.), so their outputs are unchanged, and
T. guards temps. `nix/check.nix` runs one configuration on
`-O --registers=cells`, and the gate has an `O-cells` mode.

Gate on the switch (7 trials, cpu 6), ratio to filcc -O2, time
(instructions), with the trials' range of time ratios:

| Workload | `O` (temps) | `O-cells` |
| --- | --- | --- |
| zlib -6 | 2.43 (4.02) 2.38..2.48 | 2.60 (4.21) 2.54..2.61 |
| zlib -d | 1.92 (3.22) 1.80..1.95 | 2.02 (3.38) 1.93..2.06 |
| bzip2 -9 | 2.00 (2.53) 1.98..2.00 | 2.06 (2.66) 2.05..2.06 |
| bzip2 -d | 3.73 (3.19) 3.72..3.81 | 3.54 (3.40) 3.52..3.57 |
| lz4 -1 | 2.20 (10.63) 2.18..2.31 | 2.16 (10.70) 2.12..2.32 |
| lz4 -9 | 2.67 (3.37) 2.53..2.72 | 2.94 (3.71) 2.91..3.50 |
| lz4 -d | 2.81 (7.29) 2.72..2.89 | 2.83 (7.33) 2.74..3.17 |
| lua int | 2.12 (2.35) 2.12..2.14 | 2.26 (2.49) 2.25..2.26 |
| lua tab | 1.99 (2.26) 1.99..2.00 | 2.10 (2.40) 2.10..2.12 |
| lua str | 1.49 (1.63) 1.47..1.53 | 1.48 (1.64) 1.47..1.51 |
| sqlite | 1.99 (1.99) 1.98..2.00 | 2.06 (2.04) 2.05..2.08 |
| geomean | 2.24 (3.28) | 2.31 (3.42) |

bzip2 -d is the exception: 0.29G fewer instructions but slower in this
link, the reverse of the earlier gate (3.81 against 4.04). That function's
time follows its layout, not its instruction count (3d's padding
bands).

#### CPython's interpreter frame (measured for the next item)

CPython (`nanofil-python`, a1a5306) needs a 256 MB stack for
`test_isinstance`'s recursion, because `_PyEval_EvalFrameDefault`'s frame
is far larger than clang's 3,640 bytes. Measured on `Python/ceval.c`
preprocessed as `nanofil-cc` does (`-std=gnu23`, so `NANOFIL_STD=c23`),
by frame key, in bytes, with each kind's lower words counted with it:

| Frame part | plain | `-O --registers=stack` | `-O` (cells) | `-O --registers=temps` |
| --- | --: | --: | --: | --: |
| pointer pool (slots + lowers) | 1,486 + 1,486: 23,776 | 150 + 150: 2,400 | 2,400 | 2,400 |
| phi shadows (slots + pointer lowers) | 106 + 23: 1,032 | 295 + 172: 3,736 | 3,736 | 3,736 |
| local objects (64, with aux words and alignment) | — | 3,072 | 3,072 | 3,072 |
| stack-aux roots of those objects | — | 512 | 512 | 512 |
| scalar and float pools | 32 | 56 | 56 + 24 | 104 + 24 |
| callee-saved registers | — | — | 40 | 40 |
| header, thread, aux | 32 | 32 | 32 | 32 |
| **frame** | **24,880** | **9,808** | **9,872** | **9,920** |

Plain, the frame is the pointer pool: 1,486 pointer temporaries, each
with its lower word. `-O` removes 90% of them. It also places 64 heap
allocations in the frame as M5's local objects (zeroed payload and aux,
a stack-aux root each, within M5's 4096-byte per-function budget), and
its control flow has 295 phis against 106, 172 of them pointers against
23. What fills the `-O` frame is pointers and objects, not scalars:
shadows 38%, local objects and their roots 36%, the pointer pool 24%,
scalars 1%.

Temps' pooling neither helps nor hurts: its first lowering's 6,605 own
scalar homes (52,840 bytes) pool back to 13 homes, 48 bytes more than
cells' 7. The levers are elsewhere:

- *Phi shadows* each have a slot of their own, never shared, with a
  lower word for a pointer phi. Pooling shadows whose copies' lifetimes
  are disjoint, as the pointer pool already is, would address the
  largest part. A shadow's lower is a GC root, so this changes what the
  frame's roots are, and it needs review before implementation.
- *Local objects* are kept whole in the frame, payload and aux, with a
  stack-aux root each, and their storage is never reused. Clang turns
  most such objects into SSA values. Splitting an object whose fields
  are only loaded and stored whole into temporaries, or sharing storage
  between objects whose lifetimes are disjoint, would be middle-end
  work under M5's local-object contract, and needs its own review.
- *The pointer pool* is shared by liveness already.

A CPython workload would be the gate's most realistic interpreter. It
costs a nanofil build of CPython per mode (280 objects), against about
a minute for each of today's workloads. Candidates are a recursion-
heavy script and the `python.sh` workload's scripts, timed against the
filcc build that `nanofil-python` already makes. This is not added yet.

#### Contract (webs; approved, held while temps is measured)

**Mode.** `--registers=webs` is opt-in: frame cells (the current `-O`
default) with webs in place of whole homes. It becomes the default only
after a gate run where it wins time. `function`, `operands` and `cells`
keep their fixed maps, their checker and their snapshot outputs
unchanged.

**Allocator (untrusted, `amd64_regs.pl`).** It works from the shared
`body_analysis/4` liveness of the candidate homes:

- A home's webs are the connected components of the lines where one of
  its halves is live, or where the line accesses it. Two lines are
  joined along each CFG edge into a line where the home is live-in.
- Home eligibility stays 3a's, per home: a w/l home that is 8 apart
  from every other home and save slot, whose address no `lea` takes,
  and whose every access in the function is a substitutable move (3a's
  `substitute/3`). This matches the checker's preflight exactly (a
  `lea` has no memory effect, so a per-web rule would miss it, and a
  rejection is a compile error, not a fallback). Only the colouring is
  per web.
- A web of an eligible home is a candidate when it is not live at the
  function's entry and no 32-bit store in it leaves the high half
  live.
- Two webs interfere when one is written while the other is live, 3a's
  rule at web granularity. A web live across a returning call gets a
  callee-saved register.
- Webs are coloured greedily by loop-weighted references, as 3a colours
  homes.
- The output is the reference body with each access of a coloured web
  substituted by its register (`substitute/3` with a one-home map), plus
  3a's saves after the stack check and restores before every `leave`,
  for each callee-saved register any web uses.
- No other line is inserted. There are no moves and no new labels.

**Checker (trusted): value locations, not a map.** A new validator in
`amd64_regs_check.pl` that needs neither webs nor liveness. That keeps
the web computation and the colouring out of the trusted base: a wrong
partition can only produce a stream that the checker rejects.

1. *Shape.* The proposal pairs line for line with the reference body.
   Each line is identical to its reference line, or is that line with
   one home operand replaced by an allocatable register of the same
   width (`substitute/3` with a one-home map, for any allocatable
   register). 3a's preflight applies unchanged: the reference names no
   allocatable register and has no indexed `%rbp` operand, no `lea`
   takes the address of a substituted home or save slot, no line
   touches a save slot, nothing before the stack check is a label, a
   transfer or an access to a substituted home, and setjmp functions
   admit only identity. Two of 3a's `valid_map/3` rules apply too.
   They are not part of its preflight, and the checker must state
   both:
   - *Homes.* Every substituted home is an 8-byte home of the
     metadata, every description of it is `w` or `l`, and it is 8 apart
     from every other home and every save slot. Otherwise a write to
     one home's register would leave a reference write to an
     overlapping home's slot unaccounted for.
   - *Saves.* The saves are exactly `save(R, S)` for each callee-saved
     R that some substituted line names, in `callee_saved/1` order,
     with valid_map's slot conditions (integer, negative, 8-aligned,
     distinct, outside every home). They come right after the stack
     check, the matching restores come before every `leave`, and every
     `leave` is followed by `ret` (`allocated_stream/4`). The
     proposal must equal the stream rebuilt from the reference, the
     per-line substitutions and these saves.
2. *State.* At every point, for each location X (the home's slot, or
   one of `rbx`, `r12`–`r15`, `r10`, `r11`), the set of halves (home,
   low or high) whose reference value X holds. At entry every slot holds
   its own home's halves and no register holds anything. The analysis
   runs forward over the proposal's CFG. That CFG must be complete, as
   for 3a: every jump names a label of the body or the stack-overflow
   exit, and no line falls off the end. States meet at labels by
   intersection, unvisited blocks start at top, and the analysis
   iterates to a fixed point.
3. *Transfer.* For a line that writes bytes of home H at location X
   (the substituted register, or the slot for an unsubstituted access):
   - Halves the write covers: X holds them, and no other location does.
   - Halves the write only partly covers: X keeps each one only if it
     held it before, since the other bytes are unchanged in both
     streams. No other location holds them.
   - A 32-bit write to a register zeroes its high half, so X no longer
     holds H's high half. A 32-bit store to the slot keeps it.
   - A register write also takes from X every other home's halves.
   - Halves the write does not touch are unchanged in every location
     (for example H's high half under a byte write to its register).

   A `call` takes everything from `r10` and `r11`, and a restore takes
   everything from its register. No other line can change a home slot
   or an allocatable register (shape and preflight).
4. *Obligation.* Every read of a half of home H at location X requires
   X to hold that half before the line: a substituted read from the
   register, or an unsubstituted read from the slot.
5. *Why it suffices.* Lines that are identical in both streams read
   identical operands. The exceptions are home reads, and the
   obligation makes those equal. So by induction along any execution
   path, every non-home location (scratch registers, flags, non-home
   memory, control) is equal in both streams at every corresponding
   point. The must-analysis' fixed point covers loops. The callers'
   registers are restored before every `leave` (the *Saves* rule).
   Homes do not escape, the same trust as 3a, and no reference line
   touches a save slot. So the only state that differs is home slots,
   save slots and allocatable registers, and nothing outside the
   function reads the first two.

The validator accepts every fixed-map stream that 3a's checker accepts:
a fixed map is one web per home. A unit test runs it on 3a's outputs for
the regs fixtures and a corpus. It replaces nothing yet: the fixed-map
modes keep their checker.

**3b and cells.** `operand_lives/4` assumes A is the reference with
substitutions and saves inserted, and a webs stream is exactly that. The
operand rewrite and `check_operands/4` therefore run unchanged; neither
reads the map (`region_end` compares `rbx` and `r10`–`r15` at every
boundary whatever the map). Cells are unchanged too. `regs_mode/3` lists
every scalar slot as a cell, mapped homes included, and `valid_cells`
excludes only locals, wide and save slots. So the slot webs of a split
home are cells, which is sound because cells compare A against B. This
corrects 5a's text, which says cells stay apart from mapped homes. No
code does that, and none needs to.

**No new runtime or GC assumption.** Only `w`/`l` homes move, as in
3a. Pointer payloads, lowers and every GC-visible word stay where they
are. No trap, check or call changes. The runtime assumptions are 3a's:
callees preserve callee-saved registers, only `%rbp`-relative operands
reach homes, homes do not escape, and `instruction_effects/2` is
audited. The trusted code does grow by this validator, which replaces
3a's checker in this mode. Under `--checks=reuse`, later accesses rely
on M7 check evidence about values that live in homes, so a validator
bug there would be a memory-safety bug and not only a wrong result.
That is why its fixtures follow 3a's in full.

**Validation.**

- Fail-first fixtures for the validator, each rejected and each failing
  when its rule is removed:
  1. Another home written into the same register between H's write and
     its read.
  2. H written in `rbx` on one arm and `r12` on the other, then read
     from `rbx` after the join. The meet must intersect.
  3. A `movl` to H's register, then a `movq` read of H. The high half
     is zeroed.
  4. H in `r10` across a call.
  5. A read of H's slot after its last write went to a register (a
     stale slot).
  6. A loop whose back edge carries H in the slot while the head reads
     it from `rbx`. The fixed point must not start from "held".
  7. A byte store to H's slot, then a read from its register.
  8. A substituted home whose address a `lea` takes.
  9. A substitution in a setjmp function.
  10. A substitution that is not of the same width.
  11. A callee-saved register used but not saved, and a save missing
      a restore before one of two `leave`s.
  12. A substituted home overlapping another home or a save slot, and
      one with a `d` description.
  13. A read from a register at entry with no write before it.
  14. A byte write to H's register, then a read of H's slot.
  15. 3a's rejecting fixtures for the rules webs keeps (a `movq`
      immediate outside imm32, a call to a body label, a write before
      the stack check), run against the new validator.
- Accepted fixtures: the same home in two registers in disjoint webs, a
  web left in the slot between two register webs, and every 3a
  fixed-map fixture.
- Fail-first allocator tests (unit, through the public `regs_asm/6`):
  a pooled slot whose two temporaries need different registers gets two
  webs, where whole homes gives it none; and a home with a `lea` in one
  web stays in its slot in every web, rather than failing the check.
- Snapshot: every existing output identical, plus a new `W.` mode for
  `-O --registers=webs`. Difftests, progtests and one Nix check
  configuration run under webs, and then all twelve checks.
- Gate: `O` against `O-webs`, 7 trials. A `.skip N` sweep before
  `BZ2_decompress`, N from 0 to 112 in steps of 16, runs in both modes,
  with cycles, instructions and legacy-decoder micro-ops
  (`de_src_op_disp.decoder`). If webs moves the whole cycle band down,
  that is a gain. If the bands overlap, only the instruction count
  moved.
- Compile time: `sqlite3.c` with `-O --registers=webs` within 10% of
  `-O` (105.0 s user, 1.46 GB peak RSS). Over budget, the allocator caps
  the webs it colours per function. That is a choice of the untrusted
  allocator; the checker is unchanged.

### 8. A cheap middle end

Constant folding and propagation, local value numbering of pure
operations, and dead-code removal on unchecked IR, validated by the
existing refinement checks. Expected: small and unmeasured; constant
moves are 3–11% today, partly removed by immediate operands (M6) and
item 3. Last because the profile shows little to gain yet.

#### 8: result (`--simplify=full`, the `-O` default)

Re-profiled at `2f960d1` first. The shares were still those of
`04c7e7c` (checks 16–40%, pointer temps and lowers 18–30%, calls
11–14% and 36–41% in lz4 `-1`/`-d`, selection 4–16%, copies 4–14%,
ops 4–19%). Of the user's four candidates:

- **Inlining what the inliner refused.** `2ce8b0f`'s punned-union
  promotion already inlines lz4's `LZ4_isLittleEndian` chain. What lz4
  still called was `LZ4_NbCommonBytes`: 105 instructions, over the
  size limit, but 17 once its `isLittleEndian` branches fold. So this
  needed folding inside the inliner, and it is part of item 8.
- **Strength reduction.** Multiplies, unsigned divides and remainders
  by 2^k are rewritten here (one rule each); indexed addressing is the
  backend's and stays open.
- **Copies and zero extensions.** An `ext` of a value that is already
  narrow (a narrow load or extension, the `fits/2` table) becomes a
  copy, and copies of constants propagate.

`src/simplify.pl` runs after `copy`, before `local_storage`, on each
strict-SSA function without `setjmp`:

1. A dominator-tree walk folds constants through interp.pl's own
   `alu/4` (so folding is the interpreter's arithmetic). It applies
   identities, strength reduction, booleans and negated compares, and
   drops narrow `ext`s. It numbers pure operations, scoped to the
   dominator subtree (a pointer plus a constant only within its
   block, below), and folds constant branches. Up to three rounds
   run while a branch folds.
2. Unreachable blocks are pruned and trivial phis removed (copy.pl's
   substitution and `copy_reps`).
3. Dead pure definitions and phis are removed. Loads, stores, calls,
   allocations, divisions that can trap, and getter copies of globals
   never are.
4. Blocks merge: an empty block is bypassed, and a block is appended to
   its only `goto` predecessor. Joins with phis and over 64 edges are
   left alone, which keeps the pass linear.

With `--simplify=full`, inlining's second round takes callees that are
already promoted, copied and simplified (`inline_simplified`,
inline.pl's `prepared/3`). That is what inlines `LZ4_NbCommonBytes`.

**Safety.** The pass sees unchecked IR, before pizlonation. It removes
or shares only pure operations, so no check, trap or trap reason
changes. Polls are placed afterwards by pizlonation's rule (every edge
to an earlier block), so every cycle still polls. The Oracle review
found one blocker: a stale merge entry produced an invalid source
context when merges ran out of block order. It was fixed with a
regression test. Three large-function costs were also fixed: a
quadratic dead-phi scan, bypasses into large joins, and a phi chain
bounded at depth 1000. Validation: difftest refinement over every suite
corpus (fixtures, `gen.pl` seeds 1–4, backend, float, `filc/*.ir`,
`c/*.c`) with `NANOFIL_SIMPLIFY=full`; progtest, also under GC stress;
ABI+GC. The Nix check runs the difftest, ABI+GC and program steps once
more under `-O --simplify=full`. The default output is
snapshot-identical.

**One rule came from measurement.** With every pure operation numbered,
bzip2 `-d` ran 3.11× instead of 2.40×: 4.43G → 4.09G instructions,
but 1.08G → 1.39G cycles. Disabling numbering alone restored the cycles
(on `decompress.c` alone: 1.074G, against 1.293G with numbering). Only
numbering a pointer plus a constant mattered. The likely reason
(not traced to single moves) is that sharing field addresses in
`BZ2_decompress` keeps pointers and their capabilities live across its
state machine. The hottest instructions became frame-slot moves, and
store-to-load forwards fell from 317M to 190M while failed forwards
rose from 51M to 76M. Recomputing such an address costs one add, which
the backend folds into the access.

Two rules were tried. Never numbering a pointer plus a constant (s3)
gave `decompress.c` alone 1.071G cycles and 4.32G instructions, and it
fixed bzip2 `-d` on the gate (3.14 → 2.36). But it gave back part of
the other workloads' gain (Lua int 1.81 → 1.94, bzip2 `-9` 1.75 →
1.83; geomean 2.01 against 2.04). Numbering it only within its block
(s4, adopted) keeps the local sharing. `decompress.c` drops to 4.21G
instructions, and its cycles stay at `-O`'s. On a 3-trial gate while
swa was loaded, s4 was at or below s3 on every workload, 2.09 (2.89)
against 2.13 (2.91); `-O` was 2.28 (3.21) in that run.

**Gate.** Quiet (7 trials, cpu 6) for `-O` and the first two rules; the adopted
rule (s4) only in the 3-trial run while swa was loaded, so its time
column is noisier and its absolute ratios run higher (that run's `-O`
geomean was 2.28 (3.21), not 2.14). Time (instructions) against filcc
`-O2`:

| Workload | `-O` | all numbered | s3: never p+const | s4: p+const in block (loaded) |
| --- | --: | --: | --: | --: |
| zlib -6 | 2.45 (4.08) | 2.27 (3.84) | 2.37 (3.98) | 2.79 (3.92) |
| zlib -d | 2.01 (3.18) | 1.93 (3.02) | 1.89 (3.03) | 1.87 (3.03) |
| bzip2 -9 | 1.98 (2.52) | 1.75 (2.31) | 1.83 (2.38) | 1.93 (2.33) |
| bzip2 -d | 2.42 (3.11) | 3.14 (2.87) | 2.36 (2.99) | 2.54 (2.92) |
| lz4 -1 | 2.19 (10.84) | 2.24 (10.44) | 2.11 (10.45) | 2.47 (10.22) |
| lz4 -9 | 2.41 (3.07) | 2.15 (2.65) | 2.09 (2.65) | 2.36 (2.65) |
| lz4 -d | 2.69 (6.82) | 2.62 (5.36) | 2.59 (5.37) | 2.71 (5.35) |
| lua int | 2.14 (2.35) | 1.81 (1.81) | 1.94 (1.87) | 1.78 (1.87) |
| lua tab | 2.03 (2.26) | 1.74 (1.78) | 1.85 (1.82) | 1.72 (1.82) |
| lua str | 1.49 (1.61) | 1.43 (1.53) | 1.45 (1.54) | 1.51 (1.53) |
| sqlite | 1.97 (1.99) | 1.88 (1.92) | 1.90 (1.94) | 1.80 (1.93) |
| geomean | 2.14 (3.23) | 2.04 (2.87) | 2.01 (2.92) | 2.09 (2.89); loaded `-O` 2.28 (3.21) |

The instruction columns do not depend on load. s4's are within 1% of
"all numbered" except Lua (1.87 against 1.81) and bzip2 `-d` (2.92
against 2.87). In the loaded run s4's time geomean is 0.92× that of
`-O`; in the quiet runs s3's is 0.94× and all-numbered's 0.95×.

`inline_simplified` is worth its cost. Without it (plain inlining,
then simplify) the geomean was 2.05 (2.93), against 2.02 (2.87) with
it. lz4 `-d` falls from 6.39× to 5.36× the instructions. lz4hc's
`LZ4_count`, `countBack` and `countPattern` are still calls; their
caller `LZ4HC_InsertAndGetWiderMatch` is probably over the growth
limit (not checked).

**Profile** (`bench/profile.py` with s3's rule, billions of instructions, `-O` →
`-O --simplify=full`): zlib `-6` 8.03 → 7.82, bzip2 `-9` 11.79 →
11.12, bzip2 `-d` 4.45 → 4.28, lz4 `-9` 8.79 → 7.60, lz4 `-d` 0.49 →
0.39, Lua int 2.78 → 2.22, tab 2.18 → 1.76, str 5.35 → 5.12, SQLite
21.73 → 21.34. The savings come from selection (lz4 `-9` 1.31 → 1.06,
Lua int 0.44 → 0.25), ops (bzip2 `-9` 2.29 → 1.93, Lua int 0.52 →
0.31) and copies (lz4 `-9` 1.24 → 0.90, Lua int 0.26 → 0.13). Checks
are unchanged except in lz4 `-d` (0.06 → 0.03), whose newly inlined
callees' accesses fold or disappear (not traced per access).

**Compile time.** `-O cc sqlite3.i` on one core takes 124.4 s user
without simplify and 125.8 s with it (+1%). The pass costs 7.1 s of the
middle end's time on sqlite3.ir, and `inline_simplified` 1.1 s more.
Less code reaches the backend, which wins most of that back. On lz4.c,
3.2 s becomes about 4.4 s.

**The `-O` default** (decided by the orchestrating thread, after the
opt-in commit): 6–8% of time and 10% of instructions on the gate, for
about 1% more compile time on SQLite, and less on lz4.c (40.0G
instructions to compile against 40.6G without it). `--simplify=none`
stays selectable (NANOFIL_SIMPLIFY=none), and the Nix check keeps its
difftest, ABI+GC and program steps under `-O --simplify=none`. The
snapshot spells out `--simplify=none` for its `-O` modes, so those
outputs and plain mode's stay identical. The zlib, bzip2, Lua and
SQLite checks pass in every configuration with it on.

### 9. Phi shadows shared by position (frame size) — contract (approved, A)

Measured first (`_PyEval_EvalFrameDefault`, item 3d's CPython table):
phi shadows are 38% of the `-O` frame, 295 shadow slots and 172 shadow
lowers (3,736 bytes), because every phi has a shadow of its own. Its
6,078 blocks have at most 7 phis each, and at most 4 pointer phis.
Shadows shared by their phi's position in its block would need 11 slots
(88 bytes), and the frame would go from 9,920 to about 6,270 bytes.

**What a shadow is.** An edge into a block with phis is the parallel
copy `edge_moves//4` (filc_amd64.pl): `phi_reads//3` stores each
incoming value into its phi's `shadow(D)` (and, for a pointer phi, the
value's lower into `lower(shadow(D))`); then `phi_writes//2` loads each
shadow into its phi's home `tmp(D)` (and `lower(tmp(D))`); then the
edge's pollcheck, if it has one, and the jump. A shadow is written and
read only there. Between an edge's first shadow store and its last
shadow load there is no call, poll or other safepoint, and no access to
another block's shadows.

**The change, layout only.** In the allocating modes (`function`,
`operands`, `cells`, `temps`), a block's phis are numbered in phi order
within three classes: `int` (`w`, `l`), `p` and `float` (`s`, `d`). The
`i`-th phi of class `C` in its block uses the plain slot
`shadow_slot(C, i)`, and the `i`-th pointer phi also uses the root
`lower(shadow_slot(p, i))`. Only a temporary that is a phi destination
once in its function shares. The validator already requires one
definition per temporary and rejects long double phis. Each
function then has, per class, as many shadow slots as its largest block
has sharing phis of that class, and as many shadow roots as its largest
block has sharing pointer phis. `frame/6` (filc_abi.pl) adds
`shadow(D) -> shadow_slot(C, i)` and `lower(shadow(D)) ->
lower(shadow_slot(p, i))` to the frame's aliases, as `tmp(N) ->
storage(...)` already are. It shares only when the function has no
setjmp sites and its pools are not `shared` (stack and local layouts
use `shared`), since a placement cannot undo a frame already built.
Emission is unchanged: it stores to and loads from `shadow(D)`, and the
layout resolves the alias. The reference layout is unchanged and
selectable: no `-O`, `-O --registers=stack` and `local` keep one shadow
per phi, byte-identical. A function that calls setjmp keeps one shadow
per phi too. Its snapshot payload names each shadow key, and
setjmp/longjmp copy all of the frame's lowers by index; sharing would
stay consistent there, but excluding these functions is simpler.

**Why the parallel copy is preserved.** Two phis of one block have
different slots: different classes, or different indices within a
class. So an edge copy's stores never overwrite each other, and each load
reads its own phi's incoming value, as now. Incoming values are read
from homes (`tmp(E)`, `lower(tmp(E))`), never from shadows, so swaps,
self-loops and a phi fed by another phi of its block behave as today.
Each phi has one pair per predecessor (ir.pl's `valid_phi`), so every
load in a copy follows its store in the same copy. Phis of different
blocks may share a slot. A shadow's value is live only from its store
to the load in the same edge copy, and copies are never interleaved: a
branch with copies on both arms emits them one after the other,
`branch(v, L, L)` included. So a later edge's store never meets a live
value.

**GC roots: kept, fewer, never a non-lower.** Shared shadow lowers stay
in the root area (`lowers[]`), zeroed at entry by `zero_roots` with the
rest before the frame is pushed, and are counted in the origins' root
count, which is the frame's own `length(Roots)`. FUGC marks the object
of each non-null `lowers[i]` below the count (filc_runtime_inlines.h),
and requires nothing else of a root slot between safepoints. Stack-aux
roots are found from the end of the array (`end = num_lowers -
has_setjmps`, `begin = end - num_stack_auxes`, filc_runtime.h), and the
shadow roots come before them, so fewer shadow roots only move that
suffix. A shadow root is
written only by `phi_read(p, ...)`, from the incoming pointer's lower
(`lower_reg_load//3`: the value's lower slot, or 0 for a constant). So
every root word is always null or a lower this frame stored. At the
pollcheck after an edge copy, the shared root holds the same lower as
the phi's own `lower(tmp(D))`. At any other safepoint it may hold a stale
lower from an earlier copy, as today's per-phi shadow roots do, since
none is ever cleared. The frame may keep fewer stale objects alive than
before, never different kinds of words. The `shadow_slot(C, i)` words
themselves, a pointer's address word included, are plain frame words,
never roots, as the shadow words are now.

Not proposed (B): taking shadow lowers out of the root area entirely,
since no safepoint separates their store and load. That is a root
reduction. It would rely on three things: no safepoint between a
shadow lower's store and its load, FUGC scanning a running thread's
frame only at its safepoints, and the object being reachable from some
other root at every safepoint. That is the principle clang's Fil-C uses
for values in registers, but no checker verifies the first: a later
helper call inside a phi copy would break it silently. It would save 4
root words (32 bytes) in CPython's frame. Oracle's review recommends A;
B would first need a mechanical check that no call falls inside an edge
copy, and its own review.

**The no-safepoint condition is checked, not argued.** `edge_moves//4`
builds each edge's parallel copy and refuses to emit it unless every
line is a move: `mov`, `movabs` of an immediate, or `lea` of a
rip-relative address. Any call, poll, helper, trap or jump inside a copy
is a compile error ("a phi copy contains a possible safepoint"), in
every mode, so a later change cannot put a safepoint between a shared
shadow's store and its load without being stopped. The register checker
then sees the copy's moves, and it refuses a scratch register for a
shadow live across a call (`shadow_across_poll` in
tests/regs_check.pl).

**What the checkers see.** Nothing new is trusted. The register
checker and frame cells work by slot offset. A shared shadow slot is
one home whose classes are its phis' classes. Separating the classes
keeps each home eligible exactly when its phis are (only `w`/`l` homes
are); a mixed integer and float slot would be refused by the checker,
which requires every class of a home to be `w`/`l`, not miscompiled.
`placed_lines` lists each shared shadow slot once, with the union of its
classes, grouping its phis by offset. Cells are already deduplicated by
offset. A `w` and an `l` phi sharing a slot leave only a `w` value's
dead high half behind, as uninitialized frame words do now.
`own_frame_limit` counts only scalar storage, so temps mode's threshold
is unaffected.

**Validation.**
- Fail-first unit test (`shared_shadows`): a function with two
  phi blocks has as many shadow slots as its larger block, not the sum.
  It fails when the layout gives every phi its own shadow. It also
  asserts that the origin's root count, `zero_roots(N)` and the placed
  `lowers[]` agree.
- Fail-first fixture: one temporary as a phi destination in two blocks,
  beside another phi in each, so the two positions differ. Plant:
  share it anyway. The difftest must fail.
- A plant for each exclusion, each caught: dropping the
  multiply-defined-destination exclusion, and dropping the setjmp
  exclusion. If a plant gives correct code, the report says so, and
  says which test catches the layout change.
- A plant of a call inside an edge copy, refused by the checked
  condition above.
- Fail-first difftest and progtest with swaps (`a, b = b, a` phis in a
  loop), a pointer phi whose incoming value is another phi of the same
  block, `branch(v, L, L)` into a phi block, and a selected branch whose
  arms enter two phi blocks that share slots. Plant: number all of a
  block's phis 0. The tests must fail, then pass once the plant is
  reverted. They run in all five allocating modes (`function`,
  `operands`, `cells`, `temps` and the `-O` default), not only `-O`.
- A register-checker fixture where a shared shadow is mapped to `r10`
  or `r11` on an edge that has a poll.
- GC stress: `run-c.sh gc pointer-effects` and progtests under
  `FUGC_SCRIBBLE=1 FUGC_VERIFY=1`, with pointer phis on polled back
  edges, and a function with both nonescaping locals (stack-aux roots)
  and pointer phis, since fewer shadow roots move the stack-aux suffix.
- Snapshot: only the allocating `-O` modes' outputs (F., P., C., I.,
  T.) change; `cc`, `compile`, O. and `local` outputs are byte-identical.
- The ten-workload gate (instructions should not move; frame offsets
  shrink), bzip2's and SQLite's frames, the 14 Nix checks, and CPython
  (`nanofil-python`, on chapel): `_PyEval_EvalFrameDefault`'s frame,
  and the recursion depth of `test_isinstance`'s
  `test_infinitely_many_bases` case at a fixed stack, before and after.

**Review (Oracle, October 2026): sound with fixes; A, not B.** It
confirmed from the code that the edge copy has no safepoint inside, that
the GC needs root words to be null or lowers and nothing more, that the
origins' count and the stack-aux suffix stay consistent, and that the
setjmp exclusion is sufficient. Its one blocker was a phi destination
defined in two blocks, now excluded from sharing above. Its validation
additions are in the list above.

#### 9: result

Implemented as written (`efd378c`). Frames under `-O` (temps), before
and after:

| Frames | before | after |
| --- | --: | --: |
| CPython `_PyEval_EvalFrameDefault` | 9,920 | 6,272 |
| bzip2's 108 functions: total / median / largest | 31,872 / 208 / 5,584 | 23,568 / 192 / 1,296 |
| SQLite's 3,130 functions: total / median / largest | 794,080 / 224 / 5,504 | 685,376 / 208 / 1,488 |

bzip2's output is byte-identical, and so is everything outside the
allocating `-O` modes: 347 of the snapshot's 4728 outputs differ, all
in F., P., C., I. and T.

CPython's test_isinstance case (test_infinitely_many_bases:
`__getattr__` calling `self.assertEqual` through C), levels reached
before the stack-overflow trap. Since `5d084c76f` the check's interpreter
runs on a 256 MB fiber, which ignores `ulimit -s`, so the after build was
measured with that fiber's size patched to the same 8 and 16 MB that bound
the before build's main stack:

| Stack | before | after |
| --: | --: | --: |
| 8 MB | 650 | 940 |
| 16 MB | 1,310 | 1,880 |

That is 1.45× deeper, about 12.8 KB per level before and 8.9 KB after.
The 4,997 levels the test reaches before Python's RecursionError need
about 64 MB before and 45 MB after, so 256 MB has room either way.

Gate after sharing (7 trials, cpu 6), ratio to filcc -O2, time
(instructions), with the trials' range of time ratios:

| Workload | `O` (temps) | `O-cells` |
| --- | --- | --- |
| zlib -6 | 2.48 (4.08) 2.39..3.50 | 2.51 (4.20) 2.47..2.56 |
| zlib -d | 1.91 (3.20) 1.84..1.96 | 2.02 (3.39) 1.90..2.04 |
| bzip2 -9 | 1.99 (2.52) 1.98..1.99 | 2.06 (2.66) 2.05..2.32 |
| bzip2 -d | 2.39 (3.11) 2.38..2.40 | 2.73 (3.44) 2.73..2.74 |
| lz4 -1 | 2.12 (10.62) 2.05..2.22 | 2.11 (10.71) 2.08..2.25 |
| lz4 -9 | 2.67 (3.41) 2.54..2.68 | 3.05 (3.69) 3.03..3.05 |
| lz4 -d | 2.86 (7.29) 2.81..2.93 | 2.89 (7.34) 2.81..2.94 |
| lua int | 2.13 (2.35) 2.13..2.13 | 2.29 (2.49) 2.28..2.29 |
| lua tab | 1.99 (2.26) 1.98..2.00 | 2.15 (2.40) 2.14..2.53 |
| lua str | 1.51 (1.62) 1.48..1.55 | 1.50 (1.63) 1.47..1.52 |
| sqlite | 1.97 (1.99) 1.96..1.98 | 1.98 (2.04) 1.97..1.98 |
| geomean | 2.15 (3.27) | 2.26 (3.42) |

Most rows are within noise of the switch's gate. bzip2 -d is the
exception, and most of the geomean's change from 2.24: 3.73 to 2.39
under temps and 3.54 to 2.73 under cells, while its instruction ratios
barely move (3.19 to 3.11, 3.40 to 3.44). Its time follows its layout
(3d), and BZ2_decompress's frame, the 5,584-byte largest, shrank most.

The plants, each restored afterwards:

- Numbering every phi of a block 0: the shadows.ir difftest fails
  (`swaps` and `twice` return other values), and so does
  `shared_shadows`.
- No sharing at all: `shared_shadows` fails.
- The original `twice` used the same destination in two blocks.
  Dropping the exclusion produced duplicate `shadow(t)` keys. The
  validator now rejects that input, so `twice` uses distinct names.
- Dropping the setjmp exclusion: `shared_shadows` fails, on the layout.
  The code stays correct: `run-c.sh setjmp` and the setjmp progtests
  pass under GC stress. As Oracle found, setjmp/longjmp copy all of the
  frame's lowers by index, and the snapshot of a dead shadow is
  harmless, so this exclusion is for simplicity, not safety.
- A call in `phi_writes`: every compile with a phi is refused ("a phi
  copy contains a possible safepoint").
- `shadow_across_poll` expected to pass: the register checker refuses
  it, so the regs_check test fails.

### 10. Compile time of `-O` (October 2026)

Whole-package builds use plain mode, partly because `-O` took about 3×
plain's compile. Measured in `perf stat` user instructions (time varies
by up to 8% between identical runs; instructions by about 1%, mostly
garbage collection), with `NANOFIL_STACK_LIMIT=4000000000` as the
bench and SQLite builds use.

Where `-O` spends it on `sqlite3.c` (a loaded run, seconds): emission
151 of 269 (plain: 33), the middle end 65 (promote 20, simplify 17,
inline 16, copy 10), the frontend about 30. `-O --registers=stack` is
1026G instructions against 2100G for `-O`, so temps' allocation and its
two translation checkers are about half of `-O`'s compile.

**Output-identical cuts** (snapshot byte-identical each time):

1. `89f557c`, the backend's checks and scans. The register preflight
   tests each operand once, and `mapped_overlap/3` returns at once on an
   empty map. `home_facts/6` checks the store form before computing
   effects, and `forget/3` and `single/2` build no assoc they don't
   need. cfg's `temps/2` walks values instead of using `findall/3`; it
   runs in every pass's strict-SSA and liveness checks.
   `sqlite3.c -O` 2100.5G → 1975.5G (−6.0%), plain 660.5G → 651.6G;
   `lz4.c -O` 40.00G → 38.19G, plain 18.00G → 17.77G.
2. `dcd7f4c`, each analysis once per pass. Promote computed
   `def_counts/2` and `address_temps/2` three times per function, and
   local storage and the inliner's callee test recomputed them too.
   `promotable/4` returns them for `strict_ssa/4`, `promote_roots` and
   escape's `alloc_classes/4`. The middle end on `sqlite3.ir` went from
   522.3G to 500.8G, but end to end only 1995.7G → 1992.9G
   (`sqlite3.c -O`) and 29.84G → 29.60G (`lz4.c -O`), within noise.
   Sharing the CFG across passes (copy and simplify see the same one)
   would reach about 1 s more; not done.

What remains is flat: the top predicate in emission is under 5%, and
most of the rest is the translation checkers, which stay.

**Rejected: one lowering for temps' large functions.** Skipping the
second lowering for functions with over 16 homes would save 14%
(`sqlite3.c -O` 1799G against 2100G). But it changes frames, and 3d
measured the recursion depth before the stack-overflow trap halving on a
function with about 20 temporaries. The orchestrating thread decided
against it.

**`--registers-limit=N`, opt-in.** A function of more than N checked IR
instructions is emitted by the reference (stack) emission under temps
(`filc_amd64.pl`'s `item_placed_lines/6` for `temps(N)`;
`NANOFIL_REGISTERS_LIMIT`). Sizes in `sqlite3.c`: 3106 functions, 218k
instructions; 10 over 1000, 3 over 2000, 2 over 4000
(`sqlite3VdbeExec` 8352, `yy_reduce` 4472). `BZ2_decompress` is 5186.

| Limit | `sqlite3.c -O` compile | gate instructions (geomean) |
| --- | --: | --: |
| none | 1992.9G | 2.89 |
| 4000 | 1890.7G (−5.1%) | 3.14 |
| 2000 | 1872.1G (−6.1%) | 3.16 |
| 1000 | 1821.8G (−8.6%) | 3.16 |

`lz4.c` has no function that large: 38.09G against 38.03G at any limit.
The gate (3 trials, swa loaded, so times are indicative only; the
instructions do not depend on load), ratio to filcc `-O2`, time
(instructions):

| Workload | `-O` | limit 1000 | limit 2000 | limit 4000 |
| --- | --: | --: | --: | --: |
| zlib -6 | 2.40 (3.92) | 2.32 (3.92) | 2.41 (3.92) | 2.40 (3.92) |
| zlib -d | 1.80 (3.03) | 1.80 (3.06) | 1.87 (3.06) | 1.79 (3.03) |
| bzip2 -9 | 1.85 (2.33) | 2.05 (2.46) | 1.94 (2.46) | 1.78 (2.33) |
| bzip2 -d | 2.46 (2.92) | 5.16 (3.72) | 5.08 (3.72) | 4.87 (3.72) |
| lz4 -1 | 2.11 (10.17) | 2.18 (10.16) | 2.28 (10.16) | 2.20 (10.17) |
| lz4 -9 | 2.09 (2.65) | 2.14 (2.65) | 2.20 (2.65) | 2.19 (2.65) |
| lz4 -d | 2.36 (5.35) | 2.39 (5.35) | 2.47 (5.35) | 2.39 (5.34) |
| lua int | 1.90 (1.87) | 2.83 (2.47) | 2.83 (2.47) | 2.80 (2.47) |
| lua tab | 1.84 (1.82) | 2.95 (2.46) | 2.91 (2.46) | 2.80 (2.46) |
| lua str | 1.40 (1.54) | 1.47 (1.57) | 1.51 (1.57) | 1.47 (1.57) |
| sqlite | 1.98 (1.93) | 2.34 (2.10) | 2.53 (2.07) | 2.17 (2.07) |
| geomean | 1.99 (2.89) | 2.38 (3.16) | 2.43 (3.16) | 2.32 (3.14) |

Even at 4000 the limit reaches the hottest functions
(`luaV_execute`, `BZ2_decompress`, `sqlite3VdbeExec`), and they lose
their registers: bzip2 `-d` runs 2×, Lua 1.5×. So the limit costs 9% of
the gate's instructions for 5% of SQLite's compile. It stays opt-in
(bench mode `O-limit4000`). A useful threshold would need a cheaper
allocator for those functions rather than none.

### 11. `-O` within the default 1 GB stack (October 2026)

The first `-O` survey (at `b6f602f`, before 64488e3's 4 GB retry) built
137 of 202 packages, against 144 plain. Fourteen failed at `-O` only
with `resource_error(stack)`: curl, git, libgit2, libvpx, minizip,
netcdf, perl5, sqlite, svt-av1, tpm2-tss, trealla, xvidcore, libaom and
emacs30. Their top frames were in amd64_regs_check (`line_use_def`,
`pass`/`fixpoint`, `body_analysis`, `block_summary`, `compose`), in
promote, and for libgit2 in filc_amd64's `temp_names`. They were not deep
recursion. Every report has a local stack of 5–223 KB and a global
stack of about 1 GB. Three causes, each fixed with identical output (the
snapshot, and byte-identical `-O` assembly for `sqlite3.c` and minizip's
`zip.c`):

1. **The register checker's live sets were as wide as the function.**
   Each line's use, definition and live set is a bitset with two bits
   per candidate home. The eight scratch and flags bits sat above all of
   them, so nearly every line's set was as wide as the function's whole
   candidate count: memory grew with lines × homes. A struct copied by
   value is the worst case. The frontend copies a pointer-free struct a
   word at a time, and each loaded word is its own candidate. minizip's
   `zipOpen3` copies a 64 KB struct (`*zi = ziinit`), so it has 50k
   instructions. The scratch and flags bits are now bits 0–7, and home
   K's halves are bits 8 + 2K and 9 + 2K (`home_shift/2`), so a set is
   only as wide as the highest home live in it. `zip.c` went from an
   overflow at 2.2 GB RSS to 751 MB. `tests/bigcopy.py 32768`, the same
   shape with a 32 KB struct, overflowed 1 GB before (fail-first) and
   now compiles in 747 MB. `nix/check.nix` builds it at `-O` under
   `NANOFIL_STACK_LIMIT=1073741824` and compares it with filcc.
2. **Promote, copy and local storage left a choicepoint per data
   item.** Their item clauses are indexed on the first argument, the
   same for all items, so each `data` item left the `alias` clause open:
   2,376 choicepoints on SQLite, each pinning the trail. The `data`
   clauses now cut, as the function clauses already did.
3. **SWI counts allocated stacks, not live data.** On SQLite, 200–250 MB
   is live throughout the middle end. But preparing the inliner's
   callees left 1.15 GB allocated, so collections were rare, and the
   trail between them doubled to 0.5 GB. `optimize/3` now collects and
   trims after each pass, and the inliner does so after preparation as
   it did after its first round.

`sqlite3.c` at `-O` now compiles under 1 GB (178 s), as does
`-O --inline=none`, which also overflowed. The compile cost is the
extra collections: `sqlite3.c -O` takes 1983.1G instructions against
1970.8G (+0.6%).

Two costs remain, outside this item's files. The emitter's
`fused_insts` is quadratic in a block's checks: 32% of `bigcopy 16384`'s
22 s, and 81 s on the 32 KB copy (M7 is changing its proof list to an
assoc). The frontend's word-by-word struct copy is the root of the
size; filcc calls `memcpy` for large ones.

### 12. Selection and copy patterns, measured (a12cc89)

The profile at `a12cc89` (`-O`, reference checks; `bench/profile`, with
marks.patch refreshed), then the executed share of each pattern by its
own form and neighbours:

| Pattern | Share of `-O`'s instructions |
| --- | --- |
| `setcc`, `movzbl` after it, a test of the boolean | under 0.6% each, everywhere |
| a test after an op that set the flags | 0.0–0.2% |
| in-place zero extension (`movl %r13d, %r13d`) | 0.4–2.8% (bzip2 `-d` 2.8%, lz4 `-9` 2.3%, zlib `-6` 2.2%; mean about 1.3%) |
| constant move to a register | 0.2–3.5% (lz4 `-9` 3.5%, zlib `-6` 3.1%; mean about 1.6%) |
| register-to-register moves | 3.7–10.4%: phi copies between homes 0.6–3.7%, home to scratch and back around operations 1–5%, ABI moves in lz4 `-1`/`-d` |

The boolean patterns are gone, taken by item 2 and item 8. No local
pattern clears 2% on average, so none was taken. The in-place
extensions are phi and let moves of a `w` home onto itself. Removing
them needs the operand checker to know the register's high half is dead,
for about 1.3%. The phi copies between homes need coalescing in the
allocator, not a local rewrite.

**Coalescing, tried (pointers base, `7c2326c`).** A colouring preference
in `amd64_regs.pl`: each home first tries the register of a home it is
copied to or from through a scratch register in the reference stream.
The checker validates any map, so nothing trusted changes. It works
locally (`gc.ir`'s loop counter becomes `addq $1, %rbx`), but the gate
moves by under 0.3% in instructions on every workload (bzip2 `-d`
4.35G → 4.34G, SQLite 21.84G → 21.82G), and `luaV_execute` loses 19 of
its 587 register-to-register moves. Those left are two-address
arithmetic (`movq %r15, %r12; addq %r10, %r12`) and copies through the
phi shadows, which item 9 shares by position, so they interfere with
many homes and cannot take one partner's register. Not adopted.

**Two-address copies, measured (pointers + renew, `bench-pb`).** A
`mov %rA, %rB` followed by an ALU op writing `%rB` from another source
is 0.9–3.8% of executed instructions (callgrind per instruction). Only
the copies before `add`, `sub $imm` and `shl $1..3` can become one
`lea`: 0.3–1.8%, mean 0.9% (lz4 `-9` 1.5%, Lua tab 1.8%, SQLite 0.5%).
The rest need coalescing, which did not reach them. Under the 2% bar;
not taken.

### 13. Interference without pairs (the `-O` survey, October 2026)

Two survey compiles overflowed even the 4 GB retry at `-O`, both in
the allocator (`amd64_regs.pl`): netcdf's `tst_h_atts.c` (`main`: 14156
candidate homes over 285k lines) and openssh's
`libcrux-mlkem-mldsa.c` (3054 homes over 116k lines).

- **Interference pairs.** `neighbours/2` expanded every write's live set
  into one bignum per interfering pair, then transposed them: 11.8M
  pairs on libcrux. The allocator now keeps one row per home (the
  union of the halves live at its writes). Each register carries the
  halves of the homes it was given and the union of their rows. A home
  takes a register when neither meets its own row or halves. This is the
  same symmetric relation without listing pairs, and it gives identical
  maps (snapshot, below).
- **A candidate budget.** The liveness sets cost a bit per candidate half
  per line, so a function whose candidates × lines exceeds 2^29 bits
  keeps only its heaviest homes (`heaviest/3`; at least 256). At most
  seven registers go round, so the light ones rarely got one anyway. No
  bench function reaches the budget (`sqlite3VdbeExec`, the largest, is
  at 0.68 of it). With pairs gone, the sets alone still overflowed 1 GB
  on `tst_h_atts.c` (`fixpoint`) and libcrux (`operands_rewrite`).
  `tst_h_atts.c` keeps 940 of its homes, libcrux 914 in
  its largest function.

| `-O`, default 1 GB stack | before | after |
| --- | --- | --- |
| `tst_h_atts.c` | overflow at 4 GB (survey log, `neighbours`) | 133 s, 2.2 GB (plain: 97 s, 0.4 GB) |
| libcrux | overflow at 4 GB (222 s, 11.2 GB RSS, `neighbours`) | 247 s, 1.2 GB (plain: 68 s, 1.2 GB) |

The times were taken on a loaded swa. `tests/manyhomes.py 2000` keeps
2000 ints live together (about 2M pairs). It overflowed 1 GB in
`neighbours` before (fail-first) and now compiles in 16.5 s and 366 MB.
`nix/check.nix` builds it at `-O` under 1 GB next to bigcopy. Output:
the snapshot is identical (4506 outputs), and so is the `-O` assembly
of the bench's sources (sqlite3, lua, bzip2, zlib, lz4).

### 14. `-O` compile time across packages (October 2026)

The survey doesn't time objects, so I preprocessed every TU of two
survey packages from their kept build directories (with the build's
`NIX_CFLAGS_COMPILE`): netcdf 557 and openssh 297, plus the bench's 55
sources. Each was compiled plain and `-O` at `c7e94e8`, counted in
`perf stat` user instructions (`-O`'s defaults: pointers, reference
checks).

| Set | TUs | `-O` / plain |
| --- | --: | --: |
| all | 909 | 2.17 (30.6T against 14.1T) |
| netcdf | 557 | 2.20 |
| openssh | 297 | 1.95 |
| bench (zlib, bzip2, lz4, Lua, SQLite) | 55 | 2.6–3.3 |

Per TU, the median is 1.66, p90 2.89 and the maximum 4.92
(netcdf's `putget.c`). The extra cost concentrates in a few large
TUs: `tst_h_atts.c` +1.75T (2.74×), libcrux +1.55T (2.20×), `sqlite3.c`
+1.45T (3.29×), `tst_camrun.c` +0.59T (3.38×). Peak RSS at `-O` stays
within 1.6 GB.

**Where it goes** (SWI profiler, inclusive ticks):

- TUs with large functions (`putget.c`, `ncx.c`, `servconf.c`,
  `ssh-keygen.c`): emission is 42–51%. Of that, `regs_asm` is 34–41%:
  the allocation is 12–19%, its shared `body_analysis` 7–11%, the
  operand rewrite about 6%, the operand checker about 6%, and the
  first lowering (`temps_first`) 15–24%. The middle end is 13–17%,
  `checked_module` (pizlonation, validation, reuse) 12–14%, and garbage
  collection 7–13%.
- TUs with one very wide function (netcdf's DAP tests: curl's
  `curl_easy_setopt` type-check macros, so `timedping` has 8.5k
  blocks): the middle end is 28%. `cfg:func_cfg` alone is 13% across
  650 calls, most of it per-edge assoc updates for the predecessor sets
  and the reverse-postorder search.

No single pass dominates. As item 10 found, the largest shares are the
allocator and the translation checkers, which stay.

**Taken: predecessors by sorting** (`cfg.pl`). `func_cfg/2` built each
block's predecessors with one `put_assoc` per edge. It now sorts the
edges by target and groups them. Output is identical: the snapshot, and
the `-O` assembly of the TUs below.

| TU | before | after |
| --- | --: | --: |
| netcdf `pingurl.c` (8.5k-block function) | 109.0G | 104.1G (−4.5%) |
| `bzip2/decompress.c` | 64.0G | 62.1G (−3.0%) |
| `ssh-keygen.c` | 130.7G | 129.0G (−1.3%) |
| netcdf `putget.c` | 287.5G | 284.8G (−0.9%) |
| `lua/lvm.c` | 88.1G | 87.4G (−0.8%) |
| `zlib/inflate.c` | 43.3G | 42.8G (−1.1%) |

Under the same 120 MB stack limit, `decompress.c` compiles either way
with identical output. Its peak RSS rose from 114 MB to 189 MB, outside
the Prolog stacks (unexplained; the other TUs are unchanged).

**Not taken: a bitset for the search's visited set.** It took another
3% off `pingurl.c`, but `1 << N` makes one bignum per block, so memory
grows quadratically in the blocks. That is item 13's failure again.

### 15. Block liveness linear in a block's length (October 2026)

tor's `src/ext/keccak-tiny/keccak-tiny-unrolled.c` took over 12 minutes
to compile plain in the survey. Its `keccakf` is macro-unrolled into a
single basic block of 95k IR lines. `cfg:block_gen_kill/3`, which every
liveness computation uses (the emitter's included), grew the block's
gen and kill sets one instruction at a time with `ord_subtract` and
`ord_union`. Each step costs the set's size, so a block of n
instructions cost O(n²): 6.1 billion comparisons, two-thirds of the
compile. The sets now come from one sorted list of events. A temp is in
Gen when its first event is a use, ordered with phi definitions first,
an instruction's uses before its own definitions and the jump's uses
last. It is in Kill when it has any definition.

| `keccak-tiny-unrolled.c` (tor 0.4.9.12) | before | after |
| --- | --: | --: |
| plain | 882 s (profiled) | 12.9 s, 638 MB |
| `-O` | 69 s | 27.5 s, 702 MB |
| 6 rounds of 24, plain | 23.4 s | 3.3 s |
| 12 rounds of 24, plain | 116 s | 6.7 s |

Output is identical: the snapshot (4584 outputs), and the plain and
`-O` assembly of the file. `tests/longblock.py N` writes one function of
2N straight-line statements. At N = 1000 it compiles plain in 64 s before
and 8.6 s after. `nix/check.nix` compiles N = 1500 plain under a 60 s
timeout: it timed out before (fail-first) and passes now.

### 16. Where `-O`'s extra checks come from, per workload (November 2026)

Items 4 and 6d explained the check gap mostly from bzip2. This item
measures every gate workload against four filcc builds. The goal is to
tell which part of the gap needs traps to move earlier and which does
not. All counts are executed instances under callgrind, summed over the
run, at 227af64. No timings.

**Builds** (`bench/profile/checks.nix`). `ref` is filcc `-O2`. `fwd` adds
`-mllvm -filc-propagate-checks-backward=false`: scheduleChecks still
runs its forward pass (removeRedundantChecksUsingForwardAI) but stops
before backward propagation and merging (FilPizlonator.cpp:71 and
5994). `nosched` adds `-mllvm -filc-optimize-checks=false`, which
returns before any forward or backward pass (line 59 and 5937). Every
build also has a `-fno-inline` twin. nanofil builds `O` (`-O`) and
`O-refchecks` (`-O --checks=reference`). Their `.s` is assembled with
`as -L`, so blocks keep their labels.

**Counting** (`checks.py`). A test is an executed conditional jump to a
block that calls `filc_optimized_access_check_fail`. Its kind (null,
lower, upper, flags, align) comes from the instruction that set its
flags and the pointer and lower that the fail block passes. A check is
a run of tests on one pointer. It counts once if the run has an upper
test, or if it has no bounds test at all (a flags-only test: filcc's
known-bounds case, nanofil's renewal). A run with a lower test and no
upper is counted separately as *lower-only*: filcc emits these where
forward propagation already knows the upper. nanofil's local checks
are not counted. Check instructions are the instructions of these runs.
The rule was checked by hand on the hot loops below. It is a heuristic
over machine code, so treat filcc's numbers as ±5%. Item 4's 230M for
bzip2 came from a different count, and this item does not reconcile
the two. Both sides here are counted the same way.

#### The ladder

Executed checks, millions. trap = fwd − ref: what filcc removes only by
moving a trap earlier. sched = nosched − fwd: forward redundancy that
filcc removes without moving traps. llvm = O − nosched: how far
nanofil's IR is from LLVM's before any check scheduling, which covers
GVN, LICM, register-held values and inlining. inl = (ref-noinline −
ref) − (O-noinline − O). The last column is program instructions, O
over ref.

| Workload | ref | fwd | nosched | O | O−ref | trap | sched | llvm | inl | O G / ref G |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| zlib -6 | 136.2 | 138.6 | 212.7 | 241.0 | 104.8 | 2.4 | 74.1 | 28.3 | 0.1 | 3.52 |
| zlib -d | 11.7 | 16.8 | 17.8 | 17.6 | 5.9 | 5.1 | 1.0 | -0.2 | -0.3 | 3.20 |
| bzip2 -9 | 332.9 | 382.8 | 422.4 | 512.8 | 179.9 | 49.8 | 39.6 | 90.4 | 5.8 | 2.17 |
| bzip2 -d | 86.2 | 87.0 | 122.6 | 118.1 | 32.0 | 0.8 | 35.6 | -4.5 | 0.0 | 2.77 |
| lz4 -1 | 0.3 | 1.1 | 1.1 | 3.2 | 2.9 | 0.8 | 0.0 | 2.1 | 0.8 | 25.43 |
| lz4 -9 | 116.2 | 120.8 | 120.6 | 155.8 | 39.6 | 4.5 | -0.2 | 35.2 | 12.6 | 2.56 |
| lz4 -d | 3.5 | 4.8 | 4.5 | 3.8 | 0.3 | 1.3 | -0.3 | -0.7 | -2.5 | 5.42 |
| lua int | 48.0 | 44.0 | 68.0 | 68.1 | 20.0 | -4.0 | 24.0 | 0.0 | 6.0 | 1.72 |
| lua tab | 38.1 | 40.1 | 56.2 | 60.2 | 22.0 | 2.0 | 16.0 | 4.0 | 2.0 | 1.69 |
| lua str | 59.5 | 60.5 | 79.6 | 85.6 | 26.1 | 1.0 | 19.2 | 6.0 | 6.5 | 1.73 |
| sqlite | 364.7 | 383.2 | 488.4 | 557.9 | 193.2 | 18.4 | 105.3 | 69.5 | 10.7 | 1.75 |
| **all** | **1197** | **1280** | **1594** | **1824** | **627** | **82** | **314** | **230** | **42** | |

Check instructions, millions. The last column is filcc's lower-only
runs (ref / fwd / nosched):

| Workload | ref | fwd | nosched | O | O−ref | trap | sched | llvm | lower-only |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| zlib -6 | 703 | 770 | 1114 | 1299 | 596 | 68 | 344 | 185 | 31 / 47 / 31 |
| zlib -d | 56 | 65 | 93 | 131 | 75 | 9 | 28 | 38 | 1 / 3 / 2 |
| bzip2 -9 | 1823 | 1898 | 2205 | 2909 | 1086 | 75 | 307 | 703 | 34 / 34 / 26 |
| bzip2 -d | 417 | 408 | 524 | 660 | 244 | -9 | 116 | 136 | 13 / 15 / 22 |
| lz4 -1 | 2 | 4 | 5 | 23 | 20 | 1 | 2 | 18 | 0 / 0 / 0 |
| lz4 -9 | 647 | 614 | 695 | 1062 | 415 | -33 | 81 | 367 | 23 / 28 / 32 |
| lz4 -d | 16 | 19 | 27 | 27 | 11 | 3 | 9 | 0 | 0 / 0 / 0 |
| lua int | 258 | 276 | 368 | 484 | 226 | 18 | 92 | 116 | 16 / 22 / 6 |
| lua tab | 231 | 229 | 309 | 425 | 195 | -2 | 80 | 116 | 10 / 12 / 2 |
| lua str | 418 | 376 | 456 | 627 | 209 | -42 | 81 | 171 | 16 / 18 / 8 |
| sqlite | 2015 | 1966 | 2622 | 3725 | 1710 | -49 | 656 | 1103 | 60 / 74 / 81 |
| **all** | **6585** | **6625** | **8420** | **11372** | **4787** | **40** | **1795** | **2952** | |

What the ladder says:

- **Moving traps is worth 13% of the check gap and 1% of its
  instructions.** Backward propagation and merging remove 82M of the
  627M extra checks. They save only 40M check instructions, because the
  merged checks are bigger and LLVM optimizes the rest differently
  (lz4 -9, Lua str and SQLite execute more check instructions with
  backward propagation than without). Without moving any trap, filcc
  reaches 1280M checks, so **87% of the gap (544M) is reachable under
  the current trap rule.** This confirms 6c-2's decision at every
  workload. The exceptions are zlib -d, where trap moving is 5.1M of a
  5.9M gap, and bzip2 -9, where it is 28%.
- **Forward redundancy is half the check gap (314M) and 37% of the
  check instructions (1.8G).** Lua and bzip2 -d are almost entirely
  this: nanofil -O already matches filcc's unscheduled build there
  (Lua int 68.1 against 68.0, bzip2 -d 118 against 123).
- **The IR before scheduling is the rest: 230M checks, but the biggest
  share of check instructions (2.95G, 62%).** nanofil executes 6.2
  instructions per check, against 5.3 to 5.5 for filcc. The extra
  instructions come from repeated null tests and upper loads (below).
- **Checks are 17% of the instruction gap.** Over all workloads, nanofil
  runs 52.9G program instructions against 24.7G, and 4.8G of the 28.2G
  difference is check instructions.

#### nanofil's checks under filcc's forward rule

`bench/profile/checkclass.pl` compiles each preprocessed TU as `-O` does
and runs a restatement of removeRedundantChecksUsingForwardAI over
nanofil's checked IR. That rule works on canonical roots with constant
offsets, value-numbers variable indexes, keeps spatial facts across
calls and polls, kills not-freed at calls, allocations and poll edges,
and meets facts at joins. `checkclass.py` weights each remaining check
and renewal by its block's executed count. Executed checks, millions:

| Workload | O | covered | flags | partial | first var | first base | first const | first in loops | ins/check |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| zlib -6 | 241.0 | 64.9 | 41.1 | 26.8 | 86.0 | 1.3 | 21.0 | 105.7 | 5.4 |
| zlib -d | 17.6 | 0.2 | 0.1 | 8.2 | 4.3 | 0.0 | 4.6 | 9.0 | 7.4 |
| bzip2 -9 | 512.8 | 64.8 | 86.9 | 40.4 | 235.9 | 31.9 | 52.8 | 270.1 | 5.7 |
| bzip2 -d | 118.1 | 24.1 | 35.4 | 0.0 | 28.3 | 20.0 | 10.3 | 42.8 | 5.6 |
| lz4 -1 | 3.2 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 3.2 | 0.1 | 7.0 |
| lz4 -9 | 144.4 | 7.4 | 13.2 | 2.6 | 56.2 | 42.2 | 22.8 | 113.1 | 6.8 |
| lz4 -d | 3.8 | 0.0 | 0.0 | 0.0 | 0.0 | 0.0 | 3.8 | 0.7 | 7.0 |
| lua int | 68.1 | 6.0 | 4.0 | 24.0 | 26.0 | 0.0 | 8.0 | 34.0 | 7.1 |
| lua tab | 60.2 | 6.0 | 2.0 | 22.1 | 16.0 | 0.0 | 14.1 | 30.0 | 7.1 |
| lua str | 85.6 | 6.8 | 7.9 | 23.1 | 4.2 | 0.4 | 43.3 | 7.5 | 7.3 |
| sqlite | 557.9 | 91.2 | 75.1 | 137.5 | 66.5 | 16.8 | 170.9 | 134.0 | 6.7 |
| **all** | **1813** | **271** | **266** | **285** | **523** | **113** | **355** | **747** | |

Covered means filcc's rule deletes the check outright. Of the 271M, 164M
are nanofil renewals (a flags test), 100M are full checks covered only
by the hull of several earlier checks of one object (different fields),
and 8M are full checks one earlier check covers. Flags means filcc's
rule would test only the flags. 221M of these are already nanofil
renewals at the same cost, and 45M are full checks that could become
renewals. Partial means the root was checked at another range, so filcc
tests only the unknown bound (that is where its lower-only runs come
from): 217M at constant offsets and 67M at variable ones. First means
filcc knows nothing either.

**Variable indexes are not where the forward gap is.** Of the
`first var` checks (523M), filcc's forward pass also checks every one.
Only 14M covered and 67M partial checks have variable offsets. The
`block[i]` class needs loop guards (round 5) or hoisting, not reuse.

Why check_reuse.pl misses the covered class: its header says a pointer
access, a getter or any instruction not `transparent/1` removes every
fact, an edge from a later block (a back edge) carries none, and only
scalar accesses reuse a proof. filcc keeps spatial facts across all of
these and iterates to a fixpoint around loops. Which of these accounts
for how much of the 271M is not split here (inferred).

#### Hot functions, confirmed in asm (`checks.py --dump`)

Per function, with inlining off on both sides, O-noinline − ref-nosched-noinline
(this is the llvm column without inlining), millions:

- zlib -6: longest_match +25.5, slide_hash +8.3
- bzip2 -9: copy_input_until_stop +23.1, mainSort +20.0, mainQSort3
  +14.5, generateMTFValues +12.5, sendMTFValues +10.4
- lz4 -9: LZ4HC_InsertAndGetWiderMatch +38.1 and LZ4HC_Insert +16.0
  against LZ4HC_compress_generic_noDictCtx −50.2. filcc inlines these
  even under `-fno-inline` (always-inline helpers), so read this per
  workload, not per function.
- Lua: luaV_execute −10 (int) and −12 (tab): nanofil beats unscheduled
  filcc there.
- sqlite: balance_nonroot +15.3, sqlite3BtreeTableMoveto +11.9,
  sqlite3VdbeExec +9.2

Confirmed:

- *longest_match* (24M iterations): nanofil reloads `s->window` (+0x60)
  every iteration, with a flags test and an aux decode, then checks
  `window[...]` in full. filcc's unscheduled loop has one upper test
  per iteration. LLVM hoisted the window load and its lower test out of
  the loop, which has no stores. This is a register-held value, not
  check scheduling.
- *copy_input_until_stop* (4.2M iterations): both builds check every
  field of `s` (nblock at 0x6c, nblockMAX at 0x70, strm, avail_in and
  so on) every iteration, about as many checks. But filcc's unscheduled
  build loads `s`'s upper once and has no null test for `s`
  (`cmp %rdx,%r14; ja` then `cmp %rbx,%r12; jb; cmp %rdx,%r12; ja`).
  nanofil repeats `test; je; cmp; jb; mov -0x10; sub; cmp; ja` per field
  and also renews the flags of `s` before the later pointer loads
  (`testb $0x4,-0x2(%rcx)`). The repeated null and upper make up the
  extra instructions (confirmed). That the renewals make up the 23M
  extra checks is inferred from the per-block counts.
- *mainGtU* and *mainQSort3* (from earlier in this item's work): the
  null test and upper load are shared across `block[i1]` and
  `block[i2]`, and `ptr[un]` is reloaded in nanofil's swap.
- *deflate_slow* is inlined into deflate by filcc and not by nanofil.
  It doesn't change the zlib -6 total (inl 0.1).
- *LZ4HC_compress_generic_noDictCtx* under filcc: the chainTable access
  is checked against an upper that LLVM hoisted into a stack slot. The
  classifier needed a rule for that (lower against upper by the jump's
  direction).

Inferred, not confirmed: how the 230M llvm checks split between
load hoisting and register-held values (longest_match, Lua), inlining
(the inl column, 42M) and the rest. The inl column is noisy because
filcc's always-inline helpers stay inlined under `-fno-inline`.

#### Candidates, ranked

Yields are summed over all gate workloads. Checks are millions
executed. Instructions are estimated: about 7 per full check, 2.5 per
renewal and 4 per bound test dropped, from the instructions per check
above. Program instructions will move more than check instructions
where a removed check also frees a register.

1. **Forward facts as filcc keeps them.** Keep facts across pointer
   accesses and getters, around back edges (iterate with a meet), for
   pointer-loading accesses, and over the hull of several proofs of one
   root. Yield: −271M checks (164M renewals, 108M full checks) and
   about −1.2G instructions, plus 45M full checks becoming renewals
   (−0.2G). filcc's own forward pass removes 314M, so that is the upper
   bound. Files: src/check_reuse.pl (the scheduler thread's file now),
   the validator in ir.pl, interp.pl, filc_amd64.pl (reading a hull
   proof). Trap contract: unchanged. It needs a reviewed evidence
   contract (new kinds of evidence, per AGENTS.md), not a change to
   trap timing.
2. **Half checks for partial ranges.** When the root is already checked
   at another range, test only the bound that isn't known, with no null
   test. Yield: 285M checks get cheaper, about −1.1G instructions.
   About half (judging by filcc's 207M lower-only runs) drop out of the
   check count. Files: ir.pl (a one-sided check form, which needs the
   orchestrating thread's agreement), interp.pl, check_reuse.pl,
   filc_amd64.pl. Trap contract: unchanged; it is an evidence and IR
   change.
3. **Shared null test and upper load per object.** Within a block, a
   later check whose lower comes from the same temp as an earlier
   checked one needs no null test and can reuse the loaded upper.
   Yield: instructions only, up to about 1G. That is the gap between
   6.2 and 5.3 instructions per check over 1.8G checks, confirmed in
   copy_input_until_stop and mainGtU. Files: filc_amd64.pl (emitting
   checks), possibly opt.pl. Trap contract: unchanged. A null test is
   dead after an earlier passed check of the same lower temp; that is
   a small emitter fact to review.
4. **Loop-invariant loads in loops without stores or calls.** Reuse
   `s->window` and similar loads across the back edge by rotating the
   loop: the first iteration loads in place, later iterations reuse
   the value. Yield inferred at 50–100M checks and 0.5–1G program
   instructions (longest_match alone is 24M flags tests plus aux
   decodes). It needs no type-based alias rule, unlike 6d's 2%. Files:
   opt.pl or a new pass, check_reuse.pl. Trap contract: unchanged with
   rotation, but it needs a reviewed memory (load-value) evidence
   rule. Measure first: count loops that have no stores or calls.
5. **Inlining.** Inline the always-inline-like helpers and
   deflate_slow-size callees as filcc does. Yield: about 42M checks
   (inl column; noisy), mostly lz4 -9 (12.6), SQLite (10.7), Lua str and
   int (6 each). Files: src/inline.pl. Trap contract: none.
6. **Variable-index value numbering in reuse.** Yield: only the var
   share of 1 and 2, about 14M covered and 67M partial. The 523M
   `first var` checks also run under filcc; only guards or hoisting
   reach them. Files: check_reuse.pl. Evidence contract, as in 1.
7. **Backward propagation and merged checks (scheduleChecks).** Yield:
   −82M checks, but only −40M check instructions overall (bzip2 -9:
   −50M checks, −75M instructions; zlib -d −5M). Files: a new pass,
   ir.pl, interp.pl and filc_amd64.pl. Trap contract: **changed**,
   because traps move earlier, so it needs a reviewed contract
   (6c-2).

#### Tools

All live in `bench/profile`. `nix build --impure -f nanofil/bench/profile/checks.nix -o
nanofil/bench/profile/checks` builds every variant (`ref`, `ref-fwd`,
`ref-nosched`, `O`, `O-refchecks`, each with `-noinline`) and keeps
`.s` and `.i` files. `checks.py --work DIR --variants ...` runs and
counts the workloads, with `--dump FUNC` for annotated asm. It reads its
inputs from the gate's `bench/out` and takes valgrind from `$VALGRIND`
(nixpkgs valgrind 3.26 works; it runs with
`--aspace-minaddr=0x100000000`). `checkclass.py --work DIR --src I-DIR`
classifies `-O`'s checks with `checkclass.pl`, where I-DIR is the `.i`
files of the `src` variant. Set `SWIPL`. `gap.py CHECKS.json
CHECKCLASS.json` prints the tables above. A full run of all ten
variants takes about 15 minutes on swa.

### 17. Shared null tests and uppers per object (November 2026)

Item 16's candidate 3. A heap check under split bounds and local
selection is `test lower; jz F; cmp lower, ptr; jb F; mov -16(lower), u;
sub $Size, u; cmp u, ptr; ja F`. The null test and the upper load
depend only on the object. LLVM shares them between checks of one
object (`copy_input_until_stop`: one upper load for every field of `s`,
no null test); nanofil repeats both per access. This item shares them
in the emitter, opt-in as `--share=none|block|null|upper`
(`NANOFIL_SHARE`, src/check_share.pl). No check moves, none is removed,
and every remaining test, failure label, pointer, lower and origin is
the reference's.

**What is different from 6b.** 6b measured skipping null tests only,
within label- and call-free stretches, at 0–2%, keyed by where `%rcx`
was loaded from. This item keys facts by the IR's lower root, so they
cross blocks (`null`: any dominating check), and it also reuses the
upper load, which 6b left out.

#### The rule

**Facts.** R is a *lower root*: a single-definition temporary reached
from the checked pointer through single-definition flights' lower
donors (as `ir:lower_chain/3`). A pointer with no root gets no fact.
Definitions are counted on the checked blocks before fusion: a fused
access hides its destination's definition (review, below).

| Fact | Holds at a point when |
| --- | --- |
| `tested(R)` | a full check of a pointer with root R passed at a point that dominates this one |
| `upper(R)` | the last check in this block was a full check of root R, and every instruction since is transparent |
| machine `def(R9, Size)` | %r9 = upper − Size as that check computed it, and no line since wrote %r9 or was a label, call, jump, fence or locked instruction |

**Why `tested` needs no invalidator.** Every name from P to R has one
definition, so at any point they all dominate, P's lower is R's current
value (m7.md round 4's dominance argument, which covers loops and phis:
a path that re-executes R's definition before this point passes the
dominating check again). A capability's lower never changes, and a
passed check proved it nonzero. Functions with setjmp are left alone,
since its second return adds edges the CFG lacks.

**Transfer.** A full check of root R omits its null test under
`tested(R)`, then adds `tested(R)`. It reuses the upper under
`upper(R)` when Size ≤ 16, then sets `upper(R)` if its access is
transparent. Any other check sets no `upper`.

**Merge.** `block`: each block starts empty. `null` and `upper`: a
block starts with the `tested` facts at the end of its immediate
dominator, which is a meet over all paths by construction. `upper` never
crosses a block boundary: every block starts without it, and the
machine fact dies at every label.

**Invalidators of `upper`** (`check_share:share_transparent/1` at the IR,
`keeps_upper/2` on the emitted lines). Free sets upper = lower (item 6),
so the reused upper is ended by everything that could free or run the
runtime: every call and indirect call, `alloc`, getters (`copy` of a
global), pointer stores (ensure-aux may exit), atomic pointer accesses,
cas, fences, `va_arg`, setjmp, ABI actions, fixed asm, poll edges (a
block boundary) and any line amd64_contract does not audit. This is
m7.md's Limits list, which trusts the same set. Kept: arithmetic,
compares, conversions, flights, scalar raw accesses, raw pointer loads
(they read aux and box words, call nothing), renewals, guarded and
hoisted checks' fast paths. A free on another thread that races with
the access may lose its trap, the same tolerated race as every check
and its access (m7.md, Observation contract). A signal handler runs
only at a poll.

**Where the upper lives.** In %r9 for a check whose upper a later
check reuses, because the flight arithmetic between two field accesses
writes %rdx. %r9 is a scratch register written only by calls, pointer
stores and cas, none of which keeps the fact, and no register home
takes it. Every other check keeps the reference's %rdx: with %r9
everywhere, the register pass could no longer delete moves into %rdx
that the check used to kill, and the first measurement lost to `null`
on lz4 `-9` and SQLite.
Each reuse is `upper_reuse(r9, Size)` in the emitted lines;
`check_share:shared_uppers/2` turns it into `lea (Size0 − Size)(%r9), %r9`
from the producer's size, or back into the load where `def` does not
hold, so both levels must agree.

**Adjustment.** From upper − Size0 to upper − Size, both ≤ 16, by
subtracting Size − Size0. Neither borrows: a nonnull lower has its
16-byte header below it and upper ≥ lower (6a's argument).

#### Evidence

- `tests/share_smt.py`: the lines nanofil emits (`share_bounds//4` and
  `shared_uppers/2`) against `lower ≠ 0 ∧ lower ≤ ptr ∧ ptr + Size ≤
  upper`, under stated assumptions: the runtime's capability facts for
  a nonnull lower (16 ≤ lower ≤ upper < 2^47 or 2^56); `known` assumes
  lower ≠ 0; reuse assumes the same lower, the same upper at both
  checks and %r9 unchanged, and that the first check passed. Sizes 1,
  2, 4, 8, 10 and 16 in every pair, both null modes, both registers for
  full checks (to 2^31−1): 224 equivalent. A control drops the
  same-upper assumption (freed in between) and must be refuted, and is
  in every case. Plants: the adjustment's sign flipped, 120 failures;
  the known check given its null test again still proves (dead code,
  as expected).
- `tests/share-trap.sh`: share-free (free between two field reads),
  share-call (a call that frees between them), share-oob (1, 2, then 8
  bytes on a 16-byte object, the last one past the end) and share-null
  (a null pointer whose earlier check does not dominate). Each is built
  by `-O`, `-O --share=upper` and filcc without check scheduling (whose
  traps stand where nanofil's do; `-O2`'s scheduler merges the free
  case's reads and reports "cannot access"): stdout, status and first
  safety error agree with filcc, and the whole stderr with `-O`.
  Plants, each caught: calls transparent at both levels (upper reused
  across the call: share-free and share-call return 3 instead of
  trapping), the adjustment sign (share-oob passes), and `tested` taken
  from every walked block rather than the dominator (share-null).
- `tests/filc/share.ir`, a difftest under `-O --share=upper`: a
  flight and a separate pointer load of null, a free between two reads,
  and 1-, 2- and 8-byte reads of one object with the last one past the
  end. Treating calls as transparent lets `freed` return. Reversing the
  adjustment's sign lets `sizes(9)` return. The original `hid(0)` caught
  a definition hidden by fusion. It reused the flight's name, which
  the validator now rejects.
- The register checkers validate every emitted stream (a rejection is
  an error, not a fallback); the Nix check runs difftest, the native
  ABI and GC suites, programs, `checks.sh` and the corpus under
  `--share=upper`.

**Review.** A reviewing subagent attacked the rule and the code before
measurement. It found one blocker, fixed above: `shared_blocks/4`
counted definitions on the fused blocks, where `fused(_, Access)`
hides its destination, so a name defined by a flight and again by a
fused pointer load passed for a single-definition flight, and the
second check of a null pointer lost its null test (reproduced: a crash
reading -16 where the reference traps). It also asked for a depth
bound on `lower_root` (a cycle of flights in unreachable code would
loop), now 64 as in `lower_chain/4`. It confirmed: phi and
multiply-defined donors stop the root walk; a phi root in a loop
header takes facts only from its immediate dominator; every internal
label (aux decode, guarded and hoisted slow paths, branch selection)
and every `jmp` and call kills the machine fact; the instructions that
write %r9 are not transparent; Size > 16 never produces an upper; and
no register home or rewrite uses %r9.

#### Measured

The gate's builds at this change (`--argstr only
O,O-share-block,O-share-null,O-share`), outputs byte for byte as
filcc's. Executed checks, check instructions and program instructions
from `bench/profile/checks.py --builds bench/out` (callgrind); total
user instructions from `run.py --busy 2` (one trial; instructions only).

| Workload | checks, M | check ins. `-O` / null / upper, M | program ins. `-O` / upper, G | user ins. `-O` / block / null / upper, G |
| --- | --: | --: | --: | --: |
| zlib `-6` | 241.0 | 1299 / 1234 / 1193 | 6.86 / 6.69 | 6.88 / 6.79 / 6.75 / 6.71 |
| zlib `-d` | 17.6 | 131 / 122 / 118 | 0.57 / 0.55 | 0.59 / 0.57 / 0.57 / 0.57 |
| bzip2 `-9` | 512.8 | 2909 / 2633 / 2494 | 10.13 / 9.44 | 10.15 / 9.90 / 9.60 / 9.47 |
| bzip2 `-d` | 118.1 | 660 / 615 / 597 | 3.91 / 3.81 | 3.93 / 3.90 / 3.84 / 3.82 |
| lz4 `-1` | 3.2 | 23 / 23 / 23 | 0.23 / 0.23 | 0.32 / 0.32 / 0.32 / 0.32 |
| lz4 `-9` | 155.8 | 1062 / 1009 / 1006 | 7.32 / 7.20 | 7.49 / 7.48 / 7.39 / 7.38 |
| lz4 `-d` | 3.8 | 27 / 27 / 27 | 0.32 / 0.32 | 0.39 / 0.39 / 0.39 / 0.39 |
| Lua int | 68.1 | 484 / 446 / 422 | 2.09 / 1.99 | 2.11 / 2.07 / 2.03 / 2.01 |
| Lua tab | 60.2 | 425 / 391 / 369 | 1.62 / 1.54 | 1.64 / 1.60 / 1.57 / 1.55 |
| Lua str | 85.6 | 627 / 602 / 599 | 3.23 / 3.17 | 5.38 / 5.35 / 5.32 / 5.30 |
| SQLite | 557.9 | 3724 / 3495 / 3428 | 16.62 / 16.10 | 21.17 / 20.98 / 20.71 / 20.64 |
| **all** | **1824** | **11371 / 10597 / 10276** | **52.90 / 51.04** | **60.05 / 59.35 / 58.49 / 58.16** |

- **The check count is unchanged** (Lua str's +0.2M under share is the
  classifier's), as the rule requires. Null tests fall from 1439M to
  665M: 54% of them had a dominating check of the same lower root.
- **Instructions per check fall from 6.23 to 5.63**, against filcc's
  5.3–5.5 (item 16). Check instructions fall by 1.10G (9.6%), about
  item 16's estimate of 1G; program instructions by 1.86G (3.5%), since
  a shorter check also leaves fewer moves around it.
- **What 6b missed.** Within a block, null tests alone (`block`) save
  0.70G (1.2%), 6b's range. Across dominating blocks (`null`) they save
  1.56G (2.6%), and the reused upper another 0.33G (`upper`, 3.1%).
  The cross-block facts are the larger part: a function's first check of
  a struct parameter dominates its other blocks.

Time on quiet swa (`run.py --trials 7`, waiting for core 6 and its
sibling to idle), ratio to filcc `-O2`, time (instructions), range:

| Workload | `-O` | `--share=null` | `--share=upper` |
| --- | --: | --: | --: |
| zlib `-6` | 2.09 (3.50) 2.08..2.18 | 2.08 (3.43) 2.07..2.09 | 2.06 (3.41) 2.03..2.09 |
| zlib `-d` | 1.71 (3.03) 1.65..1.80 | 1.70 (2.95) 1.67..1.76 | 1.69 (2.93) 1.61..1.75 |
| bzip2 `-9` | 1.63 (2.17) 1.62..1.64 | 1.57 (2.05) 1.56..1.57 | 1.55 (2.02) 1.54..1.55 |
| bzip2 `-d` | 2.26 (2.75) 2.25..2.31 | 2.24 (2.69) 2.24..2.26 | 2.24 (2.68) 2.24..2.25 |
| lz4 `-1` | 2.31 (10.35) 2.18..2.36 | 2.39 (10.38) 2.11..2.41 | 2.26 (10.34) 2.09..2.49 |
| lz4 `-9` | 2.06 (2.68) 2.03..2.08 | 2.06 (2.65) 2.02..2.08 | 2.06 (2.65) 2.01..2.09 |
| lz4 `-d` | 2.69 (5.52) 2.61..2.75 | 2.67 (5.52) 2.61..2.77 | 2.59 (5.52) 2.56..2.75 |
| Lua int | 1.45 (1.82) 1.43..1.48 | 1.47 (1.75) 1.43..1.52 | 1.43 (1.73) 1.39..1.47 |
| Lua tab | 1.39 (1.73) 1.38..1.45 | 1.38 (1.65) 1.35..1.38 | 1.37 (1.63) 1.32..1.39 |
| Lua str | 1.41 (1.50) 1.40..1.44 | 1.42 (1.49) 1.39..1.42 | 1.42 (1.49) 1.38..1.43 |
| SQLite | 1.85 (1.89) 1.83..1.90 | 1.81 (1.85) 1.80..1.82 | 1.81 (1.84) 1.80..1.83 |
| geomean | 1.85 (2.81) | 1.85 (2.75) | 1.82 (2.73) |

`--share=upper` wins time with separated ranges on bzip2 `-9` (5%), and
nearly on SQLite; elsewhere the ranges overlap; no workload is slower
with separated ranges.

**Recommendation.** `upper` is eligible to become the `-O` default: it
changes no check, trap or poll, its rule was reviewed, and its
instruction gain (3.1%, 9.6% of check instructions) holds on every
workload but lz4's, where it is neutral. The time gain is small (geomean
1.85 → 1.82) and clear only on bzip2 `-9`. Making it the default
changes every `-O` snapshot output, which the orchestrating thread
should decide with the rest of item 16's candidates; it stays opt-in
here.

### 18. Combined checks and shared parts as the `-O` default (November 2026)

Item 16's candidates 1 to 3 together: forward facts
([forward.md](forward.md)), then half checks ([half.md](half.md)) on
what forward's renewal leaves, as `--checks=combined`, with item 17's
`--share=upper` in the emitter. `-O` now selects both; `-O
--checks=renew --share=none` is the previous default and stays in the
Nix check. `--checks=reference` stays whole: with it `-O` shares
nothing unless asked. No trap moves. Each stage keeps its own
contract: forward deletes only checks that would have passed, a half
check traps exactly where its check would, and shared parts leave
every test the reference makes. Each also keeps its own identity check
(`reuse_refines(forward)` and `renew_refines(any)`, then
`half_refines/2`) before `valid_module/1` checks the result's evidence
on its own.

**How they compose.** Half runs after forward. Its sources are the
checks forward kept, so a deleted check is never a half check's proof,
and a check that `renew(any)` renewed is no longer a source. A source
that half turns into a `half_check` still proves its whole range, so
renewals and reused accesses that read it are unchanged (the
validator's `renew_source_op` and `hull_covered/7` accept it as a
check). Share's facts come only from full `fused(check(...))`. Half
checks, renewals and reused accesses pass `upper` through as
transparent (none calls or frees) and never set `tested`.

#### Measured

The gate's builds (`--argstr only O,O-forward,O-half,O-share,O-combined,O-all`;
`O-all` is `--checks=combined --share=upper`, today's `-O`), outputs
byte for byte as filcc's. Counts are from `bench/profile/checks.py`
(callgrind), counted as in item 16; `ref` is filcc `-O2`. Each cell is
ref / `-O` before / forward / half / share / all three.

| Workload | checks, M | check ins., M | program ins., G |
| --- | --: | --: | --: |
| zlib `-6` | 136.2 / 241.0 / 193.5 / 193.8 / 241.0 / 171.0 | 703 / 1299 / 1078 / 1122 / 1193 / 969 | 1.95 / 6.86 / 6.57 / 6.63 / 6.69 / 6.42 |
| zlib `-d` | 11.7 / 17.6 / 17.5 / 16.5 / 17.6 / 16.5 | 56 / 131 / 130 / 105 / 118 / 105 | 0.18 / 0.57 / 0.57 / 0.54 / 0.55 / 0.54 |
| bzip2 `-9` | 332.9 / 512.8 / 470.2 / 503.0 / 512.8 / 461.3 | 1823 / 2909 / 2823 / 2728 / 2494 / 2355 | 4.66 / 10.13 / 10.03 / 9.89 / 9.44 / 9.30 |
| bzip2 `-d` | 86.2 / 118.1 / 109.0 / 118.1 / 118.1 / 109.0 | 417 / 660 / 653 / 594 / 597 / 549 | 1.42 / 3.91 / 3.88 / 3.83 / 3.81 / 3.73 |
| lz4 `-1` | 0.3 / 3.2 / 3.2 / 3.2 / 3.2 / 3.2 | 2 / 23 / 23 / 23 / 23 / 23 | 0.01 / 0.23 / 0.23 / 0.23 / 0.23 / 0.23 |
| lz4 `-9` | 116.2 / 155.8 / 151.3 / 152.4 / 155.8 / 150.5 | 647 / 1062 / 1040 / 1046 / 1006 / 985 | 2.86 / 7.32 / 7.30 / 7.30 / 7.21 / 7.19 |
| lz4 `-d` | 3.5 / 3.8 / 3.8 / 3.8 / 3.8 / 3.8 | 16 / 27 / 27 / 27 / 27 / 27 | 0.06 / 0.32 / 0.32 / 0.32 / 0.32 / 0.32 |
| Lua int | 48.0 / 68.1 / 64.1 / 54.0 / 68.1 / 52.0 | 258 / 484 / 468 / 396 / 422 / 372 | 1.17 / 2.10 / 2.08 / 1.97 / 2.00 / 1.93 |
| Lua tab | 38.1 / 60.2 / 54.2 / 48.1 / 60.2 / 44.1 | 231 / 425 / 407 / 353 / 369 / 327 | 0.96 / 1.63 / 1.60 / 1.53 / 1.54 / 1.49 |
| Lua str | 59.3 / 85.8 / 82.8 / 69.3 / 85.6 / 66.3 | 418 / 629 / 624 / 548 / 598 / 542 | 1.86 / 3.23 / 3.22 / 3.13 / 3.17 / 3.09 |
| SQLite | 364.7 / 557.9 / 521.7 / 480.9 / 557.9 / 451.7 | 2015 / 3725 / 3568 / 3107 / 3428 / 2968 | 9.39 / 16.64 / 16.50 / 15.84 / 16.11 / 15.67 |
| **all** | **1197 / 1824 / 1672 / 1643 / 1824 / 1530** | **6584 / 11373 / 10841 / 10050 / 10276 / 9221** | **24.5 / 52.9 / 52.3 / 51.2 / 51.1 / 49.9** |

`--checks=combined` without share has the same check count as all
three (1530M), with 9691M check instructions and 50.7G program
instructions.

- **Checks fall by 295M** (16%), 47% of the gap to filcc's 1197M.
  Forward and half do not overlap much: forward alone saves 153M, half
  alone 181M, together 295M.
- **Check instructions fall by 2.15G** (19%) and program instructions
  by 3.0G (5.7%). Share saves 0.47G on top of combined, less than its
  1.10G alone, since combined leaves fewer full checks to share.
- **lz4** barely moves: its hot loops index through pointers computed
  each iteration, which no rule here relates.

Time on quiet swa (`run.py --trials 7`, core 6 and its sibling idle,
the machine's load average near 0), ratio to filcc `-O2`, median time
(instructions) and the trials' range:

| Workload | `-O` before | forward | half | share | all three |
| --- | --: | --: | --: | --: | --: |
| zlib `-6` | 2.10 (3.50) 2.05..2.10 | 2.06 (3.35) 2.04..2.10 | 2.08 (3.38) 2.07..2.11 | 2.07 (3.42) 2.05..2.10 | 2.03 (3.28) 1.99..2.06 |
| zlib `-d` | 1.63 (3.04) 1.54..1.65 | 1.64 (3.04) 1.54..1.66 | 1.61 (2.87) 1.54..1.64 | 1.61 (2.93) 1.50..1.63 | 1.61 (2.87) 1.53..1.62 |
| bzip2 `-9` | 1.64 (2.18) 1.64..1.65 | 1.64 (2.15) 1.62..1.64 | 1.57 (2.12) 1.55..1.59 | 1.56 (2.03) 1.55..1.60 | 1.55 (2.00) 1.54..1.56 |
| bzip2 `-d` | 2.24 (2.75) 2.24..2.25 | 2.24 (2.73) 2.22..2.25 | 2.23 (2.69) 2.23..2.24 | 2.22 (2.68) 2.21..2.24 | 2.22 (2.63) 2.19..2.27 |
| lz4 `-1` | 2.03 (10.37) 1.88..2.16 | 2.02 (10.34) 1.87..2.16 | 2.02 (10.37) 1.88..2.18 | 2.02 (10.34) 1.82..2.15 | 2.04 (10.37) 1.98..2.16 |
| lz4 `-9` | 2.04 (2.64) 1.90..2.08 | 1.92 (2.63) 1.90..2.10 | 2.02 (2.63) 1.91..2.07 | 2.06 (2.60) 1.89..2.07 | 2.00 (2.60) 1.87..2.05 |
| lz4 `-d` | 2.40 (5.42) 2.35..2.55 | 2.38 (5.42) 2.36..2.51 | 2.40 (5.42) 2.22..2.65 | 2.37 (5.42) 2.33..2.66 | 2.39 (5.42) 2.36..2.48 |
| Lua int | 1.53 (1.78) 1.53..1.53 | 1.52 (1.76) 1.51..2.31 | 1.54 (1.68) 1.53..1.55 | 1.50 (1.69) 1.49..1.50 | 1.49 (1.65) 1.48..1.50 |
| Lua tab | 1.40 (1.70) 1.40..1.41 | 1.38 (1.67) 1.38..1.38 | 1.39 (1.60) 1.38..1.40 | 1.38 (1.61) 1.37..1.39 | 1.36 (1.56) 1.35..1.37 |
| Lua str | 1.40 (1.52) 1.38..1.43 | 1.41 (1.52) 1.40..1.45 | 1.40 (1.49) 1.37..1.43 | 1.42 (1.50) 1.40..1.43 | 1.41 (1.48) 1.37..1.41 |
| SQLite | 1.82 (1.90) 1.81..1.83 | 1.80 (1.89) 1.80..1.82 | 1.78 (1.83) 1.77..1.78 | 1.81 (1.86) 1.80..1.82 | 1.76 (1.82) 1.75..1.77 |
| geomean | 1.81 (2.80) | 1.79 (2.77) | 1.79 (2.72) | 1.79 (2.72) | 1.77 (2.67) |

`--checks=combined` without share: geomean 1.80 (2.70). All three
together have the lowest geomean, 1.81 → 1.77. They win with ranges
separated from the old `-O` on zlib `-6`, bzip2 `-9`, Lua int, Lua tab
and SQLite. Every other workload's median lies within the old `-O`'s
range, so none is slower beyond its trials' range. This held, so
combined checks with shared parts are the `-O` default.

**Review.** A reviewing subagent attacked the interactions:
- share's `tested`/`upper` and %r9 facts across forward-deleted checks
  and half checks;
- half's justifying proof when forward reused or renewed it;
- the reused pointer load next to %r9.

It found no change in safety or traps. It built both
`-O --checks=combined --share=upper` and `-O --checks=reference
--share=none`, ran them under `FUGC_SCRIBBLE=1`, and compared stdout,
status and the whole masked stderr. All 192 runnable `tests/c/prog`
programs agreed, 64 of them trapping. So did ten reproducers aimed at
the interactions: frees through calls, a hull then an out-of-bounds
access at a struct end, a null check that does not dominate, loops
with pointer loads and frees, lower-side half checks, writes to
read-only data, and setjmp.

It found one blocker for the default, compile time, now fixed.
`renew_checks` walked up the dominator tree for each (check, source)
pair, and `renew(any)` makes every source of a root a candidate. A
chain of 600 `if` arms took 189 s to compile under combined (40 s
under renew). Dominance is now `dominates_by_interval/3`, and depths
come from one walk of the tree, as in half_check.pl. The same chain
now takes 9 s, and every `tests/c/prog` output is byte-identical to
before under renew, forward and combined. `tests/ifchain.py 600` is in
the Nix check with a 60 s compile limit, which the old code exceeds.

It also noted that under the first version of the default,
`-O --checks=reference` shared parts too. The reference now stays
whole.

**Snapshot.** Against 85a09ae, with the script as it was, 624 of 4956
outputs differ. All of them are `-O` outputs in the temps, inlining
and pointers modes (208 each), and the shared parts are what changed
them. No output without `-O` changed, and none in the stack mode. The
snapshot's modes now spell out `--share=none`, as they already spell
out `--checks=reference`, and with that all 4956 are identical.

### 19. Where `-O` stands (November 2026)

A stocktake at `edfeb0c`, after `-O` became `--checks=combined
--share=upper` (item 18), with real profiles of three builds of each
program:

- `native`: plain clang 20.1.8 `-O2` (nixpkgs `llvmPackages_20`, the
  LLVM Fil-C is built from), the same sources, flags and Nix wrapper as
  filcc. `bench/default.nix` builds it beside `ref`. Its output is
  filcc's byte for byte on every workload (run.py checks).
- `ref`: filcc `-O2`.
- `O`: nanofil `-O` at today's default.

**Programs.** The eleven gate workloads, plus SWI-Prolog 9.2.9's core
(no packages) running its own benchmark suite: the van Roy programs and
later additions, 35 programs, each at 0.02 of its calibrated iteration
count (`bench/swipl.nix`, `bench/swipl.pl`). SWI is the larger program:
its `libswipl` is 9.3 MB of text under filcc. It is configured with
`-O2`, GMP and no tcmalloc. The Fil-C builds apply filnix's port
(`patches/swi-prolog-9.2.9-filc.patch`). The native build does not,
because the patched atom GC crashes without Fil-C. The patch's changes
to the VM are casts that keep pointer provenance (`CODE_PTR`). That
they compile to the same native code is inferred, not checked. The
suite prints only program names and counts, so all three builds print
the same thing. Other programs that nanofil builds (CPython, bash, jq)
were skipped: none has a benchmark ready, and SWI already covers a
large interpreter.

**Method.** Everything ran on swa's core 6 (CCD0), load average
0.1–0.3. `run.py` waited for core 6 and its sibling to idle before each
run. Callgrind ran pinned to CCD1 (cores 8–15 and 24–31) while timings
ran. The tools are in `bench/` and `bench/profile/`:

- `run.py --events E,... --metrics GROUP` counts more PMU events, or
  AMD's pipeline metrics, beside its time.
- `checks.py --categories --variants native,ref,O` sorts every executed
  instruction into a category of its form (below), native builds and
  SWI's `libswipl` included.
- `hot.py` runs `perf record -e {cycles:u,instructions:u}` and reports
  cycles and IPC per function, with names reduced to their C names so
  the three builds line up.

Time and PMU numbers are medians of 11 trials (time) and 7 trials
(counters; the counter passes run separately, so they are not
multiplexed together); SWI's are 5 trials. The callgrind counts include
the Fil-C runtime. Time is task-clock, which also counts the GC
threads, since they share the pinned core.

#### The numbers

| Workload | time ms, native / filcc / nanofil | Gcycles | G instructions | IPC | nanofil ÷ filcc: time (cycles, ins.) | filcc ÷ native: time (cycles, ins.) |
|---|--:|--:|--:|--:|--:|--:|
| zlib `-6` | 93.8 / 134.7 / 272.2 | 0.46 / 0.63 / 1.29 | 0.58 / 1.96 / 6.43 | 1.27 / 3.13 / 5.00 | 2.02 (2.05, 3.28) | 1.44 (1.37, 3.36) |
| zlib `-d` | 9.3 / 18.4 / 32.0 | 0.04 / 0.07 / 0.13 | 0.07 / 0.19 / 0.55 | 1.71 / 2.96 / 4.36 | 1.74 (1.94, 2.86) | 1.97 (1.52, 2.62) |
| bzip2 `-9` | 166.4 / 274.9 / 424.9 | 0.80 / 1.29 / 2.00 | 1.37 / 4.69 / 9.32 | 1.72 / 3.64 / 4.66 | 1.55 (1.55, 1.99) | 1.65 (1.62, 3.42) |
| bzip2 `-d` | 62.1 / 95.2 / 208.8 | 0.30 / 0.42 / 0.98 | 0.46 / 1.43 / 3.75 | 1.57 / 3.37 / 3.82 | 2.19 (2.31, 2.62) | 1.53 (1.44, 3.09) |
| lz4 `-1` | 5.0 / 15.2 / 31.9 | 0.004 / 0.02 / 0.08 | 0.01 / 0.03 / 0.32 | 1.55 / 1.66 / 3.90 | 2.11 (4.31, 10.14) | 3.00 (4.85, 5.19) |
| lz4 `-9` | 104.2 / 159.4 / 319.4 | 0.49 / 0.74 / 1.51 | 1.19 / 2.90 / 7.36 | 2.42 / 3.94 / 4.89 | 2.00 (2.05, 2.54) | 1.53 (1.50, 2.44) |
| lz4 `-d` | 4.3 / 14.1 / 33.9 | 0.007 / 0.03 / 0.09 | 0.02 / 0.07 / 0.39 | 2.32 / 2.73 / 4.20 | 2.40 (3.50, 5.40) | 3.31 (3.69, 4.34) |
| Lua int | 13.7 / 48.8 / 74.6 | 0.07 / 0.23 / 0.35 | 0.35 / 1.16 / 1.95 | 5.35 / 5.12 / 5.63 | 1.53 (1.53, 1.68) | 3.55 (3.49, 3.34) |
| Lua tab | 11.6 / 42.2 / 58.4 | 0.05 / 0.18 / 0.26 | 0.26 / 0.95 / 1.50 | 4.80 / 5.35 / 5.77 | 1.38 (1.46, 1.58) | 3.64 (3.31, 3.70) |
| Lua str | 33.8 / 274.3 / 372.3 | 0.16 / 1.07 / 1.57 | 0.58 / 3.54 / 5.23 | 3.64 / 3.30 / 3.33 | 1.36 (1.47, 1.48) | 8.13 (6.75, 6.12) |
| SQLite | 145.2 / 665.7 / 1174.0 | 0.67 / 2.87 / 5.25 | 2.15 / 11.12 / 20.19 | 3.23 / 3.88 / 3.85 | 1.76 (1.83, 1.82) | 4.58 (4.32, 5.18) |
| **gate geomean** | | | | | **1.79 (2.05, 2.67)** | **2.69 (2.64, 3.74)** |
| SWI suite | 736 / 11746 / 19248 | 3.45 / 49.3 / 83.5 | 12.7 / 142.3 / 238.0 | 3.69 / 2.89 / 2.85 | 1.64 (1.69, 1.67) | 16.0 (14.3, 11.2) |

The gate's ratio to filcc, 1.79, matches item 18's 1.77 within noise;
`-O` has not moved since.

SWI's own clock (`run.pl`'s per-program times at 0.05, the main thread
only, so without the GC threads' time) gives a mean of 0.037 s per
program native, 0.316 s filcc and 0.624 s nanofil: filcc is 8.5× native
and nanofil 1.97× filcc. Per program, nanofil ÷ filcc ranges from 1.66
(sendmore) to 2.36 (divide10), and filcc ÷ native from 4.2 (eval) to
17.7 (sendmore).

Pipeline counters (AMD's PipelineL1/L2 metric groups; percent of
dispatch slots; per thousand instructions), native / filcc / nanofil:

| Workload | branch misses /K | L1d misses /K | frontend % | backend % (memory) | bad spec. % | retiring % |
|---|--:|--:|--:|--:|--:|--:|
| zlib `-6` | 9.4 / 2.8 / 1.0 | 48.9 / 15.3 / 4.7 | 24 / 14 / 7 | 41 (31) / 33 (24) / 14 (11) | 15 / 12 / 7 | 19 / 41 / 72 |
| zlib `-d` | 16.4 / 6.5 / 2.3 | 5.4 / 3.3 / 1.2 | 41 / 37 / 21 | 9 (6) / 14 (12) / 12 (11) | 20 / 12 / 8 | 28 / 33 / 58 |
| bzip2 `-9` | 12.4 / 3.6 / 1.8 | 18.0 / 5.2 / 2.7 | 31 / 15 / 12 | 13 (11) / 15 (12) / 7 (6) | 27 / 19 / 12 | 29 / 51 / 67 |
| bzip2 `-d` | 9.4 / 3.1 / 1.2 | 9.5 / 3.3 / 1.3 | 19 / 14 / 13 | 39 (36) / 26 (21) / 23 (21) | 17 / 14 / 7 | 26 / 46 / 58 |
| lz4 `-9` | 4.1 / 1.6 / 0.7 | 27.0 / 11.2 / 5.0 | 18 / 12 / 9 | 30 (25) / 16 (17) / 7 (13) | 16 / 12 / 6 | 38 / 60 / 76 |
| Lua int | 0.0 / 0.1 / 0.0 | 0.0 / 0.2 / 0.1 | 5 / 9 / 9 | 7 (7) / 11 (14) / 7 (12) | 0 / 0 / 0 | 81 / 79 / 83 |
| Lua str | 1.3 / 1.4 / 1.1 | 3.1 / 13.0 / 10.8 | 15 / 30 / 31 | 12 (17) / 20 (19) / 17 (16) | 11 / 5 / 4 | 58 / 44 / 47 |
| SQLite | 1.0 / 0.4 / 0.2 | 4.9 / 5.3 / 4.1 | 21 / 22 / 31 | 23 (17) / 22 (19) / 12 (10) | 6 / 2 / 1 | 51 / 54 / 55 |
| SWI suite | 0.4 / 1.6 / 1.4 | 3.4 / 13.8 / 10.8 | 11 / 29 / 35 | 25 / 25 / 21 | 3 / 5 / 5 | 61 / 40 / 40 |

(lz4 `-1`/`-d` and Lua tab are left out: they say the same.
`bench/run.py --metrics PipelineL1` reproduces them.)

What the counters say (measured):

- **nanofil's excess is instructions, not stalls.** The three builds
  take about the same number of branch misses and L1 misses in absolute
  terms (zlib `-6`: 5.5M / 5.5M / 6.3M branch misses), so per
  instruction they fall as instructions grow. nanofil's extra
  instructions fill dispatch slots that filcc leaves stalled. Retiring
  rises from 41% to 72% on zlib `-6` and from 60% to 76% on lz4 `-9`;
  IPC reaches 4.4–5.8. Over the gate, nanofil runs 28.9G more
  instructions for 5.98G more cycles: **0.21 cycles per extra
  instruction** (0.15 on zlib `-6`, bzip2 `-9`, Lua; 0.24–0.30 on
  bzip2 `-d`, Lua str, SQLite). The levers below are ranked by
  instructions and converted to time at that rate (inferred: it assumes
  the removed instructions cost what the average extra one does).
- **SQLite and SWI are where nanofil's frontend gets worse** (SQLite
  22% → 31% of slots, bandwidth 10% → 18%; SWI 29% → 35%). SQLite's
  text grows from 8.9 MB to 9.7 MB, `libswipl`'s from 9.3 MB to 13.7 MB. The other binaries grow 1.1–1.8× (zlib 305 KB → 560 KB),
  but their hot loops fit, and their frontend share falls.
- **Fil-C's own cost is also mostly instructions on the compressors**
  (2.4–3.4× native's instructions at 1.4–2.0× native's time: native
  code is stalled on memory and mispredicts, and filcc fills those
  slots). Lua str, SQLite and SWI are different: their cost is the
  runtime (below).

#### Where nanofil's extra instructions go

`checks.py --categories` sorts each executed instruction by its form.
A check is one of item 16's check runs. A Fil-C fast path is a
conditional jump to a block that calls the runtime (poll, store
barrier, ensure-aux, calling-convention check, global initialization),
together with the compare that sets its flags. Header/aux is any other
read of an object's header, or the 48-bit aux mask: pointer loads
decoding the aux word. Frame is any memory operand off `%rbp`/`%rsp`,
plus push/pop. Moves are register-to-register `mov`s. Branch
selection is compares, jumps, `setcc` booleans and constants. Runtime
is everything outside the program's object (`libpizlo`, libc, the
loader). G instructions, nanofil − filcc:

| Workload | total | checks | moves | frame | runtime | alu, extend | branch selection | loads, stores | fast paths, aux | calls |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| zlib `-6` | +4.47 | +0.27 | +1.35 | +1.47 | 0.00 | +0.34 | +0.76 | +0.13 | +0.15 | +0.01 |
| zlib `-d` | +0.36 | +0.05 | +0.12 | +0.12 | 0.00 | +0.03 | +0.01 | +0.01 | +0.01 | +0.01 |
| bzip2 `-9` | +4.66 | +0.53 | +2.03 | +1.21 | +0.03 | +0.44 | +0.18 | +0.15 | +0.08 | +0.02 |
| bzip2 `-d` | +2.32 | +0.13 | +0.43 | +1.46 | 0.00 | +0.17 | +0.05 | +0.02 | +0.05 | +0.01 |
| lz4 `-1` | +0.30 | +0.02 | +0.05 | +0.05 | +0.08 | +0.02 | +0.04 | +0.01 | +0.02 | +0.01 |
| lz4 `-9` | +4.47 | +0.33 | +1.28 | +1.14 | +0.15 | +0.42 | +0.87 | +0.12 | +0.13 | +0.04 |
| lz4 `-d` | +0.32 | +0.01 | +0.06 | +0.07 | +0.06 | +0.02 | +0.05 | +0.02 | +0.03 | +0.01 |
| Lua int | +0.79 | +0.12 | +0.24 | +0.18 | 0.00 | +0.10 | +0.13 | −0.01 | +0.03 | 0.00 |
| Lua tab | +0.55 | +0.10 | +0.17 | +0.11 | 0.00 | +0.06 | +0.08 | 0.00 | +0.02 | 0.00 |
| Lua str | +1.17 | +0.12 | +0.32 | +0.39 | −0.01 | +0.13 | +0.13 | +0.03 | +0.07 | 0.00 |
| SQLite | +8.66 | +0.95 | +2.00 | +1.27 | +2.37 | +0.71 | +0.74 | +0.23 | +0.34 | +0.12 |
| **gate** | **+28.08** | **+2.63** | **+8.04** | **+7.47** | **+2.68** | **+2.45** | **+3.04** | **+0.72** | **+0.93** | **+0.24** |
| share | | 9% | 29% | 27% | 10% | 9% | 11% | 3% | 3% | 1% |
| SWI suite | +33.88 | +4.81 | +5.68 | +10.11 | +2.73 | +3.35 | +2.97 | +1.32 | +3.02 | +0.24 |

Callgrind totals: native 7.07G, filcc 27.32G, nanofil 55.40G on the
gate; native 6.01G, filcc 46.30G, nanofil 80.18G on SWI's suite at
0.005 of its counts. Vectorized instructions are 0.10G (0.4%) of
filcc's gate total and 0.01G of native's: **vectorization is not a
factor** in any of these workloads.

For comparison, the same table for Fil-C itself (filcc − native):

| | total | checks | moves | frame | runtime | alu, extend | branch selection | loads, stores | fast paths, aux | calls |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| gate | +20.25 | +6.59 | +0.60 | +5.51 | +2.57 | +1.33 | +1.44 | +0.75 | +1.30 | +0.05 |
| share | | 33% | 3% | 27% | 13% | 7% | 7% | 4% | 6% | 0% |
| SWI suite | +40.29 | +8.42 | +2.22 | +6.24 | +11.51 | +2.30 | +3.71 | +2.12 | +3.00 | +0.45 |

Fil-C's own cost is checks first (a third), then frame traffic (its
frame records, lowers and spills), then the runtime. Lua str's runtime
is 1.10G and SQLite's 1.26G of their 2.54G and 8.57G. nanofil's excess
on top of that is a different mix: **moves and frame traffic are 56%
of it, checks only 9%.**

#### The causes, one by one

**1. Register-to-register moves: +8.0G (29%); SWI +5.7G.** Measured:
nanofil executes 9.25G moves against filcc's 1.21G. `shapes.py` splits
nanofil's moves on zlib `-6`, bzip2 `-9`, lz4 `-9`, Lua int and SQLite:
3.46G copy a home into a scratch register, 2.33G copy a result back
into a home, and 1.81G copy between homes. In-place zero extensions
(`mov %eax,%eax`) are 0.80G, and moves that are immediately undone
(`A→B, B→A`) only 0.10G. Confirmed in asm: in `mainGtU` (bzip2 `-9`,
5.3M calls), each `block[i1]` access is
`mov %r11d,%r10d` (dead) `; mov %r15,%rax ; mov %r11d,%edx ; add %rdx,%rax ;
mov %rax,%r10 ; … ; mov %r10,%rax`, where filcc has `mov %ecx,%r10d ;
add %r8,%r10`. `XXH32_round` stages every operand through `%eax`
(`mov %ebx,%eax ; imul %r10d,%eax ; mov %rax,%r10 ; mov %r12d,%eax ;
add %r10d,%eax ; mov %rax,%r10`). This is the selection model: each IR
operation computes in the reference stream's scratch registers, and the
register pass maps homes around it. Item 12 found no single local
pattern over 2%. The cause is the model, not a peephole.

**2. Frame traffic: +7.5G (27%); SWI +10.1G.** Measured: nanofil
executes 13.6G frame loads and stores against filcc's 5.5G. The marked
profile (`bench/profile`, `profile.py`) splits nanofil's: 7.8G are
lowers, 3.7G scalar homes left in the frame, 1.5G pointer temporaries,
and the rest prologues. Of the lowers, at least 3.4G are loads and
stores around pointer arithmetic (a flight reads its donor's entry and
writes its own), 2.0G reload a lower for an access, and 1.6G are phis
(subcategories over 1% of a workload only, so lower bounds). Confirmed in asm:
`mainGtU` reloads `block`'s lower (`mov -0xf0(%rbp),%rcx`) and stores
it to `&block[i]`'s entry (`mov %rcx,-0xe0(%rbp)`) on every byte
compared. In `longest_match` (24M iterations) the same lower is stored
three times per iteration (`-0x158`, `-0x160`, `-0x158`), and the
loop-carried scalars (`chain_length`, `cur_match`, `wmask`, `prev`'s
address) live in the frame. filcc keeps them in registers. Prologues
add to it: `mainGtU`'s is 35 instructions against filcc's 22. Its five
callee-saved registers are saved with frame stores, four root slots are
zeroed, and its five stack arguments are copied into frame slots.
filcc's prologue has its frame record and pushes. How much of filcc's
5.5G is lowers is not measured (it has no marks).

**3. Branch selection: +3.0G (11%).** Measured as compares +0.81G,
jumps +1.28G, constants +0.68G and booleans +0.27G. In asm,
`longest_match`'s `if (a != b || c != d || …) continue;` becomes, per
term, `mov $0x1,%r10d ; mov $0x1,%r10d ; jmp ; test %r10d,%r10d ; je`.
The constant is set twice and then tested, where filcc jumps straight
from the compare. `--chain_length != 0` becomes `cmp $0x0 ; setne ;
movzbl ; mov ; test ; je`. Item 2's branch selection does not reach a
chain that merges constants into a phi before the test (seen in this
asm; not counted separately).

**4. Runtime: +2.7G (10%), almost all SQLite (+2.37G).** Measured from
callgrind's callers:

- **Allocation.** nanofil's SQLite calls `filc_allocate` 17.6M times,
  against filcc's 57k. These are address-taken locals passed to callees
  that are not inlined, so they escape and become heap objects. For
  example, `sqlite3VdbeRecordCompareWithSkip` has seven allocation sites
  (3.5M calls), among them `u32 serial_type`, whose address
  `getVarint32` passes to `sqlite3GetVarint32`. LLVM inlines those
  callees and FilPizlonator then finds the allocas non-escaping.
  `filc_allocate`, `verse_local_allocator_allocate` and
  `filc_thread_track_object` take 1.29G against filcc's 0.16G.
- **memcpy.** nanofil's calls to `memcpy` reach libc's pizlonated
  `memcpy` → `zmemmove` → `native_thunk_zmemmove` →
  `filc_native_zmemmove`: 19.2M calls into the chain, 1.32G. filcc
  calls `filc_memmove` directly (3.7M calls, 0.41G).

**5. Checks: +2.6G (9%); SWI +4.8G.** 1530M checks against filcc's
1175M, at 6.0 instructions per check against 5.6. This filcc build
differs from item 16's (filcc is not deterministic and the gate has no
`ref/` pin), so its lz4 `-9` has 101M checks rather than 116M. Item 16's
candidates and M7 own the rest.

**6. ALU and extensions: +2.45G (9%).** Address arithmetic that filcc
folds into addressing modes or `lea` (`mov %r15,%rax ; add %rdx,%rax`
for `lea (%r15,%rdx),%rax`), and 32-bit values extended before use.
This is part of cause 1's selection model. Measured only as a
category; not split further.

**7. Global getters: about 0.8G on the gate, 1.6G on SWI (inferred from
measured parts).** nanofil reaches every global through its getter
function. filcc addresses a global defined in the same unit directly
when it needs no initialization (`lea pizlonatedDO_crc_braid_table+0x10(%rip)`).
Measured: 40M getter calls on the gate, among them zlib's
`crc_braid_table` (4.2M), bzip2's `BZ2_crc32Table` (4.2M), SQLite's
`sqlite3SmallTypeSizes` (4.3M) and lz4's `PRIME32_1`/`PRIME32_2` (2.1M,
a `static const U32` read in `XXH32_round`). SWI makes 55M calls of
`jmp_table` (VM dispatch) and 22M of `PL_global_data` at 0.005 of its
counts (from the 7-instruction getter body's count). The getter
bodies execute 0.28G (gate) and 0.56G (SWI). Each call also costs about
13 instructions at the call site: arguments, origin, and a full check
of the returned pointer (from the asm of `XXH32_round`), so ≈0.5G more
on the gate (inferred). In the table they are spread over fast paths,
loads, calls, moves and checks.

**8. Calls that filcc inlines: +53M program calls on the gate (bzip2
`-9` +2.2M, lz4 `-9` +15.9M, lz4 `-1`/`-d` +2.1M each, Lua +2M,
SQLite +27M).** Measured: call/ret instructions themselves are only
+0.24G. The cost is in the prologues, epilogues and argument traffic,
which the frame and move categories count: `XXH32_round`'s prologue is
20 instructions and its epilogue 8, and `mainGtU`'s are 35 and 12.
**≈2G at about 40 instructions a call (inferred from those two
functions).** A larger effect is what inlining enables: filcc's
`LZ4HC_compress_generic_noDictCtx` has everything inlined, while
nanofil's `LZ4HC_InsertAndGetWiderMatch` (53% of lz4 `-9`'s cycles),
`LZ4HC_countBack`, `LZ4_count`, `XXH32_round` and `XXH_readLE32` are
calls. All of them are `LZ4_FORCE_INLINE` (`always_inline`). bzip2's
`mainQSort3`, `mainSort`, `mainSimpleSort`, `copy_input_until_stop` and
`generateMTFValues` are static functions with one call site. SWI's
`pl-inline.h` helpers (`QueryFromQid`, `newChoice`, `linkValI`,
`setGenerationFrame`, `__do_undo`) execute 4.3G in nanofil and nothing
in filcc, where they are inlined. `inline.pl` takes only leaf callees of
at most 120 instructions, and `always_inline` is only a hint to it
(`c_types.pl`). Cause 4's
allocations are also a consequence of calls that were not inlined.

**Not causes.** Vectorization: 0.4% of filcc's instructions, see above.
Layout: only SQLite's and SWI's frontends get worse (above), by 6–9
points of slots. Polls: 0.7G in
nanofil (marked profile), against 0.64G of fast paths of every kind in
filcc. SWI's
**Fil-C** cost is the runtime: on the pinned core, `libpizlo` takes 65%
of filcc's cycles (32.0G of 49.6G per run at 0.02). Of that,
`mark_parallel_worker` (GC marking, on the same core as the mutator) is
43%, allocation 8%, and `_Atomic` pointer loads and stores (the port
makes SWI's lock-free pointers atomic) 6%. nanofil's SWI spends 45.4G
there, because it allocates more (cause 4: `filc_allocate` is 7.7% of
its cycles). Its own code takes 39.3G against filcc's 16.8G (2.34×).

#### Hottest functions

`hot.py`, per build: share of cycles, Mcycles per run, IPC. A dash means
the function was inlined, or for the runtime, absent.

| Workload | function | native | filcc | nanofil |
|---|---|--:|--:|--:|
| zlib `-6` | longest_match | 74%, 340, 1.16 | 62%, 387, 2.77 | 63%, 790, 5.24 |
| | deflate_slow | 18%, 84, 1.43 | 24%, 148, 3.41 | 21%, 264, 5.06 |
| zlib `-d` | inflate_fast | 85%, 37, 1.49 | 68%, 45, 2.52 | 58%, 72, 4.15 |
| | crc32_z (+ getter `crc_braid_table`) | 9%, 4, 4.03 | 15%, 10, 5.99 | 27%, 34, 5.47 (+5%, 6) |
| bzip2 `-9` | BZ2_blockSort (nanofil: mainQSort3 / mainSort / mainSimpleSort) | 58%, 463, 1.48 | 42%, 546, 3.13 | 19% + 11% + 10%, 797 |
| | mainGtU | 15%, 116, 1.72 | 21%, 270, 3.27 | 16%, 329, 4.70 |
| | copy_input_until_stop | – | – | 14%, 274, 6.50 |
| bzip2 `-d` | BZ2_decompress | 58%, 172, 1.92 | 67%, 282, 3.89 | 82%, 799, 3.86 |
| lz4 `-9` | LZ4HC_compress_generic_noDictCtx (nanofil: callees) | 99%, 488, 2.42 | 98%, 719, 3.99 | – |
| | LZ4HC_InsertAndGetWiderMatch / countBack / LZ4_count | – | – | 53% / 16% / 14%, 805 / 241 / 207 |
| lz4 `-1` | XXH32_round / XXH_readLE32 | – | – | 26% / 25%, 22 / 21 |
| | `[libpizlo]` and the loader | – | 50%, 9 | 22%, 19 |
| Lua int | luaV_execute | 99%, 65, 5.33 | 96%, 226, 5.05 | 92%, 320, 5.59 |
| | luaV_mod | – | – | 5%, 19, 7.70 |
| Lua str | `[libpizlo]` | – | 50%, 545, 2.32 | 43%, 674, 2.37 |
| | `[libc]` | 14%, 23, 4.02 | 9%, 94, 4.71 | 8%, 131, 3.91 |
| SQLite | sqlite3VdbeExec | 25%, 172, 2.93 | 41%, 1195, 3.80 | 21%, 1124, 3.87 |
| | `[libpizlo]` | – | 14%, 396, 3.47 | 21%, 1119, 3.68 |
| | `[libc]` | 13%, 92, 3.56 | 2%, 57, 4.88 | 4%, 214, 3.78 |
| SWI suite | `[libpizlo]` (mark_parallel_worker) | – | 65% (43%), 31988 | 53% (33%), 45442 |
| | PL_next_solution | 5%, 167, 3.85 | 3%, 1373, 4.43 | 7%, 6130, 3.50 |

`sqlite3VdbeExec` costs nanofil no more cycles than filcc. filcc inlines
more into it, and nanofil's extra time is in the callees and the
runtime. In `luaV_execute`, nanofil runs at 1.42× filcc's cycles and
higher IPC.

#### Levers, ranked

Yields are on the gate. "Instructions" is the measured excess the lever
addresses; that bounds it. "Cycles" converts at 0.21 cycles per
instruction, against nanofil's 13.5G gate cycles per run of all eleven
workloads (inferred). "Contract" says whether the lever needs a reviewed
change to the trap, evidence or GC-root contract.

| # | Lever | Instructions (bound) | Cycles, share of nanofil's | Contract |
|---|---|--:|--:|---|
| 1 | **Selection into homes**: select each operation with its operands' and destination's homes known (three-address forms, `lea`, operate on homes), not through `%rax`/`%rcx` and copies | moves +8.0G, part of alu +2.45G; half of it ≈ 5G | ≈1.0G, 7% | none (emitter and register pass; the register checker must accept the forms) |
| 2 | **Inlining beyond small leaves**: honour `always_inline`, inline static functions with one call site and non-leaf callees within a budget; escape analysis then keeps SQLite's out-parameter locals off the heap | ≈2G call overhead + 1.1G allocation runtime, plus what inlining enables (lz4 `-9`, bzip2 `-9`, SWI's 4.3G of helpers) | ≥0.6G, ≥5% | none for traps (inline.pl already keeps polls by block order); compile time needs a budget |
| 3 | **Lowers in the frame**: one `lowers[]` entry for a flight and its single-definition donor (item 17's lower root), stores only where the entry changes | flights' lower stores 3.4G, part of the 2.0G reloads | ≈0.7G, 5% | **GC-root contract**: which entries hold a live pointer's lower at a safepoint; needs review. Contract, checker and opt-in `--lowers=shared`: [lowers.md](lowers.md) |
| 4 | **Short-circuit and loop conditions**: branch on the compare where a chain of `||`/`&&` merges constants into a phi that is then tested | branch selection +3.0G; the chains are the part shown in asm (not split) | ≤0.6G, ≤5% | none |
| 5 | **Globals without getters**: address a same-unit global that needs no initialization directly, as filcc does; fold reads of `static const` scalars | ≈0.8G (0.28G bodies measured, call sites inferred); SWI ≈1.6G | ≈0.17G, 1%; zlib `-d` and lz4 `-1`/`-d` 10–15% of their instructions | none for traps; an ABI fact to establish (when filcc skips the getter) in abi-findings.md |
| 6 | **memcpy straight to `filc_memmove`**, as filcc calls it | SQLite 0.9G | ≈0.2G (SQLite 4%) | the error a bad copy reports may change; check the observation contract |
| 7 | **Remaining checks** (item 16's list: loop guards, hoisting, backward propagation) | +2.6G (+355M checks) | ≤0.55G, ≤4% | trap timing for hoisting and merging (6c-2); evidence for the rest |
| 8 | **Scalar homes left in the frame** (live-range splitting, 3d) | 3.7G scalar frame traffic in nanofil | ≤0.8G, ≤6% | none |

Levers 1, 3 and 8 overlap: all three are register allocation seen from
different sides. Lever 2 also shrinks 1 and 3 where inlined callees
lose their prologues. Item 12's local measurements (each pattern under
2%) do not contradict lever 1. Moves are 17% of nanofil's instructions
in aggregate, but no single local rewrite reaches more than a sliver,
so the selection model has to change.

**Measured and inferred.**

Measured:
- times, counters and categories;
- the per-function cycles;
- the call, getter and allocation counts (callgrind's call records);
- the move shapes;
- the marked profile's frame split.

Confirmed by reading asm:
- the moves and frame traffic in `mainGtU`, `XXH32_round` and
  `longest_match`;
- the branch chains in `longest_match`;
- the getter calls (`XXH32_round`) and filcc's direct global address
  (`crc32_z`);
- the allocation sites in `sqlite3VdbeRecordCompareWithSkip`.

Inferred:
- the 0.21 cycles-per-instruction conversion;
- the call-site cost of getters and the per-call overhead of calls
  that are not inlined (from two functions' prologues);
- that SWI's patched VM casts compile to the same native code;
- every yield in the levers table beyond its measured bound.

**Reproduce.**

```sh
nix build --impure -f nanofil/bench -o nanofil/bench/out --argstr only O
nix build --impure -f nanofil/bench/swipl.nix -o nanofil/bench/swipl
cd nanofil/bench
python3 run.py --modes ref,O,native --trials 11
python3 run.py --modes ref,O,native --events cycles:u,branches:u,branch-misses:u,L1-dcache-load-misses:u
python3 run.py --modes ref,O,native --metrics PipelineL1    # and PipelineL2
VALGRIND=… taskset -c 8-15,24-31 python3 profile/checks.py --builds out --variants native,ref,O --categories
python3 profile/hot.py
```

#### Levers 1 and 8: selection into homes, and what keeps homes in the frame

**What is different at scale.** Item 12 measured single local patterns
(each under 2%). Classifying every executed register-to-register move
by its straight-line context (bzip2 `-9`, zlib `-6`; a scratch script
over callgrind) shows why no one rewrite reached them. Most moves are
not one pattern but the same cause in many forms: an operation's
operands and result go through the reference stream's scratch
registers, and step 3b's rewrite can only forward a copy within its
shape. It never chooses another register for a result, never makes an
add a `lea`, and must keep every home register equal at every region
end, so a home register free for a while is never used as scratch.
bzip2 `-9` (2.13G moves, 22.9% of its instructions): scratch → home
read by another move 0.41G, home → scratch already holding it 0.33G,
copies before a two-address add 0.29G, home → scratch live at a
boundary 0.28G, in-place zero extensions 0.13G. zlib `-6` (1.39G,
21.6%) has the same classes in a different order.

**The change.** Under `-O` each straight-line region of the validated
3a stream is allocated again (`amd64_regs.pl`, `alloc_rewrite/5`;
`--operands=regions`, the default, `--operands=rewrite` keeps step
3b). It runs A's region on the operand checker's own symbolic values
(`paired/7`, `move_state/3`) and builds B line by line: each register
source reads any register that holds A's value (or an immediate); a
result goes where it is needed at the region's end, else into A's
register, else into any register whose value is not needed; a
two-address destination is a register already holding the input (or
the other input of a commutative form), a `lea` when the flags are
dead, or a copy; live values reach their end registers by a parallel
move. Home registers that hold no live home are free. Lines it does
not model (division, partial writes, SSE, `%cl` shifts, `setcc`) keep
A's registers. A region falls back to step 3b's rewrite when the
allocation fails or is longer. The trusted change is the checker
amendment in step 3b above, reviewed before this became the default.

`mainGtU`'s byte compare goes from eight register moves to three;
`XXH32_round` no longer stages operands through `%eax`
(`movl (%rax),%eax; imull %ebx,%eax; addl %r12d,%eax`).

**Gate**, final build against the previous `-O` (`b23af4e`), 11 trials
on core 14 after `run.py` waited 718 s for it to idle (cycles and
instructions are user counts), ratio to filcc `-O2`, with the trials'
range of time ratios:

| Workload | instructions, ratio | instructions, G | cycles, G | time ratio (range) |
| --- | --: | --: | --: | --: |
| zlib -6 | 3.28 → 2.73 | 6.43 → 5.35 | 1.197 → 1.084 | 1.89 (1.85..1.93) → 1.71 (1.69..1.92) |
| zlib -d | 2.86 → 2.36 | 0.555 → 0.458 | 0.127 → 0.114 | 1.59 (1.57..1.67) → 1.46 (1.45..1.49) |
| bzip2 -9 | 1.99 → 1.68 | 9.32 → 7.89 | 2.047 → 1.880 | 1.54 (1.52..1.57) → 1.42 (1.41..1.47) |
| bzip2 -d | 2.62 → 2.43 | 3.75 → 3.47 | 0.976 → 0.958 | 2.20 (2.14..2.30) → 2.17 (2.14..2.25) |
| lz4 -1 | 10.10 → 9.48 | 0.316 → 0.297 | 0.0807 → 0.0806 | 2.03 (1.97..2.48) → 2.03 (1.93..2.20) |
| lz4 -9 | 2.54 → 2.26 | 7.36 → 6.56 | 1.407 → 1.326 | 1.98 (1.95..2.02) → 1.87 (1.85..1.91) |
| lz4 -d | 5.40 → 4.95 | 0.392 → 0.360 | 0.0886 → 0.0871 | 2.31 (2.21..2.43) → 2.28 (2.24..2.57) |
| lua int | 1.68 → 1.48 | 1.95 → 1.72 | 0.327 → 0.300 | 1.51 (1.47..1.57) → 1.41 (1.39..1.47) |
| lua tab | 1.58 → 1.39 | 1.50 → 1.32 | 0.251 → 0.231 | 1.41 (1.39..1.48) → 1.30 (1.27..1.38) |
| lua str | 1.48 → 1.40 | 5.25 → 4.97 | 1.776 → 1.680 | 1.44 (1.33..2.72) → 1.38 (1.32..2.00) |
| sqlite | 1.81 → 1.69 | 20.20 → 18.77 | 5.77 → 5.54 | 1.77 (1.70..2.45) → 1.70 (1.65..1.81) |
| geomean | 2.67 → 2.38 | | | 1.76 → 1.67 |

(These ratios are on core 14, against item 19's core 6, so filcc's
times differ from item 19's table.) Instructions fall 11% (geomean),
4–18% per workload; the gate's excess over filcc falls by 5.6G
instructions, the size item 19 estimated. Cycles fall on every
workload (lz4 `-1` by 0.1%), time by 5% geomean, and no workload is
slower, so `--operands=regions` is the `-O` default.

SWI-Prolog's suite (`bench/swipl.nix`, 0.02 of its counts, 3 trials on
core 13 under a load average of 45–65; the previous `-O` is the
stocktake's build, whose `nanofil/src` is `b23af4e`'s): user
instructions 239.4G → 231.5G (−3.3%), cycles 149.9G → 127.2G,
task-clock 1.61 → 1.38 of filcc's. Its output equals filcc's. The time
and cycle drops are larger than the instructions explain and the
baseline's trials ranged 1.08..3.42 under that load, so only the
instruction count is firm. (The filcc `ref` build of `swipl.nix` failed
at this commit with `gmp.h` not found, a build-environment failure
outside nanofil; the run used the `ref` built an hour earlier from the
same sources and flags.)

**Compile time.** `lvm.i` with `-O`: 68.7G user instructions before,
80.5G after (+17%; a first version was +25%, cut by skipping regions
without moves, not building step 3b's rewrite when the allocation is
already minimal, and finding a frame cell by its value instead of
scanning). `sqlite3.c -O` measured +32% user time on the first version
under load (279 s → 370 s), peak RSS unchanged (2.16 GB). The check
compiles within its timeouts; under swa's load of 70–80 some vector
progtests' 20 s compile limit was reached and passed on rerun.

**Lever 8: why scalar homes stay in the frame.** The allocator's
reason for each home of the hottest files, joined with callgrind's
per-instruction counts of the frame accesses (share of each workload's
instructions):

| Workload | crossing a call (callee-saved only) | pressure, no call | given a register |
| --- | --: | --: | --: |
| zlib -6 | 8.8% | 1.5% | |
| lz4 -9 | 11.3% | 1.2% | |
| lua int | 5.2% | 0% | |
| bzip2 -9 | 3.1% | 0.3% | |

No home stayed in the frame because of setjmp, an unsupported
function, a value live at entry or a 32-bit store: all of it is homes
competing for the five callee-saved registers because they are live
across a call. In `longest_match` the only calls are cold slow paths
(two `filc_pollcheck_slow`, two `filc_allocate`). Treating poll, store
barrier and ensure-aux slow paths as not clobbering `r10`/`r11`
(scratch experiment, checks off, not emitted) moves zlib `-6`'s
crossing share from 8.8% to 0.7% and gives 2.6% of its instructions a
register; 7.5% then stays as plain pressure. lz4 `-9` gains 4.5% and
keeps 8.6% crossing real calls. In
`LZ4HC_InsertAndGetWiderMatch` the calls are real (`LZ4_count`,
`LZ4HC_countBack`, `LZ4HC_countPattern`, `LZ4HC_Insert`); the inlining
thread removes them. So lever 8's next step is not live-range
splitting but a slow-path convention: the cold runtime calls save the
caller-saved registers they use, and the checker's call rule exempts
them. That changes what the register checker assumes about those
calls (a contract, with the runtime's save code to audit), and is left
for a reviewed proposal. Splitting reaches only the pressure column.

### Projection

From the profile's shares: items 1–4 leave the compressors at about 3–4×
filcc's instructions and Lua at about 3×; items 5 and 6 bring them to
about 2–3×. Reaching 1.5–2× in instructions also needs check hoisting
and better addressing. Time should improve more than instructions where
phi chains and frame traffic limit IPC.

### 20. Inlining beyond small leaves (`--inline=wide`, November 2026)

Item 19's lever 2. `--inline=wide` replaces item 4's two rounds of
small leaves with one walk of the call graph, callees before callers.
Each function takes its admitted calls; with `--simplify=full` (the
`-O` default) it is then promoted, copy-propagated and simplified, and
that body is what its callers inline. Depth is unbounded and sizes are
measured after preparation. It runs where `small` runs, first in `o1`,
on unchecked IR before promotion, so pizlonation, checked-IR
validation, check reuse, emission and the register checkers see
ordinary code. No checked-IR contract changes. Output without `-O` is
byte-identical (snapshot). The promotion changes below are shared by
every `-O` mode, so `-O --inline=small` and `none` change too: float
locals and split structs promote there as well.

#### Contract, extending item 4's

Item 4's contract holds: the transformation, renaming, source
contexts, panic origins (A), block placement and polls, function
identity, allocations that stay fresh per execution, and the
`allocs_ok/2` rule (a callee's local alloc must promote or escape). What
changes is which callees and callers are eligible.

| Case | Rule | Why |
|---|---|---|
| Recursion | A function on a cycle of direct calls (a self-call included) is neither a callee nor a caller (`cyclic_functions/3`) | recursion depth before stack overflow is unchanged; a recursive frame never grows |
| Non-leaf callees | admitted: the callee's own calls were already inlined or left as calls, its body is final when its callers see it | the walk is a post-order of an acyclic graph, so every callee is complete before its callers |
| setjmp | no returns-twice callee (`setjmp_func/1`) and no setjmp caller | as item 4 |
| Variadics | no callee with `va_args` (its entry's argument snapshot); a variadic caller is fine | as item 4 |
| VLAs and `alloca` | no callee with a dynamic-size `alloc` | inlined, it would allocate per call in the caller's frame |
| Constant allocs | any size, if each promotes or escapes (`allocs_ok/2`) | an escaping one is a heap object per execution inlined or not; a non-escaping one that could not promote would become a per-call heap object |
| Static locals | unaffected: a `static` local is a module data item reached through `global(S)`, the same symbol from every inlined copy | no copy of the data is made |
| Address-taken functions | inlinable at direct call sites; the function, its getter and entries stay while anything refers to them (data item, alias, operand), so its address and indirect calls are unchanged. A `single` callee must have no reference other than its one call | address identity |
| `noinline` | honoured from any declaration of the function: never a callee. The frontend keeps the attribute out of the IR (`c_lower:c_module/3`), which needs no grammar change. The C23 spelling `[[gnu::noinline]]` is not recognised yet | as filcc |
| Recursion through function pointers | not seen: only direct calls form cycles, as in `small` | an inlined callee that calls back through a pointer grows that frame once per level, bounded by the caps |
| `always_inline` | admitted into any eligible caller, ignoring the caller caps, up to 4000 instructions | as clang, which inlines them all |
| Tuple returns | admitted: each `rets([A, B])` jumps to the join, which takes one phi per word | `LZ4HC_InsertAndGetWiderMatch` returns a 12-byte struct |
| Unreferenced statics | a local function that no exported or weak function, data item or alias reaches afterwards is dropped, with its context | nothing can observe it; a `single` callee would otherwise be emitted twice |

Budgets (`inline.pl`):

| Callee class | Admitted when |
|---|---|
| `always_inline` | callee at most 4000 instructions; any eligible caller |
| `single` (one direct call site, no other reference) | callee at most 500; caller at most 2000 before inlining and at most 2000 after |
| `plain` | as `small`: callee at most 120, caller at most 2000, growth at most half the caller or 120 |

Item 4 found that without a caller cap SQLite got slower
(`sqlite3VdbeExec`'s frame grew). `sqlite3VdbeExec` (13k instructions)
stays outside every cap but `always_inline`, and SQLite has only one
`always_inline` function. A first version allowed `single` callees up
to 1000 instructions, growing callers to 4000: sqlite3.c's middle end
took 108 s against 77 s, and `selectExpander` grew from 925 to 2654
instructions. The 500/2000 caps cost lz4 and SQLite nothing measurable
(table below).

#### Promotion changes it needs

Inlining only helps an out-parameter if the inlined local then promotes.
Three locals in the hot callees did not:

1. **Float slots** (`escape.pl`). A `load(s)` or `load(d)` made its
   alloc escape, so `double` locals stayed heap objects (item 4's
   "Not inlined yet"). Now a float load is a slot access of width `s`
   or `d`. Promotion takes a float slot only when every reachable load
   of it follows a store to it on every path from the alloc
   (`float_roots_stored/4`, a forward must-analysis). Without that
   rule, Lua's `luaV_execute` took 166 `d` phis at its dispatch, which
   carried the initial zero of `op_arithf`'s locals round the loop
   (their reads are guarded by the test that a store happened, which
   the CFG does not see). The function doubled in size, and Lua int and
   tab doubled in instructions. `local_storage.pl` still keeps float
   loads out of named locals (`load_width/2`).
2. **Long-and-word structs** (`promote.pl`, `split_words/8`). A 12-byte
   struct of three words copied as an `l` and a `w` and read as words
   (`LZ4HC_match_t`) had overlapping slots. When splitting each
   overlapped `l` access into two `w` accesses (the low word at the
   offset) makes the alloc promotable, promote rewrites them first. The
   bytes read and written are the same, so the rewrite needs no
   promotion after it.
3. **Escape through calls** is item 19's cause 4: an address passed to
   a call escapes. Inlining is the fix. `escape.pl` could also keep a
   local unescaped across a call to a callee known not to retain or
   compare the pointer, but that needs an interprocedural summary
   (callee parameter: only loaded and stored through, at offsets within
   the object, never stored, returned, compared or passed on). It also
   needs promotion across the call to keep the memory, since the callee
   writes it. That means named local storage for the object and a
   lowering that passes it to the callee, which local storage forbids
   today: a local object's address is never a value. It is a
   checked-IR contract change for review, not part of this item. For
   SQLite's `sqlite3GetVarint32` and `getVarint32` the callee is small
   and inlining removes the call, which is simpler.

#### Results: the `-O` default

Gate on swa's core 6 under load (`--busy 0.1`, 11 trials, `run.py
--events cycles:u`). The baseline `O` is b23af4e3daa4's `-O`, and
`O-wide` is this change's `-O --inline=wide`, now `-O`. Time ratio to
filcc `-O2` (instruction ratio), with the trials' range:

| Workload | `O` | `O-wide` | instructions | cycles |
|---|--:|--:|--:|--:|
| zlib -6 | 2.00 (3.28) 1.97..2.04 | 2.03 (3.28) 1.99..2.07 | 6.435G = | 1.260G → 1.284G |
| zlib -d | 1.70 (2.86) | 1.69 (2.86) | = | = |
| bzip2 -9 | 1.54 (1.99) | 1.54 (1.97) | −1.1% | = |
| bzip2 -d | 2.19 (2.62) | 2.19 (2.62) | = | = |
| lz4 -1 | 2.20 (10.14) | **1.89** (7.22) | −29% | −25% |
| lz4 -9 | 2.02 (2.54) | **1.65** (1.89) | 7.365G → 5.487G | 1.485G → 1.210G |
| lz4 -d | 2.53 (5.40) | **2.21** (4.14) | −23% | −23% |
| lua int | 1.40 (1.68) | 1.38 (1.68) | = | −2% |
| lua tab | 1.33 (1.58) | 1.32 (1.58) | = | = |
| lua str | 1.37 (1.47) | 1.35 (1.43) | −2.7% | −2.4% |
| sqlite | 1.77 (1.82) | **1.64** (1.71) | 20.19G → 19.05G | 5.263G → 4.916G |
| **geomean** | **1.78 (2.67)** | **1.69 (2.44)** | | |

zlib's instructions are identical, so its 1.5% is noise; its ranges
overlap. No workload is slower beyond its range.

**Allocations** (`filc_allocate` calls, callgrind):

| Workload | `O` | `O-wide` |
|---|--:|--:|
| sqlite | 17.59M | **11.03M** |
| lz4 -9 | 2.47M | 2.47M |
| bzip2 -9 | 31k | 31k |
| SWI suite at 0.005 | 48.87M | 48.13M |

The SWI `O-wide` build counted here predates the review's fixes below;
the others are the final code.

- On SQLite, `sqlite3VdbeRecordCompareWithSkip` falls from 3.50M to
  1.77M. `vdbeSorterCompareText`, `fillInCell`, `dekkerMul2` and
  `insertCellFast` leave the top callers.
- What remains in `sqlite3VdbeRecordCompareWithSkip`:
  - its 56-byte `Mem`, passed to `sqlite3VdbeSerialGet` (197
    instructions) and to `vdbeCompareMemStringWithEncodingChange`,
    which is `noinline`;
  - `u64` out-parameters of `sqlite3GetVarint` (142 instructions, over
    the plain cap of 120), from inlined copies of `sqlite3GetVarint32`,
    and one `u32` for a `sqlite3GetVarint32` call left outside the
    caller's growth budget;
  - six 8-byte locals whose only escape is an 8-byte `memcpy` call
    (such as `memcpy(&pMem->u.r, &x, sizeof(x))`). If escape and
    promotion read a constant-size `memcpy` as a load and a store, they
    would stay local.
- `sqlite3BtreeInsert` (2.89M) keeps its `int` out-parameters for
  `btreeMoveto`, `ptrmapPut` and `allocateBtreePage`, and 24- to
  48-byte structs passed to `sqlite3BtreeIndexMoveto`,
  `btreeOverwriteContent` and `clearCellOverflow`. These are the cases
  point 3 above describes.
- lz4's 2.47M are `LZ4HC_compress_hashChain`'s; their call sites moved
  there.
- On SWI, the largest allocating caller is `valueExpression` (8.95M of
  48M), whose allocation is the exception frame of `EXCEPTION_GUARDED`
  (pl-incl.h): a `setjmp` buffer whose address goes into the thread's
  state. It escapes by design, and inlining cannot help. The next ones,
  `do_unify` (6.0M) and `evalExpression` (3.3M), are not examined yet.

**SWI-Prolog** (bench/swipl.nix, `swipl.pl` at 0.02, core 6, 7
trials): 1.60× filcc (1.54..1.68) → 1.58× (1.54..1.66), within range.
Instructions 238.22G → 235.68G (−1.1%), cycles 85.79G → 85.29G
(−0.6%). The `O` build is b23af4e3daa4's.

**Compile time and memory.**

- sqlite3.c, three compiles at once under the 4 GB limit:
  - b23af4e's `-O`: 263.8 s user, 2.16 GB peak.
  - This change's `-O --inline=small`: 267.6 s, 2.16 GB.
  - Wide: 350.4 s (+33%), 2.19 GB (+1.4%).
  - The middle end costs the same, 77 s under wide and under small. The
    extra time is the backend's, on 14% more assembly (59 MB against
    52 MB) in larger functions.
- Under SWI's default 1 GB stack, sqlite3.c overflows in both: b23af4e's
  `-O` after 70 s, wide after 164 s. nanofil-cc retries both with 4 GB.
  Item 11's result for sqlite3.c no longer held before this change.
- The SWI-Prolog build (103 files, both on chapel): 686.9 s → 730.9 s
  user (+6.4%). The largest file's peak goes from 386 MB to 586 MB.
  `swipl.nix` builds now write the sum to `compile-time`, and `--argstr
  only O,ref` builds only the builds named.

**Review.** A reviewing subagent attacked the change. It found:

1. Promotion changes alter `-O --inline=small` and `none` output. They
   are kept, and the text above now says so. Output without `-O` is
   byte-identical: the snapshot against b23af4e3daa4 differs in 252 of
   4974 outputs, all in the `-O` modes.
2. Splitting a `store(l, global(G))` in plain mode made invalid IR.
   Fixed: only temporaries and constants split.
3. A split was kept when the alloc then failed to promote, doubling
   its checked accesses. Fixed: a split stands only if every split
   alloc promotes.
4. `noinline` on a prototype was missed. Fixed: the attribute is merged
   from every declaration. The C23 `[[gnu::noinline]]` spelling is
   still unseen.
5. Dropping a function could change the module's mode. Fixed: the drop
   is skipped then.

It confirmed the split arithmetic, the float-slot must-analysis, name
and context nesting, call-site counting and the post-order. Each of the
new unit tests fails with its bug planted (16 planted bugs).

**Default.** `-O` now means `--inline=wide`. The gate geomean improved
5% (1.78 → 1.69) with no workload slower beyond its range. Compile time
is +33% on sqlite3.c and +6% on SWI-Prolog, with flat memory except one
SWI file. `-O --inline=small` stays selectable. `nix/check.nix` runs
its difftest and programs, and the snapshot's `I.`/`P.` modes pin it.


## Results of this round

### Item 1: switch dispatch by binary search

The gate at `ab05a5b` and with item 1, `-O` time ratio to filcc `-O2`
(instruction ratio); `*` marks a row whose `-O` trial times overlap the
previous column's:

| Workload | ab05a5b | item 1 |
|---|--:|--:|
| zlib -6 text | 4.59 (5.97) | 4.54 (5.97)* |
| zlib -d text | 3.36 (4.62) | 3.21 (4.60)* |
| bzip2 -9 text | 3.59 (3.97) | 3.59 (3.97)* |
| bzip2 -d text | 6.22 (4.65) | 6.20 (4.65) |
| lz4 -1 random | 3.95 (23.91) | 3.72 (23.16)* |
| lz4 -9 text | 6.49 (6.00) | 6.56 (6.31)* |
| lz4 -d text | 6.48 (18.22) | 5.94 (17.93)* |
| lua int | 6.33 (6.12) | 4.30 (3.93) |
| lua tab | 6.24 (5.76) | 4.12 (3.77) |
| lua str | 1.91 (2.10) | 1.86 (2.03)* |
| geomean | 4.61 (6.30) | 4.16 (5.76) |

Lua's integer loop and table reads execute 36% fewer instructions (7.27G
to 4.65G, 5.66G to 3.63G) and take 32–34% less time; nothing else moves
beyond noise. bzip2 `-d`'s ranges separate by 1% (581 to 588 ms), with
identical instruction counts: layout noise. The filcc builds were
rebuilt between the two runs, and lz4's is not reproducible: its `-9`
runs 2.99G instructions in one build and 2.84G in the other, which moves
lz4's ratios though nanofil's own counts are unchanged. From item 2 on,
the gate pins filcc's builds (`bench/ref`) to the ones this run used.

After item 1, blocks that only compare a value with a constant and
branch (`profile.py`'s upper bound on switch dispatch) are still 13% of
`lua int` and 12% of `lua tab`: about seven levels of ten instructions
each per dispatch. Item 2 shortens each level.

### Item 2: branch selection

`--branches=selected` (or `NANOFIL_BRANCHES=selected`) landed opt-in,
and after the gate below it became the default under `-O`. Without
`-O` the reference branches stay the default, so the 1,080 snapshot
outputs (none use `-O`) are byte-identical; `-O --branches=reference`
gives the earlier `-O` output, which the Nix checks and the gate's
`O-refbranches` mode keep running. A block whose last instruction is a
`w`/`l` comparison read by nothing but the block's branch emits `cmp`
(register or imm32 operand) and a conditional jump; the boolean is never
materialized. Of the two arms, a plain edge (no phi copies, no poll)
gets the conditional jump straight to its block; the other edge's copies
follow, and an edge to the next block falls through. A branch on any
other value tests it and does the same. Setjmp functions keep the
reference. The M6 cache checker accepts the selected stream unchanged:
conditional jumps and labels were already region boundaries.

The gate, with filcc's builds pinned to the item-1 run's (`item 1 rerun`
is `-O` in the same run as item 2):

| Workload | ab05a5b `O` | item 1 `O` | item 1 rerun `O` | item 2 `-O --branches=selected` |
|---|--:|--:|--:|--:|
| zlib -6 text | 4.59 (5.97) | 4.54 (5.97)* | 4.55 (5.97)* | 4.40 (5.68) |
| zlib -d text | 3.36 (4.62) | 3.21 (4.60)* | 3.04 (4.60) | 2.99 (4.33)* |
| bzip2 -9 text | 3.59 (3.97) | 3.59 (3.97)* | 3.59 (3.97)* | 3.36 (3.69) |
| bzip2 -d text | 6.22 (4.65) | 6.20 (4.65) | 6.10 (4.65) | 6.02 (4.30) |
| lz4 -1 random | 3.95 (23.91) | 3.72 (23.16)* | 3.78 (23.22)* | 3.71 (22.62)* |
| lz4 -9 text | 6.49 (6.00) | 6.56 (6.31)* | 6.66 (6.31)* | 6.53 (5.91)* |
| lz4 -d text | 6.48 (18.22) | 5.94 (17.93)* | 5.91 (17.90)* | 5.82 (17.48)* |
| lua int | 6.33 (6.12) | 4.30 (3.93) | 4.38 (3.93)* | 4.03 (3.43) |
| lua tab | 6.24 (5.76) | 4.12 (3.77) | 4.09 (3.77)* | 3.71 (3.32) |
| lua str | 1.91 (2.10) | 1.86 (2.03)* | 1.83 (2.04)* | 1.77 (1.94) |
| geomean | 4.61 (6.30) | 4.16 (5.76) | 4.14 (5.76) | 3.98 (5.38) |

Instructions fall 5–13% against `-O` in the same run, time 2–9%, with
separated trial ranges except for lz4 and zlib `-d`. bzip2 `-d` is still
slower with `-O` than without: 579 ms for `-O`, 572 ms with selected
branches, against 525 ms off. The phi store/reload chains need item 3.

With selected branches, const-compare blocks are 5.0% of `lua int` and
4.6% of `lua tab` (0.21G of 4.17G, 0.15G of 3.25G), 1% of `lua str`: an
upper bound on what a jump table could still remove.

### Item 3a: whole-function scalar register homes

`--registers=function` (or `NANOFIL_REGISTERS=function`) landed opt-in
and became the `-O` default after the gate below; without `-O` the stack
reference stays the default, and `-O --registers=stack` (the gate's
`O-stack` mode, also run by the Nix checks) gives the earlier `-O`. A
fixed map per function puts scalar `w`/`l` homes and phi shadows in
registers: `rbx` and `r12`–`r15` for homes live across a call, `r10`/`r11`
too for the others. Only moves of a mapped home change; instruction
selection is M6's immediate selection with selected branches, as in
`--registers=local`, which this mode replaces. Setjmp functions keep the
reference. The allocator (`amd64_regs.pl`) colours homes greedily by
loop-weighted references; the checker (`amd64_regs_check.pl`) trusts
none of that. It rebuilds the allocated stream from the reference
stream, the map and the save slots and requires equality, then proves
on its own width-aware liveness over a complete CFG that every live half
of a mapped home equals its register: nothing mapped is live at entry or
at a `leave`, a write to a home leaves the other homes of its register
dead, a 32-bit store leaves the high half dead, and `r10`/`r11` homes are
dead after every call. Fixtures in `tests/regs_check.pl` each fail when
the obligation they target is removed.

The gate in one run (filcc pinned):

| Workload | `O` | `O-local` | `O-function` |
|---|--:|--:|--:|
| zlib -6 text | 4.40 (5.68) | 4.23 (5.62) | 3.18 (5.62) |
| zlib -d text | 2.93 (4.33) | 2.82 (4.23)* | 2.53 (4.22) |
| bzip2 -9 text | 3.37 (3.70) | 3.11 (3.62) | 2.64 (3.61) |
| bzip2 -d text | 6.09 (4.30) | 5.91 (4.19) | 4.31 (4.20) |
| lz4 -1 random | 4.11 (23.06) | 3.95 (23.24)* | 3.77 (23.14)* |
| lz4 -9 text | 6.38 (5.91) | 5.68 (5.81)* | 5.54 (5.87) |
| lz4 -d text | 6.34 (17.45) | 6.28 (17.49)* | 5.98 (17.46)* |
| lua int | 3.85 (3.43) | 3.74 (3.21) | 3.34 (3.24) |
| lua tab | 3.75 (3.32) | 3.71 (3.13)* | 3.36 (3.14) |
| lua str | 1.80 (1.94) | 1.75 (1.92)* | 1.68 (1.93)* |
| geomean | 4.03 (5.39) | 3.87 (5.27) | 3.41 (5.28) |

Instruction counts barely move (a register move replaces a slot move),
but time falls 15% on the geomean and up to 29% (bzip2 `-d`, 568 → 403
ms; zlib `-6`, 595 → 429 ms): store-to-load forwarding chains through
frame slots were the bottleneck. bzip2 `-d` is now faster with `-O`
than off (403 ms against 525 ms). Step 3b, register operands instead of
moves through `rax`/`rcx`, is what removes instructions. Compile time
of the largest files rises from 2.9–3.8 s (`-O --registers=local`) to
4.4–4.6 s, 20–50% more.

Oracle reviewed the result before it shipped. It found no runtime
interaction to fix (callee-saved registers are preserved by every callee
and restored by native `_longjmp`; roots are only `lowers[]`), but five
streams the checker wrongly accepted, none of which the emitter
produces: a mapped home written, a label, or a branch before the stack
check (which would lose or never save a caller's register), mapped homes
closer than 8 bytes, a duplicate pointer description of a mapped home,
a `movq` immediate outside imm32 (the register form assembles as
`movabs`), and a `call` to a label in the body. The checker now rejects
each, with a fixture that fails when its rule is removed.

### Function registers as the `-O` default, and SQLite in the gate

With `-O` now meaning function registers, the gate in one run (filcc
pinned, SQLite added):

| Workload | `O-stack` (old `-O`) | `O-local` | `O` |
|---|--:|--:|--:|
| zlib -6 text | 4.41 (5.68) | 4.22 (5.62) | 3.21 (5.62) |
| zlib -d text | 3.14 (4.33) | 2.96 (4.23) | 2.67 (4.22) |
| bzip2 -9 text | 3.36 (3.70) | 3.10 (3.62) | 2.64 (3.61) |
| bzip2 -d text | 6.05 (4.30) | 5.72 (4.19) | 4.09 (4.20) |
| lz4 -1 random | 3.61 (23.29) | 3.61 (23.48)* | 3.32 (23.36)* |
| lz4 -9 text | 6.36 (5.91) | 5.68 (5.81)* | 5.47 (5.87) |
| lz4 -d text | 5.87 (17.49) | 5.81 (17.53)* | 5.36 (17.46) |
| lua int | 3.80 (3.43) | 3.69 (3.21)* | 3.33 (3.24) |
| lua tab | 3.75 (3.32) | 3.64 (3.13)* | 3.35 (3.14) |
| lua str | 1.77 (1.93) | 1.73 (1.91)* | 1.67 (1.93) |
| sqlite | 2.67 (2.48) | 2.65 (2.46)* | 2.41 (2.47) |
| geomean | 3.82 (5.02) | 3.67 (4.92) | 3.23 (4.93) |

bzip2 `-d` with `-O` takes 4.09× filcc against 5.54× off.

Compile time is the cost. `sqlite3.c` (FTS5 on, preprocessed, `-O`)
compiles in 73 s with `--registers=stack`, 92 s with `local` and 122 s
with `function` (5.6 GB peak), so the register pass and its checker are
about 40% of that compile: +33% over `local`, +67% over `stack`, in line
with +20–50% on the bench programs' largest files.
The register pass recomputed each line's instruction effects several
times and ran a whole liveness pass to check the CFG; sharing them cut
its backend time on `lvm.c` from 4.3 s to 2.8 s (local: 1.5 s), with
the same output.

Where `-O`'s instructions go now, by shape (`bench/profile/shapes.py`
over callgrind; frame traffic is now mostly pointer payloads and lowers):

| Workload | frame loads + stores | home ↔ scratch moves | constants | control |
|---|--:|--:|--:|--:|
| lua int | 43% | 9% | 5% | 12% |
| zlib -6 | 28% | 23% | 3% | 16% |
| bzip2 -d | 41% | 17% | 2% | 13% |
| lz4 -9 | 43% | 10% | 3% | 11% |
| sqlite | 29% | 9% | 3% | 15% |

Step 3b (register operands) targets the home ↔ scratch moves; the frame
traffic left is pointer material, item 5.

## Review

Oracle reviewed this plan before implementation. Its findings, all
folded in above:

- **Item 1:** duplicate case values were never diagnosed, and a search
  must not pick an arbitrary one of them; nanofil now rejects them. The
  promotion and signedness reasoning is sound and purely scalar.
- **Jump tables:** the instruction estimate was too low, and the risk is
  control-flow integrity (index extension, unsigned range test, label
  differences, known successors), not capabilities.
- **Ranking:** branch selection moved before allocation, since every
  search level pays for boolean branches. Keeping the thread pointer in
  a register was suggested; the profile puts it under 1%. Allocation's
  yield is limited by callee-saved registers in call-heavy functions.
- **Item 3:** free of new safety decisions under the four conditions
  listed. The first checker design was unsound: it did not require
  callee-saved registers at `ret`, compared only homes (not registers
  and flags live across transfers), ignored widths, under-specified the
  control-flow graph, paired operations too loosely, left memory operands
  unconstrained, and could not express spilling. The design above is the
  smallest sound one it proposed.
- **Item 5:** every `call` is a safepoint, and the checker must also
  verify lower/register equality and that lowers never enter scalar homes.
- **Item 6:** the borrow test's justification was wrong; it guards
  `upper − size`, not address wrap.
- **Item 7:** the full `filc_memmove` contract, and a no-aux-only first
  version.
- **Item 4:** inlining changes panic origins and stack traces.
