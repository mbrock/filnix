# Comphack through nanofil, without a C frontend

Fil-C Emacs uses Comphack to compile Lisp into native code. In the
[Emacs fork](https://github.com/mbrock/emacs) that `ports.nix` pins,
Emacs first translates Lisp into an intermediate language called LIMPLE.
Comphack writes that program as C. Fil-C clang then compiles the C at
`-O1` into an ELN, a shared object that Emacs loads.

This experiment translates the same LIMPLE into [nanofil](../../nanofil/README.md)
IR. Nanofil makes the ELN without running a C frontend.

[comphack-nanofil.el](comphack-nanofil.el) is the emitter, about 700
lines. It keeps everything else of Comphack: the LIMPLE extraction, the
names of anonymous functions, the relocation tables, the layout of the
freloc link table and the data blobs. `comp.c`'s loader therefore finds
the same symbols in either ELN.

The emitter gives each frame slot eight bytes on the stack. Nanofil
usually moves those slots into registers. A function with `condition-case`
or `catch` uses `setjmp`, so its slots stay in memory.

Like Comphack, the emitter inlines list operations (`car`, `cdr`, `setcar`,
`setcdr` and `consp`), increment, decrement, negation and the quit counter.
It also inlines the fixnum fast path of `numberp` and `integerp`.

The emitter can hand its IR to nanofil in two ways:

- `nf` runs the OCaml build of `nanofil-backend compile-allocated`, then
  GNU as and Fil-C clang to link, as Comphack runs clang.
- `nl` calls [libnanofil](../../nanofil/anf/lib/README.md) inside Emacs
  through a dynamic module, [comphack-nanofil-module.c](comphack-nanofil-module.c).
  Its `shared-allocated` command assembles and links the ELN itself, so
  no program runs. The ELN refers to its own code only through relative
  relocations and imports nothing but the Fil-C runtime, so an ELN that
  Emacs loads later with `RTLD_GLOBAL` cannot capture its calls.

## Running it

```sh
./run.sh                    # all 106 files of lisp/emacs-lisp
FILES="seq rx" ./run.sh     # a few files and their tests
STEPS=time ./run.sh         # one step again
```

The experiment uses two controls. In `base`, Emacs uses its installed
libraries. In `c1`, Comphack compiles each library with one clang job.
The script starts a fresh Emacs process for each run of [drive.el](drive.el).

`run.sh` builds Emacs and both backends from the flake. It builds the
module and compiles the emitter through C. Use a fresh `CNF_WORK` for
each build so a failed job cannot leave an old ELN for the tests to load.

[summarize.py](summarize.py) adds the time each file took from simplified
LIMPLE to ELN. It excludes `bench-lib.el`, Emacs startup and LIMPLE
extraction. Parallel jobs overlap, so the sum exceeds elapsed build time.
Check the logs for missing results. The summary compares only files that
compiled in every mode and tests that returned results.

## 2026-12-25: Sharing the encoder tables

The assembler used to rebuild two dictionaries as it read instructions.
One maps register names to numbers and widths. The other tells the
assembler how to encode each mnemonic. The OCaml compiler already shared
these values, but the λANF build repeated the work. [Encode.v](../../nanofil/rocq/backend/Encode.v)
now passes both tables into the loop once per object.

I replayed the same Emacs `rx.el` IR on the same Xeon orb as below.
These are wall seconds for two runs of the standalone native SFI driver
with `shared-allocated`, including startup and file I/O. I ran the second
set in reverse order. All six ELNs were byte-identical.

| Tables shared | First run | Second run |
| --- | ---: | ---: |
| Neither | 92.80 | 88.77 |
| Registers only | 69.52 | 74.14 |
| Registers and instruction forms | 2.13 | 2.38 |

Sharing the instruction forms saved most of the time. Peak resident
memory fell from 854 MiB to 240 MiB with both tables shared.

I also repeated the paired Emacs module calls described below. Each
cell is one `shared-allocated` call in seconds. The first SFI call
includes verification and loading of the 5,043,176-byte backend.
Every image matched the OCaml reference byte for byte.

| Input | Ordinary before | Ordinary after | SFI before | SFI after |
| --- | ---: | ---: | ---: | ---: |
| `rx.el`, first call | 305.71 | 8.87 | 92.19 | 10.09 |
| `benchmark.el`, warm | 34.95 | 0.65 | 9.27 | 0.26 |
| `seq.el`, warm | 191.43 | 4.78 | 51.42 | 1.45 |
| `rx.el`, warm | 343.24 | 8.24 | 92.47 | 2.47 |

Both modules produced all 106 libraries from saved IR. Every ELN matched
the OCaml reference, including `comp.el`, which previously trapped in
the SFI bridge. The images totalled 108,191,216 bytes per backend.

The SFI calls took 312.0 s in one Emacs process, including the first
verification. Ordinary libnanofil took 1,158.4 s summed over calls in
fresh Emacs processes, some running concurrently. These totals exclude
Emacs startup, generating and reading IR, writing ELNs and comparing
bytes. Use the paired calls above to compare the two modules under the
same conditions.

I built ordinary libnanofil locally from the same λANF as the SFI driver.
For the full replay I used a 512 MiB fiber stack and a 2³⁰-word arena.
`run.sh` now uses these settings for Emacs. The Nix library check also
passed with its default arena, so the script no longer overrides it.

## 2026-12-25: Fil-C Emacs before sharing the tables

I ran Filnix `af72cfac` with the pinned Emacs 30.1 fork (`5b417a53`)
on a Linux x86-64 orb with 16 virtual CPUs (Intel Xeon at 2.60 GHz)
and 31 GiB of RAM. Eight files could compile at once. Other builds and
probes ran concurrently, so compare paths within a run rather than
attributing a change since the swa run to a compiler optimization.

Both `c1` and `nf` compiled all 106 libraries. `c1` took 1,378.9 s
and produced 72.1 MB of ELNs. `nf` took 269.2 s (20% of `c1`) and
produced 111.6 MB. Elisp spent 73.1 s writing IR, the OCaml backend
took 146.1 s, GNU as took 38.8 s and linking took 10.6 s.

### Ordinary libnanofil compiled 98 of 106 libraries

The first pass through `nl` took 65 min 31 s of elapsed time, including
startup, extraction, failed jobs and the benchmark helper. These sums
cover only the 98 libraries that all three paths compiled successfully:

| Path | Summed seconds | Relative to C | ELNs (MB) |
| --- | ---: | ---: | ---: |
| `c1` | 661.3 | 1.00 | 42.5 |
| `nf` | 146.0 | 0.22 | 63.0 |
| `nl` | 15,963.9 | 24.14 | 60.7 |

The module call alone took 15,928.3 s. Elisp spent 35.0 s making IR
and 0.6 s writing the images. `comp` exhausted the 2³⁰-word arena.
Seven files overflowed the compiler's stack: `byte-opt`, `bytecomp`,
`cl-macs`, `comp-cstr`, `edebug`, `ert` and `package`.

Retries brought the total to 102 of 106. A 512 MiB fiber stack let
`cl-macs`, `comp-cstr` and `edebug` finish, but `bytecomp` ran out of
arena space. `byte-opt` finished with a 1 GiB stack and a 2³¹-word arena.
I excluded these retries from the table.

Two build checks affected reproduction. The backend check could not
find `coqc` during its parser test, so `run.sh` now takes the executable
from that check's `backendBuild`. The library check exhausted its default
arena in the regex stress test. With `ANF_SLAB=1073741824` it passed
all three rounds on 54 IR fixtures and 19 regex inputs under both nursery
sizes. The library was byte-identical to the one I used from the build
directory.

### Native SFI runs the compiler inside Emacs

The ordinary `nl` module runs the Gallina backend lowered through
`AnfLower` to checked Fil-C code. [Native SFI](../../nanofil/docs/sfi.md)
instead compiles that backend with `AnfNative`. Both still produce
Fil-C ELNs. I saved the IR from a separate pass of the same Comphack
emitter and measured two different commands:

- `compile-allocated` stops at assembly. On all 106 files, the standalone
  `--native-sfi` driver from [bench-backend.sh](../../nanofil/anf/lower/native/bench-backend.sh)
  matched OCaml's assembly byte for byte. I alternated which executable
  ran first, starting a fresh process for each file. Summing elapsed
  times including file I/O gave 208.0 s for SFI and 136.7 s for OCaml.
  This excludes Elisp, assembly, linking and the Fil-C entry bridge.
  I used the native shim's `stdfil.h` as a forced include because the
  native build otherwise lacked a declaration for `zgetlower`.
- To measure the cost of producing a library that Emacs can load, I
  asked both modules to assemble and link the code as well. This is
  the `shared-allocated` command.

To let Emacs call the native compiler without starting another process,
I built it as a shared library with `anf-lower --native-sfi-so`. I routed
a second copy of the Emacs module through the [prototype bridge](../../nanofil/anf/lower/sfi_door/filc_sfi_door.c)
using command 3. I raised the bridge's arena from 2²⁸ to 2³⁰ words so
both compilers had the same space.

One Emacs process called both modules on identical IR strings, alternating
which went first. Each time below covers one call, including string copies,
assembly and linking, but excludes reading IR, writing the ELN and comparing
bytes. Every returned image matched OCaml `shared-allocated` on that input.

| Emacs input | IR bytes | ordinary `nl` | native SFI |
| --- | ---: | ---: | ---: |
| `rx.el`, first call including initialization | 1,174,174 | 305.71 s | 92.19 s |
| `benchmark.el`, warm | 122,365 | 34.95 s | 9.27 s |
| `seq.el`, warm | 546,850 | 191.43 s | 51.42 s |
| `rx.el`, warm | 1,174,174 | 343.24 s | 92.47 s |

The first SFI call includes the time to verify and load the 5,047,272-byte
backend. I did not time verification separately. The SFI guide uses the
name `rx.ir` for PCRE2. Here `rx` means the Emacs library.

In another Emacs process the bridge returned two matching `rx` images,
then trapped with `SIGILL` on `comp.el`. That left the full cost of
linking all 106 ELNs through SFI unknown.

The cost of making the ELN deserves a separate measurement. On Emacs `rx`,
the standalone native driver took 1.43 s for `compile-allocated` and
77.27 s for `shared-allocated`. In a separate diagnostic build I counted
entries to [Encode.v](../../nanofil/rocq/backend/Encode.v)'s `reg_table`
in the generated assembly. The first command made zero calls and the
second made 315,837, still producing the same bytes. This counts repeated
work without assigning the entire time difference to it.

### What Emacs ran

The timing harness loads `bytecomp`, so I could not time the `nl` set.
For a separate control (`ref`), I ran the OCaml backend's `shared-allocated`
command on the saved IR for all 106 libraries and `bench-lib`. This tests
code from nanofil's own assembler and linker without running either
libnanofil or the SFI bridge.

Across 11 workloads, the geometric mean of the time relative to `c1`
was 1.040 for `nf` and 1.056 for `ref`. The table shows median seconds
over five interleaved rounds. Each timer starts after loading the ELNs
and collecting garbage. In `base`, the synthetic workloads use `c1`'s
`bench-lib` because Emacs does not ship that library.

| Workload | base | c1 | nf | ref |
| --- | ---: | ---: | ---: | ---: |
| byte-compile 7 files | 0.953 | 1.174 | 1.142 | 1.190 |
| cl-sort | 1.688 | 1.704 | 1.758 | 1.770 |
| seq | 1.198 | 1.269 | 1.231 | 1.228 |
| cl-seq | 6.755 | 3.370 | 3.842 | 3.865 |
| rx | 0.222 | 0.177 | 0.183 | 0.196 |
| fib | 0.681 | 0.699 | 0.622 | 0.616 |
| loop | 1.086 | 1.097 | 1.377 | 1.476 |
| list | 1.554 | 1.559 | 1.637 | 1.652 |
| assq | 0.770 | 0.770 | 0.780 | 0.782 |
| catch | 0.118 | 0.122 | 0.115 | 0.113 |
| string | 1.004 | 1.018 | 1.218 | 1.206 |

### Where the tests agree

Emacs reported 1,226 ERT results from 59 of the 63 libraries with tests.
`c1`, `nf` and `ref` agreed on every result: 1,121 passed, 102 failed and
3 skipped. The installed libraries passed 19 more tests: 17 in `edebug`
and one each in `copyright` and `shadow`. The harness loads each new
ELN over the installed library, as in the December 8 run.

The 102 libraries that `nl` compiled yielded 1,027 results. All matched
`c1`: 979 passed, 46 failed and 2 skipped. The four missing libraries
account for the other 199 tests: `bytecomp`, `comp`, `ert` and `package`.

The `bytecomp` suite accounted for 55 failures in all four modes.
Tests such as `bytecomp-defsubst` tried to write beside their source
in the read-only Nix store. I reran the suite from a writable copy of
the test directory. In each mode 99 tests passed and one skipped.

Four suites returned no results even with the installed libraries.
The harness expects each library to provide a feature with the same
name. That fails for `byte-run`, `float-sup` and `lisp`.

The fourth suite, `tabulated-list`, stopped in Emacs's sort routine.
I ran its tests individually in all five modes, including `base`.
Three passed each time. The fourth, `tabulated-list-groups-with-path`,
always triggered a Fil-C trap in `binarysort` at `sort.c:253`.
I excluded these probes from the totals.

## 2026-12-08: swa

These are from swa on 2026-12-08, with 8 files compiling at a time.

Every one of the 106 files compiles in all three modes. Emacs's tests for
the 63 of them that have tests give the same result for every one of
their 1,230 tests with the C, `nf` and `nl` ELNs. The test harness loads
a library's ELN again over the library Emacs has already loaded. That
breaks 19 tests of edebug, copyright and shadow the same way in all
three modes, so they pass only in `base`.

The compile time sums the per-file wall times after LIMPLE extraction:

| mode | time | of c1 | ELNs | peak memory |
| --- | ---: | ---: | ---: | ---: |
| c1 | 702 s | 1.00 | 74 MB | 1.6 GB |
| nf | 171 s | 0.24 | 112 MB | 1.3 GB |
| nl | 761 s | 1.08 | 108 MB | 5.5 GB |

Of `nf`'s 171 s, writing the IR in Elisp takes 44 s, `nanofil-backend` 94
s, as 25 s and linking 8 s. Comphack's C path also spends part of its time
writing C in Elisp. In `nl`, libnanofil takes 712 s of the 761 s, 7.6
times as long as the OCaml build on the same IR. Its arena also runs out
at the default `ANF_SLAB` of 2^28 words on `bytecomp`, `comp` and `ert`.
`run.sh` sets 2^30, and `comp.el`, 11 MB of IR, then peaks at 5.5 GB.

The generated code runs about as fast as clang's `-O1`. These are the
medians of five interleaved rounds, in seconds:

| workload | base | c1 | nf | nl | nf/c1 |
| --- | ---: | ---: | ---: | ---: | ---: |
| byte-compile 7 files | 0.485 | 0.474 | 0.633 | 0.648 | 1.33 |
| cl-sort | 0.882 | 0.836 | 0.863 | 0.885 | 1.03 |
| seq | 0.541 | 0.553 | 0.593 | 0.547 | 1.07 |
| cl-seq | 3.358 | 1.459 | 1.558 | 1.585 | 1.07 |
| rx | 0.112 | 0.101 | 0.095 | 0.104 | 0.94 |
| fib | 0.299 | 0.358 | 0.256 | 0.263 | 0.72 |
| loop | 0.618 | 0.616 | 0.717 | 0.719 | 1.16 |
| list | 0.668 | 0.674 | 0.703 | 0.747 | 1.04 |
| assq | 0.412 | 0.401 | 0.386 | 0.385 | 0.96 |
| catch | 0.050 | 0.052 | 0.061 | 0.059 | 1.16 |
| string | 0.632 | 0.629 | 0.644 | 0.648 | 1.02 |

The geometric mean is 1.04 of `c1` for `nf` and 1.05 for `nl`.
Byte-compiling real files, the workload closest to ordinary use, is 33%
slower. Recursive calls through `funcall` are 28% faster. The other
workloads are within 16%. The `nf` ELNs are 1.5 times the size of
clang's.
