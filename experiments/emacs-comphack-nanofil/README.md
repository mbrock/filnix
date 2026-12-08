# Comphack through nanofil, without a C frontend

Fil-C Emacs compiles Lisp natively with Comphack, mbrock's native compiler
in the [Emacs fork](https://github.com/mbrock/emacs) that `ports.nix`
pins. Comphack takes the LIMPLE that Emacs's `comp.el` makes of a file,
writes it out as C, and has Fil-C clang compile that C at `-O1` into an
ELN, a shared object that `comp.c` loads. This experiment writes the same
LIMPLE as [nanofil](../../nanofil/README.md)'s IR instead and lets
nanofil's backend make the ELN, so no C frontend runs.

[comphack-nanofil.el](comphack-nanofil.el) is the emitter, about 700
lines. It keeps everything else of Comphack: the LIMPLE extraction, the
names of anonymous functions, the relocation tables, the layout of the
freloc link table and the data blobs. `comp.c`'s loader therefore finds
the same symbols in either ELN. Frame slots become 8-byte stack objects,
which nanofil's promotion puts in registers, except in functions with a
`condition-case` or `catch`, whose `setjmp` keeps them in memory. The
emitter inlines the same primitives as Comphack's C (`car`, `cdr`,
`setcar`, `setcdr`, `consp`, `1+`, `1-`, negation, the fixnum fast path of
`numberp` and `integerp`, and the quit counter).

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
./run.sh                    # all 106 files of lisp/emacs-lisp, about an hour on swa
FILES="seq rx" ./run.sh     # a few files and their tests
STEPS=time ./run.sh         # one step again
```

`run.sh` builds Fil-C Emacs, its source, `nanofil-backend` and libnanofil
from the flake, builds the module, compiles the emitter natively with the
C path, and then has [drive.el](drive.el) compile, test and time each
mode in its own Emacs. [summarize.py](summarize.py) prints the tables
below from the logs. The modes are `c1` (Comphack's C with one clang job),
`nf`, `nl`, and `base`, the ELNs that the Emacs build installed.

## Results

These are from swa on 2026-12-08, with 8 files compiling at a time.

Every one of the 106 files compiles in all three modes. Emacs's tests for
the 63 of them that have tests give the same result for every one of
their 1,230 tests with the C, `nf` and `nl` ELNs. The test harness loads
a library's ELN again over the library Emacs has already loaded. That
breaks 19 tests of edebug, copyright and shadow the same way in all
three modes, so they pass only in `base`.

The compile time is the wall time after LIMPLE extraction, which all
modes share:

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
