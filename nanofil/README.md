# nanofil

A C compiler and an executable model of
[Fil-C](https://github.com/pizlonator/fil-c)'s capability semantics. It
emits x86-64 assembly that links with clang-built Fil-C code. For its
supported subset, it implements capability-checked accesses, collector
roots and checked indirect calls. Its IR is nanofil's own; it began as
a QBE subset and has diverged from it.

nanofil has two implementations of the same compiler. The reference
compiler is written in Prolog under [src](src) and runs on SWI-Prolog.
The second is written in Gallina, Rocq's functional language, under
[rocq/frontend](rocq/frontend), [rocq/opt](rocq/opt) and
[rocq/backend](rocq/backend), and is extracted to OCaml. It covers the
whole pipeline, from preprocessing C to assembly, with no Prolog
involved. The `nanofil-frontend` and `nanofil-backend` checks require
its output to equal the Prolog compiler's byte for byte on the test
fixtures. Each package check listed under
[What it compiles](#what-it-compiles) builds with the Prolog compiler.
The checks for GNU hello, zlib, bzip2, lz4, GNU sed, jq, GNU make and SQLite also
have a `gallina` configuration, which builds the whole package with the
extracted compiler without `-O`, and its results must equal the clang
build's. `NANOFIL_COMPILER=gallina` makes `bin/nanofil cc`, and with it
`nanofil-cc` and `tests/progtest.sh`, use the extracted compiler.

The Rocq development proves that the checking is safe. It does not
prove that compilation preserves behavior. The theorem
`valid_no_unchecked` in [Soundness.v](rocq/theories/soundness/Soundness.v)
says that no run of a module the validator accepts reaches a raw,
unchecked memory access. Separate proofs show that the Gallina
Pizlonator's output is accepted by that validator, and
[ChecksProof.v](rocq/backend/ChecksProof.v) shows that every `--checks`
mode, which removes or reuses checks, keeps it accepted. The Fil-C
runtime and collector are stated as axioms in
[Runtime.v](rocq/theories/core/Runtime.v), and no proof is left
`Admitted`. The glibc proofs under [rocq/glibc](rocq/glibc) are the
largest part of the development; [docs/formal.md](docs/formal.md) and
[docs/hello-glibc.md](docs/hello-glibc.md) describe them.

The aim is a compiler whose meaning can also be worked on directly:
inspect object identity and pointer authority, search for counterexamples
to transformations, and state what justifies replacing a runtime check
with other evidence. Runtime checks are one implementation of safety
obligations, not the obligations themselves. FilPizlonator's abstract
interpreters are a reference for that separation, not a mandate to
reproduce LLVM's optimizer.

Besides those proofs, nanofil has executable IR semantics, structural
validation, differential tests and bounded symbolic comparisons. It does
not have a proof that compilation preserves behavior, or an access-proof
certificate system. The [foundation and direction](docs/campaign.md)
distinguish what exists from what we want to establish. The Prolog
compiler runs on SWI-Prolog; Trealla's dialect is retained, with active
work currently on SWI.

## A look

```c
int sum(int *a, int n) {
    int s = 0;
    for (int i = 0; i < n; i++)
        s += a[i];
    return s;
}
```

`nanofil -O cc-ir sum.c` prints the IR, nanofil's own: Prolog terms
([src/ir.pl](src/ir.pl)), one clause per function or data object, which
`print`, `compile` and the tests read back. Its classes are `w l s d`
and the pointer class `p`, and [src/interp.pl](src/interp.pl) defines
what it means:

<!-- guide: readme-sum -->
```prolog
func(sum, export, w, [param(p, tmp(v0)), param(w, tmp(v2))], [
    block(start, [], [], goto('L6')),
    block('L6', [
        phi(tmp('pr.2'), w, ['L7'-tmp(v22), start-const(0)]),
        phi(tmp('pr.1'), w, ['L7'-tmp(v20), start-const(0)])
    ], [
        let(tmp(v12), w, cmp(slt, w), [tmp('pr.2'), tmp(v2)])
    ], branch(tmp(v12), 'L7', 'L9')),
    block('L7', [], [
        let(tmp(v16), l, ext(sw), [tmp('pr.2')]),
        let(tmp(v17), l, shl, [tmp(v16), const(2)]),
        let(tmp(v18), p, add, [tmp(v0), tmp(v17)]),
        let(tmp(v19), w, load(sw), [tmp(v18)]),
        let(tmp(v20), w, add, [tmp('pr.1'), tmp(v19)]),
        let(tmp(v22), w, add, [tmp('pr.2'), const(1)])
    ], goto('L6')),
    block('L9', [], [], ret(tmp('pr.1')))
]).
```
<!-- /guide -->

`cc-ir` also prints a `context(sum, Records)` item, left out above
([src/provenance.pl](src/provenance.pl)): which declaration and which
typed source node each temporary and instruction came from, carried
through the middle end. Hand-written IR may still use `loc(File, Line)`,
which becomes context.

`nanofil -O cc sum.c` turns that into assembly that checks the load
against `a`'s capability and polls for the collector on the back edge.

## How it is built

```diagram
C source ──▶ preprocess, parse, elaborate, lower
                                          │
                                          ▼
                                     unchecked IR
                                          │ selected middle-end passes
                                          │ pizlonate
                                          ▼
assembly ◀── AMD64 ◀── Fil-C ABI plans ◀── checked IR
                                         checks, flight, effects
```

The IR has a reference semantics: an interpreter written with CLP(Z)
constraints. Differential fixtures compare interpreted and native
outcomes, and optimized results against the unoptimized IR. Symbolic
integers can search for counterexamples; complete finite searches establish
absence only within their bounds. Memory addresses, capabilities and
allocation sizes must be concrete when used, as must floating-point values.
The interpreter abstracts GC and concurrency; native tests cover runtime
integration. Neither kind of test proves the compiler correct universally.

In [checked IR](docs/pizlonation.md), an access cites a proven address
and the validator checks its coverage. Currently that evidence must come
from a runtime check, either immediately preceding or, under the opt-in
`--checks=reuse`, an earlier one still valid ([M7](docs/m7.md)). Under
`--checks=renew` a dominating check's bounds may also stand, with only
the free and read-only flags tested again at the access. The `-O`
default, `--checks=combined`, also keeps facts across pointer loads and
covers a check by the hull of earlier ones ([forward](docs/forward.md)),
tests only the unknown bound where an earlier check proved the other
([half](docs/half.md)), and shares null tests and uppers between checks
of one object; no trap moves. Static
discharge remains planned. The interpreter distinguishes an invalid raw access
(`unchecked`) from a program's legitimate safety trap, a Fil-C panic:
the formal campaign's soundness of checking says a valid module never
reaches the first, while a program that never panics avoids the second. Keeping access
safety separate from behavior preservation is the basis for future work.

The [playground](https://filnix.org/nanofil/play/) exposes
the actual intermediate IR for independently selected promotion, copy
elimination and local storage. It is a view of the compiler's computations,
not a second implementation. Explaining why an obligation is discharged
is a future extension of that same pattern.

## Trying it

From a filnix checkout:

```sh
nix build -o /tmp/filcc .#filcc-staging
export FILCC=/tmp/filcc/bin/clang          # used to preprocess and link
cd nanofil/src
../bin/nanofil -O cc ../tests/c/prog/hello.c </dev/null > hello.s
as -o hello.o hello.s && $FILCC -o hello hello.o && ./hello
```

`bin/nanofil` uses `swipl` from `PATH` (or `SWIPL`); set
`NANOFIL_HOST=trealla` to use Trealla. Other commands: `cc-ir`,
`tokens`, `print` and `compile` (for IR files), `run FILE FN ARGS...`
(interpret), and `difftest`. See the top of
[src/main.pl](src/main.pl).

`--registers=stack|temps` before `cc` or `compile` chooses the emission,
independently of `-O`: `stack` is the reference and the default without
`-O`; `temps`, the `-O` default, gives scalar temporaries validated
whole-function register homes with register operands and forwarded
frame-word loads ([docs/perf.md](docs/perf.md)). Build/test harnesses
accept the same choice as `NANOFIL_REGISTERS`. This does not change
pointer/root placement, and setjmp functions retain their original code.
The earlier modes `local` ([docs/archive/m6.md](docs/archive/m6.md)), `function`,
`operands`, `cells` and `flow` were retired and are refused.

`-O` also copies small constant `memcpy` and `memmove` inline (1 to 16
bytes) when the runtime's checks would pass and neither object has aux,
and calls the runtime otherwise. `--memcpy=call` (or `NANOFIL_MEMCPY=call`)
keeps every call, the reference; nanofil-cc passes it for `-fno-builtin`
and `-ffreestanding` ([docs/perf.md](docs/perf.md) item 7a).

`nix build .#checks.x86_64-linux.nanofil` runs everything: unit tests,
differential tests of the interpreter against native code and clang,
whole programs under GC
stress, and a 416-file survey of the cproc and c-testsuite corpora.

## What it compiles

C17 code with integers, `float`, `double` and x87 `long double`:
structs, unions (passed and returned by value as SysV says), enums,
bit-fields, arrays and VLAs, pointers, function pointers, globals with
initializers, `switch` and `goto`, compound literals, variadic
functions, C99 `extern inline`, `_Atomic` objects and every atomic
read-modify-write (through one compare-exchange IR term), thread-local
variables, constructors, weak symbols, C23
keywords and `[[...]]` attributes (`-std=c23`), and the GNU extensions
glibc and gnulib lean on: statement expressions, computed `goto`,
`_Thread_local`/`__thread` variables, packed layout, range
designators, `_FORTIFY_SOURCE` and the
`__builtin_*_overflow` family. Of the corpus
programs that have a `main`, all 262 that clang itself builds and runs
match clang's output; what nanofil does not support it refuses with a
message, never miscompiles ([docs/corpus.md](docs/corpus.md)). GNU
hello, zlib, Lua, bzip2, lz4, SQLite, GNU sed, jq, dash, xz, GNU make,
GNU coreutils, CPython 3.12 (with 62 extension modules) and GNU bash
build with the Prolog compiler alone and behave exactly like their clang builds,
each checked by a `checks.x86_64-linux.nanofil-<name>` build ([PLAN.md](PLAN.md),
M4), and where a program has a test suite (make, coreutils, CPython's
regrtest, bash) its per-test results equal the clang build's. zlib's
compressed output is byte-identical, at about five times clang's time.
Across the C ports in ports.nix, nanofil alone builds 61 of the 201 that
filcc builds, with the same test results ([docs/survey.md](docs/survey.md)). Of upstream
Fil-C's own tests, nanofil builds and passes 4,011 of the 5,491 written
in C; none that must trap runs to the end, and most of the rest use SIMD
asm and intrinsics nanofil refuses ([docs/filc-tests.md](docs/filc-tests.md)).

It refuses `_Complex long double` returns and products of two complex
values, `__int128`, inline `asm` other than an empty
barrier, GNU vector types, and K&R definitions. Without
`-O` every temporary lives in a stack slot; `-O` promotes locals and
allocates scalar registers ([docs/perf.md](docs/perf.md)).

## Reading on

- [docs/guide.md](docs/guide.md): the guide. One C function through
  every stage, the ideas to hold, a map of the modules, a glossary, and
  where to start a change.
- [docs/campaign.md](docs/campaign.md): the semantic foundation, evidence
  and trust boundaries, upstream analyses, and current priorities.
- [docs/formal.md](docs/formal.md): the formal campaign built on it,
  checked IR in Rocq, the runtime as axioms, and certificates that
  discharge checks.
- [docs/gallina-backend.md](docs/gallina-backend.md) and
  [docs/rocq.md](docs/rocq.md): the Gallina compiler and how the Rocq
  development is built and checked.
- [PLAN.md](PLAN.md): milestones, decisions, what is next.
- [docs/pizlonation.md](docs/pizlonation.md) and
  [docs/lifetime.md](docs/lifetime.md): the current check/effect contract
  and explicit-free model, including what they do not establish.
- [docs/abi-findings.md](docs/abi-findings.md): the Fil-C ABI as checked
  against filnix's pinned Fil-C.
- [docs/m3.md](docs/m3.md) to [docs/m5.md](docs/m5.md): the Fil-C
  lowering, the C frontend and the middle end.
- [docs/README.md](docs/README.md): every document, as the wiki's nanofil
  page lists them, including the archive ([docs/archive](docs/archive)):
  M1 and M2, the original handoff and other records of finished work.
- [AGENTS.md](AGENTS.md): tools, tests and conventions for working on it.
- The wiki's [nanofil pages](https://filnix.org/nanofil/):
  the source drawn as terms by [web/dterm.pl](web/dterm.pl) (SWI-Prolog),
  built with the site, `nix build .#site`.
- [docs/dterm.md](docs/dterm.md): where dterm comes from, and `doc/3`,
  documentation as a relation whose examples are tests.
