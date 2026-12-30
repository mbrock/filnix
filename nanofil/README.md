# nanofil

nanofil is a C compiler written in Gallina, the programming language of
Rocq. It emits x86-64 assembly that links with code built by
[Fil-C](https://github.com/pizlonator/fil-c).

The [frontend](rocq/frontend)
preprocesses, parses and type-checks C. The [optimizer](rocq/opt) works
on nanofil's intermediate representation (IR). The [backend](rocq/backend)
inserts capability checks, tracks collector roots, assigns registers
and emits assembly.

[Build the compiler](docs/gallina-backend.md) to run the whole pipeline
as a native program extracted to OCaml. In the
[playground](https://filnix.org/nanofil/play/#sum), select **Rocq assembly**
to see the backend run in WebAssembly. [Ruby's SJIT](docs/jit.md) uses
another build of that backend, `libnanofil`, to compile methods in process.

With `-O`, `bin/nanofil` uses the extracted compiler for C and Fil-C IR.
We keep [the deprecated Prolog compiler](src) for comparison. The frontend
and backend checks compare their output byte for byte in shared modes.
[Trying it](#trying-it) explains how to run either compiler.

The Rocq development proves that the checking is safe. It does not
prove that compilation preserves behavior. The theorem
`valid_no_unchecked` in [Soundness.v](rocq/theories/soundness/Soundness.v)
says that no run of a module the validator accepts reaches a raw,
unchecked memory access. Separate proofs show that the Gallina
Pizlonator's output is accepted by that validator, and
[ChecksProof.v](rocq/backend/ChecksProof.v) shows that every `--checks`
mode, which removes or reuses checks, keeps it accepted.

The Fil-C
runtime and collector are stated as axioms in
[Runtime.v](rocq/theories/core/Runtime.v), and no proof is left
`Admitted`. The glibc proofs under [rocq/glibc](rocq/glibc) are the
largest part of the development; [docs/formal.md](docs/formal.md) and
[docs/hello-glibc.md](docs/hello-glibc.md) describe them.

The [executable semantics](docs/campaign.md) let us ask why a check is
necessary. For instance, if an earlier read already established the
upper bound on a pointer, which checks can we skip on the next read?
We use the interpreter to look for counterexamples and compare compiled
programs with their reference executions.

## A look

```c
int sum(int *a, int n) {
    int s = 0;
    for (int i = 0; i < n; i++)
        s += a[i];
    return s;
}
```

The reference command `nanofil -O cc-ir sum.c` prints the IR as Prolog terms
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

On x86-64 Linux, run the extracted compiler from a Filnix checkout.

```sh
compiler=$(nix build --no-link --print-out-paths .#checks.x86_64-linux.nanofil-frontend.compiler)
export NANOFIL_GALLINA="$compiler/bin/nanofil-frontend"
nanofil/bin/nanofil -O cc nanofil/web/play/examples/sum.c
```

Both `-O cc` and `-O compile` use register allocation by default. The
extracted compiler keeps calls to `memcpy` and `memmove`, even for small
copies. Plain SysV IR, the interpreter and commands without `-O` normally
use Prolog. Set `NANOFIL_COMPILER=gallina` to select the extracted
compiler without `-O`.

Use `--certified` with `cc` or Fil-C `compile` to require
[GIMSO coverage](docs/gallina-backend.md#require-gimso-coverage) for the
whole file. With or without `-O`, this selects the extracted register
allocator and refuses uncovered files without printing assembly. The
separate `--audited` option checks the emitted instructions for `cc`.

### The Prolog reference compiler

To compile and link Hello with the reference compiler, run these commands
from the repository root.

```sh
nix build -o /tmp/filcc .#filcc-staging
export FILCC=/tmp/filcc/bin/clang          # used to preprocess and link
cd nanofil/src
NANOFIL_COMPILER=prolog ../bin/nanofil -O cc ../tests/c/prog/hello.c </dev/null > hello.s
as -o hello.o hello.s && $FILCC -o hello hello.o && ./hello
```

`bin/nanofil` uses `swipl` from `PATH` (or `SWIPL`); set
`NANOFIL_HOST=trealla` to use Trealla. Other commands: `cc-ir`,
`tokens`, `print` and `compile` (for IR files), `run FILE FN ARGS...`
(interpret), and `difftest`. See the top of
[src/main.pl](src/main.pl).

Both compilers take `--registers=stack` for stack slots and
`--registers=pointers` for register homes for scalars and pointer
addresses. The latter is the `-O` default. Only Prolog supports
`--registers=temps`, which allocates registers for scalars alone.
Build and test scripts accept the same choice as `NANOFIL_REGISTERS`.
The earlier modes `local` ([docs/archive/m6.md](docs/archive/m6.md)), `function`,
`operands`, `cells` and `flow` were retired and are refused.

Prolog with `-O` also copies small constant `memcpy` and `memmove` inline (1 to 16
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
build with both implementations. Each `checks.x86_64-linux.nanofil-<name>`
build includes a `gallina` configuration without `-O` ([PLAN.md](PLAN.md),
M4). The checks compare results with clang, including individual test
results for make, coreutils, CPython's regrtest and bash. zlib's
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

- [The reference compiler guide](docs/guide.md) follows one C function through
  every stage and includes a module map and glossary.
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
