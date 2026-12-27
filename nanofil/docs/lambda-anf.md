# λANF on nanofil IR

How can a program call the [nanofil compiler](gallina-backend.md)
without starting an OCaml process? We compile the Gallina backend
itself. CertiRocq turns it into λANF, an intermediate language in
which every intermediate result has a name. From there we can build
[the library that Ruby's SJIT calls](jit.md) or generate WebAssembly
for [the playground](https://filnix.org/nanofil/play/#sum).

## The original design

The November 2026 design below explores how to run Gallina inside
a Fil-C process and extends [the formal campaign](formal.md).

Two names in the sketch this page grew from need separating up front:

- **Nanofil IR** ([ir.pl](../src/ir.pl), [Syntax.v](../rocq/theories/core/Syntax.v))
  is the compiler's representation: ground `module(Items)` terms of
  functions, basic [[block|blocks]], phis, instructions and data, in
  either the `unchecked` or `checked` [[stage]].
- **NFB** ([nfb.md](nfb.md), [nfb.pl](../src/nfb.pl),
  [Nfb.v](../rocq/backend/Nfb.v)) is not a second IR. It is the canonical
  binary encoding of a Nanofil IR module as little-endian 32-bit words
  (`nfb:module_nfb/2`, [Nfb.encode], [Nfb.decode]). A λANF backend
  targets Nanofil IR; NFB is the wire and cache format when a module
  crosses a library boundary such as `libnanofil`.

## The thesis

Nanofil IR was built to compile untrusted C under [[gimso|GIMSO]]: every
pointer carries a spatial and temporal [[capability]], [[pizlonate|pizlonation]]
(`pizlonate:pizlonate_module/2`, [Pizlonate.pizlonate_module]) writes
each obligation out as a check term, and a failed check stops the run in
a deterministic [[trap]] ([NullCapability], [OutOfBounds], [Misaligned],
[Readonly], [NotAFunction], [ArgumentSize], [ReturnSize], [InvalidFree],
[DoubleFree]), backed at run time by [[fugc|FUGC]].

Pure functional Gallina code — such as nanofil's own verified passes in
[Compile.v](../rocq/backend/Compile.v) and [Regs.v](../rocq/backend/Regs.v) —
has completely different memory traffic. Nearly every allocation is a
small immutable constructor that dies within microseconds, never aliases
mutable C memory, and never stores a C pointer. Giving every cons cell
its own Fil-C object header, [[aux]] table, FUGC store barrier and stack
root pays for guarantees a pure term graph does not use.

```diagram
 C translation unit
    │  c_lower.pl, middle end       p flight pointers, per-object capabilities
    ▼
 unchecked module(Items)
    │  pizlonate.pl                 explicit checks and poll edges
    ▼
 checked module(Items)              Syntax.module, encoded on the wire as NFB
    │  ValidFast.valid_fast         valid_no_unchecked gate
    ▼
 Compile.compile_allocated ── as, ld ──▶ Fil-C ELF / libnanofil.so
```

```diagram
 Rocq / Gallina development
    │  MetaRocq erasure             erases types and Prop to λ□
    ▼
 CertiRocq λANF                     uncurried, closure-converted, hoisted
    │  anf_lower (proposed)         one p arena capability, all values class w
    ▼
 checked module(Items)              same IR, validator and backend as C
```

Lowering MetaRocq and CertiRocq's λANF directly to Nanofil IR over a
single capability-checked 32-bit integer arena turns one backend into a
dual-substrate compiler:

- **Untrusted C modules** keep per-object `p` capabilities, `aux`
  shadow tables and concurrent FUGC marking.
- **Verified Gallina modules** emit into the same [Syntax.module] and
  NFB format, keep every functional value in scalar `w` temporaries
  (32-bit integers), bump-allocate in a cache-resident nursery slice of
  one `p` arena, evacuate survivors with a ~50-line barrier-free Cheney
  copy, and compile straight through [Compile.compile_allocated] without
  invoking `clang` or `FilPizlonator`.

> Milestones M0–M3 are built and measured. M4 now provides
> [an in-process compiler library](../anf/lib/), including
> [a Gallina regex compiler](../anf/rx/).
> [Proof-certified SFI for arena-confined code](sfi.md) describes the
> follow-on native x86-64 SFI target and Rocq-proved isolation verifier
> over the same 32-bit arena. M4's three-stage bootstrap and M5's proofs
> remain ahead. Section 7 separates the measurements from the remaining
> hypotheses.

## 1. Why routing Gallina through C++ or C hurts

[The Gallina backend](gallina-backend.md) already extracts nanofil's
reader, pizlonator, validator, promotion pass, register allocator and
x86-64 emitter from Rocq. M6, M8, Crane's `joom/refactor`, CertiRocq's C
backend, and M3 of this campaign measured the extraction targets on the
36-function regex module `rx.ir` and on Lua's `lvm.ir`, where every
build prints identical assembly bytes:

| Build | `compile` (`rx` / `lvm`) | `compile-allocated` | Peak RSS (`rx` / `lvm`) |
|---|---|---|---|
| Prolog (`nanofil`) | 1.27 s / 2.87 s | — | 43 / 162 MB |
| OCaml (`ocamlopt`) | 0.34 s / 1.72 s | 0.41 s / 1.68 s | 56 / 149 MB |
| Crane C++ (M6) | 2.40 s / 8.36 s | 2.87 s / 9.53 s | 76 / 577 MB |
| Crane C++ (M8 `rc.h`) | 0.96 s / 4.75 s | 1.30 s / 4.59 s | 55 / 382 MB |
| Crane C++ (M8 `libgc`) | 1.01 s / 5.07 s | 1.50 s / 4.82 s | 79 / 436 MB |
| Crane C++ (256 MB heap) | 0.76 s / — | 1.01 s / — | 285 MB / — |
| Crane `joom/refactor` (native) | 0.70 s / 3.56 s | 0.89 s / 3.28 s | 41 / 297 MB |
| Crane `joom/refactor` (`filcc`) | 9.66 s / 51.0 s | 12.78 s / 45.9 s | 228 / 1200 MB |
| CertiRocq C (`clang`, raw) | 8.89 s / 48.95 s | 13.77 s / 91.42 s | 185 / 1065 MB |
| CertiRocq C (`clang`, folded) | 1.06 s / 8.07 s | 1.32 s / 6.66 s | 101 / 648 MB |
| CertiRocq C (`filcc`, raw) | 165.4 s / — | — | 994 MB / — |
| CertiRocq C (`filcc`, folded) | 9.54 s / — | 10.40 s / — | 512 / 433 MB |
| **λANF → IR** (M3, Fil-C) | **0.75 s** / **13.7 s**† | **0.95 s** / **8.3 s**† | **89** / **422 MB**† |

> † M3's run uses the 4.4 MB packaged `lvm.ir` (3.5 MB in the earlier
> rows). Paired in interleaved runs on the same orb and input, `ocamlopt`
> takes `0.23 / 0.29 s` (`57 MB`) on `rx.ir` and `3.4 / 2.6 s` (`279 MB`)
> on `lvm.ir`, putting M3 at **3.2–4.0× `ocamlopt`** (**3.3×** on `rx.ir`,
> **11–13× faster under Fil-C** than either Crane `joom/refactor` or
> folded CertiRocq C).

### What M6, M8, and `joom/refactor` found on Crane C++

Bloomberg's Crane extracts the backend to C++ ([gallina-backend.md](gallina-backend.md)).
Across M6, M8, and a follow-up round on Crane's `joom/refactor` branch
(`fa70df57`, 50 separately extracted C++26 files with `Loopify`,
`NonAtomicRc`, and `SharedVariant`):

- **Reference counting and `SharedVariant` reach ~2× natively.** At M6
  (`2.40 s` on `rx.ir`), `perf record` found ~15% of time in freeing
  reference-counted `Term` trees (`2.40 s → 2.05 s` when `~Term` was
  emptied), ~15% copying/moving `Term` variants, and 7% in `memmove`.
  M8's `FastVariant`, `BoxedFields`, `BoundedNesting` and early-exit
  `Loopify` brought `rx.ir` to `0.96 / 1.30 s`, and `joom/refactor`'s
  one-word `SharedVariant` reaches **`0.70 / 0.89 s` at `41 MB`** on
  `rx.ir` (`3.56 / 3.28 s` at `297 / 283 MB` on `lvm.ir`, vs. `0.36 /
  0.46 s` and `1.92 / 1.85 s` in that round's `ocamlopt` run; native
  extraction takes `13–15 s` and 16-core `clang -O2` takes `50 s`).
- **24-byte `Term` values and recursion on the M8 pin.** Under M8's
  `Set Crane GC`, all 52 inductives became trivially copyable and
  trivially destructible, while `Term` stayed 24 bytes — wider than the
  16-byte register threshold of the x86-64 SysV ABI. Of the 12 recursive
  functions `Loopify` declined, `clang` turned no more into loops under
  `CRANE_GC` than under reference counts (five kept self-calls in both
  builds, six were inlined, one had none).
- **Non-moving collectors drown in tiny functional allocations — both in `libgc` and in FUGC.**
  On `rx.ir`, `compile` makes **17.65 million allocations**, 14 million
  of them 32 bytes or smaller. Under native Boehm `libgc` (`1.01 s`),
  **65–70%** of wall time was inside `libgc` (48% even with a 256 MB
  initial heap), leaving ~**0.30 s** of mutator work. On M8's monolithic
  36k-line C++ file, `filcc` stopped in `FilPizlonator`'s
  `computeFrameIndexMap` at **8.9 GB** / 17 CPU minutes (cause not
  established). Splitting into 50 files on `joom/refactor` lets `filcc
  -std=c++2c -O2` finish in 8 minutes wall (38 CPU minutes, largest file
  2.0 GB) and run cleanly — at **`9.66 / 12.78 s` (`228 MB`) on `rx.ir`**
  and **`51.0 / 45.9 s` (`1.2 / 1.1 GB`) on `lvm.ir`**, essentially tied
  with folded CertiRocq C under `filcc` (`9.54 / 10.40 s`). By `perf` on
  `rx.ir`, **78% of samples are in the Fil-C runtime and 63% in FUGC
  marking**: the collector, not the generated C++, dominates.

### Why `ocamlopt` runs in 0.34 s — and why it cannot be `libnanofil`

`ocamlopt` matches the ~0.30 s pure mutator time because its runtime is
built around short-lived algebraic data: every value is one uniform
tagged word, nursery allocation decrements a hardware register and
checks one bound, and minor GC touches only live survivors. What it
cannot do is link into a Fil-C library such as a pizlonated `libpcre2`:
its runtime is native OCaml, outside Fil-C's capability model, so `rxc`
has to spawn `nanofil-backend` as a separate OS process on every cache
miss.

### The active comparison point: CertiRocq's own C backend

Before building a new backend, a companion experiment
([CertiRocq C build of the Gallina backend](https://ampcode.com/threads/T-01a1c7da-3aaf-76c0-bea7-1603749ae0bc))
tested CertiRocq's λANF-to-Clight C pipeline end-to-end on all six
`rocq/backend` entry points (`read_text`, [Compile.compile],
[Compile.compile_promoted], [Compile.compile_allocated],
`rev_lines_parts`, `first_todo`), both natively and under `filcc`:

- **CertiRocq's default inliner hangs; `--anf-variant 8` emits 3.89M lines.**
  At default `-O 1`, `inline_shrink_loop` stalls past 200 s before and
  after closure conversion. Passing `--anf-variant 8` skips those two
  loops while keeping `shrink_err`, `uncurry_top`, `inline_uncurry`,
  `lambda_lift`, `closure_conversion_hoist`, `DPE` and
  `merge_dup_funs`, finishing in **157 s** at `-O 1`
  (`65 s` at `-O 0`) with zero changes to `rocq/backend/*.v` and
  emitting **3,892,446 lines of Clight C** (135 MB, ~21k functions; split
  into 16 shards, `clang -O1` builds it in 19.3 s).
- **Raw native `clang -O1` is byte-identical at 29–61× OCaml's time; static string folding and C overrides bring it to 3.1×.**
  Because CertiRocq's stack-frame GC links a local
  `c: struct stack_frame frame` into `tinfo->fp`
  (`c: tinfo->fp = &frame`), the C compiler cannot tail-call-optimize
  even genuine Gallina tail loops (such as `IrText`'s byte reader on a
  367 kB chunk), overflowing an 8 MB C stack on `rx.ir`. Under
  `ulimit -s unlimited` (and after fixing a `Loader.v` vs.
  `Generate Glue` `bool` tag inversion), raw native C matches `ocamlopt`
  byte-for-byte across `rx.ir` (`8.89 s` `compile`, `12.28 s`
  `compile-promoted`, `13.77 s` `compile-allocated`; `0.26–0.33 s` in
  OCaml on the same orb) and `lvm.ir` (`48.95 s`, `48.89 s`, `91.42 s`
  at up to **1,065 MB** RSS, vs. `1.50–1.74 s` and `213–231 MB` in
  OCaml). Folding the 28,793 `Ascii` and 28,791 `String` literal
  allocations into 3,425 static nodes (`split_nb.py`) and overriding hot
  stdlib, map and reader loops in C (`overrides.c`) eliminates the stack
  overflow and brings native CertiRocq C to **`1.06 s`, `1.12 s` and
  `1.32 s`** (`90–101 MB` RSS) on `rx.ir` (**3.1–3.2× OCaml**, matching
  Crane's `0.96 / 1.30 s`) and **`8.07 s`, `6.19 s` and `6.66 s`**
  (`640–648 MB` RSS) on `lvm.ir`.
- **Under `filcc`, default `intnat` panics and `-DVERIFFI` runs `rx.ir` in 165.4 s raw and 9.54 s folded.**
  Sharded into 16 files, CertiRocq's C avoids `FilPizlonator`'s
  `computeFrameIndexMap` blowup (`54.1 s` wall, `1.15 GB` RSS in default
  mode; `176.3 s` wall raw and `143 s` folded, `1.96 GB` RSS under
  `-DVERIFFI`). Default `c: typedef intnat value` traps immediately at
  run time (`cannot read pointer with null object`) because casting
  pointers through `intnat` strips capabilities. Compiling with
  `-DVERIFFI` (`c: typedef void *value`, plus three `(intnat)` casts on
  generated tag bit-ops) **runs cleanly and prints byte-identical
  assembly without modifying `gc_stack.c`**: each generation `space` is
  one `malloc` array of `c: void *` slots, so `$alloc + 1` keeps the
  generation's capability (`[-1]` header reads stay in bounds), odd
  immediates and headers sit as null-capability `c: void *` words,
  closure code pointers preserve their function capabilities in `aux`,
  and Cheney copying copies both payload and `aux`. On raw C, paying for
  `c: void *` on every functional word costs **18.6× native CertiRocq C**
  (**165.4 s wall, 994 MB RSS** on `rx.ir` `compile`). With static
  string folding and `overrides.c`, `filcc -DVERIFFI` runs `rx.ir` in
  **`9.54 s` (`512 MB`)** for `compile`, **`8.39 s` (`424 MB`)** for
  `compile-promoted` and **`10.40 s` (`433 MB`)** for
  `compile-allocated` — a **17.3× speedup** under Fil-C, and **7.5–8.5×
  native folded CertiRocq C** because every remaining `value` word is a
  dual-space `intval` + `aux` pointer operation tracked by `gc_stack.c`,
  Pizderson frames, and FUGC's store barrier.

## 2. What Fil-C capabilities actually cost on functional heaps

In Fil-C ([filc.md](filc.md), [abi-findings.md](abi-findings.md)), a
pointer has two physical layouts:

- **In flight** (registers and frame slots): a `p` value ([Syntax.P]) is
  a 16-byte [[flight-pointer|flight pointer]], holding the 64-bit
  `intval` address and the 64-bit [[lower]] pointer to the target's
  `c: struct filc_object` header.
- **At rest in memory**: C compatibility keeps `sizeof(void *)` at 8
  bytes. Storing a pointer writes its 8-byte `intval` to the payload and
  its 8-byte `lower` to a separate [[aux]] allocation (`auxp[ptr - lower]`),
  created on the first pointer store by
  `filc_object_ensure_aux_ptr_outline` and rounded to `GCMinAlign` (16
  bytes). Every pointer store also tests `filc_current_marking_state`
  for [[fugc|FUGC]]'s grey-stack Dijkstra incremental-update store
  barrier (`filc_store_barrier_for_lower_slow`).

Immediately below `lower` sits the 16-byte `c: struct filc_object`
header (`upper` at `lower - 16`, `aux` flags and pointer at
`lower - 8`). A 2-field constructor such as `cons` (holding at least one
pointer field) therefore pays for two heap objects, not one:

```diagram
┌──────────────────────────────────┐ ← lower - 16
│ upper: one past payload (8 B)    │   16 B header
│ aux: flags + aux pointer (8 B)   │
├──────────────────────────────────┤ ← lower
│ field 0 intval (8 B)             │   16 B payload
│ field 1 intval (8 B)             │
├──────────────────────────────────┤ ← auxp
│ field 0 lower + field 1 lower    │   16 B aux (2nd object)
└──────────────────────────────────┘
```

Comparing one 2-field recursive constructor across all four substrates
shows why functional allocation traffic behaves so differently on each:

| Substrate | Bytes / 2-field node | Write barrier & roots |
|---|---|---|
| Fil-C (`p` fields) | **48 B** across 2 objects (16 B header + 16 B payload + 16 B `aux`; 32 B if scalar leaf) | `ensure_aux` + Dijkstra store barrier; `lowers[]` frame roots |
| Crane C++ | **24 B** `Term` variant + heap child (`rc.h` count or `libgc` block) | refcount updates or `libgc` lock/mark; C++ stack temporaries |
| OCaml / CertiRocq | **24 B** (8 B header + two 8 B words) | generational write barrier on mutation only; shadow/stack scan |
| **32-bit `w` arena** | **12 B** (4 B header + two 4 B `w` words) | **none** (pure functional, zero `p` in arena, zero FUGC roots) |

## 3. The 32-bit single-arena value representation

Instead of giving each Gallina constructor its own Fil-C allocation, a
compiled functional module holds **one** Fil-C capability `arena` of
[[class]] `p` ([Syntax.P]), backed by a contiguous anonymous mapping
viewed as `c: uint32_t arena[]`. Inside the module, every Gallina value
travels as an ordinary scalar temporary of class `w` ([Syntax.W], 32-bit
integer).

### Virtual layout and physical memory

One contiguous index space splits into a lower **major slice** for
promoted survivors, a fixed **nursery window** at the top for bump
allocation, and a small **guard tail** past `NURSERY_END`:

```diagram
┌──────────────────────────────────┐ ← 0
│ major survivors (faulted on GC)  │
├──────────────────────────────────┤ ← major_idx
│ unfaulted virtual pages (0 RSS)  │
├──────────────────────────────────┤ ← nursery_base
│ bump nursery (2–4 MiB, L2/L3)    │
├──────────────────────────────────┤ ← nursery_end
│ guard tail (4 KiB = 1024 words)  │
└──────────────────────────────────┘ ← slab_end
```

On 64-bit Linux, reserving an unbacked anonymous range with
`c: mmap(NULL, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0)`
consumes virtual address space without faulting physical frames until
words are written. Under Fil-C, `mmap` routes through `zsys_mmap`
(`FILC_OBJECT_FLAG_MMAP`), which hands back a genuine `p` capability
with `aux = NULL`, and `c: madvise(arena, major_bytes, MADV_DONTNEED)`
routes through `zsys_madvise` to release physical major pages in `O(1)`
between independent compiler invocations while keeping the capability
valid. M1 verified that `verse_heap` skips zeroing `FILC_OBJECT_FLAG_MMAP`
payloads and touches only one 4-byte chunk-map word per 512 KiB chunk
(**8 KiB/GiB**), granting single reservations up to **4 TiB** in
`fugc_destructor_heap` and adding only **+0.37 MiB** RSS for the full
`8 GiB + 4 KiB` arena.

### Uniform 32-bit tagged words (`w`) and block headers

Every functional value is one 32-bit `w` word, following OCaml's low-bit
tagging shrunk to 32 bits:

| Bit 0 | Layout of `w` word | Meaning |
|---|---|---|
| `1` | `c: (val << 1) | 1` | Unboxed 31-bit immediate: constant constructors (`None`, `[]`, `true`, `O`), mapped `ascii` bytes, small integers, or hoisted function IDs |
| `0` | `c: idx << 1` | Boxed value at word index `idx = w >> 1` in `arena[]`, addressing up to `2^31` words (**8 GiB** of 4-byte cells; word `0` reserved) |

Because 0-ary constructors are always odd immediates, **every boxed
block in `arena[]` has arity `k ≥ 1`**: at least two 32-bit words, a
header at `arena[idx]` followed by `k` field words at
`arena[idx + 1 .. idx + k]`. That guarantees `arena[idx + 1]` always
exists to store a forwarding index during Cheney evacuation.

```diagram
┌──────────────────────────────────┐ ← 4 * idx
│ header: arity:22 · st:2 · ord:8  │
├──────────────────────────────────┤ ← +4
│ field 0 (or forwarding dst)      │
├──────────────────────────────────┤
│ fields 1 .. k - 1 (w words)      │
└──────────────────────────────────┘ ← +4 * (k + 1)
```

Putting both generations inside one `arena[]` base capability buys four
properties at once:

- **Branchless field loads.** Reading field `i` of `y` is
  `arena[(y >> 1) + i + 1]` whether `y` lives in the nursery or in
  major.
- **One-comparison nursery test.** During minor GC, a boxed word `v` is
  young iff `(v >> 1) >= NURSERY_BASE` (`cmp(uge, w)`).
- **4× cache density over Fil-C pointer nodes.** A 2-field `cons` cell
  is 12 bytes (three `w` words), fitting five list nodes per 64-byte
  cache line instead of one or two.
- **Pure-`w` closures.** A hoisted function's code pointer is not a
  64-bit native address or a `p` capability: each hoisted function in
  the module gets a dense integer ID encoded as an immediate
  `c: (fid << 1) | 1` in field 0 of a 2-field closure block
  `[fid_imm, env]`. Nothing in `arena[]` ever triggers `ensure_aux` or
  a FUGC barrier.

## 4. CertiRocq's real λANF and its lowering to Nanofil IR

In the MetaRocq → λ□ (`EAst.term`) → CertiRocq λANF pipeline, types and
`Prop` proofs are erased, multi-argument applications are uncurried,
free variables are packaged into explicit closure records
(`closure_conversion_hoist`), and every intermediate result is bound to
a variable. In `CertiRocq.LambdaANF.term`, the real expression grammar
has nine constructors plus mutually recursive `fundefs`:

```rocq
Inductive exp : Type :=
| Econstr (x : var) (t : ctor_tag) (ys : list var) (e : exp)
| Ecase (x : var) (arms : list (ctor_tag * exp))
| Eproj (x : var) (t : ctor_tag) (n : N) (y : var) (e : exp)
| Eletapp (x : var) (f : var) (ft : fun_tag) (ys : list var) (e : exp)
| Efun (fds : fundefs) (e : exp)
| Eapp (f : var) (ft : fun_tag) (ys : list var)
| Eprim_val (x : var) (p : primitive_value) (e : exp)
| Eprim (x : var) (p : prim) (ys : list var) (e : exp)
| Ehalt (x : var)
with fundefs : Type :=
| Fcons (f : var) (ft : fun_tag) (xs : list var) (body : exp) (rest : fundefs)
| Fnil.
```

Two details missing from simplified textbook ANF matter directly in the
lowering:

1. **`Efun` join continuations must become IR blocks, not functions.**
   When CertiRocq's ANF translator lowers `let x := match y with ... in e`,
   it binds `e` as a local 1-argument function `Fcons k ft [x] e Fnil`
   called in tail position (`Eapp k ft [r]`) from each branch so `e` is
   not duplicated. In CertiRocq's C backend, skipping `inline_shrink_loop`
   turned those continuations into the 21,175 hoisted `f_case_*` C
   functions seen on `Compile.compile`. Because Nanofil IR is a CFG with
   phis (`block(Label, Phis, Insts, Jump)`), any local `Fcons` whose
   uses are all tail `Eapp`s in scope lowers directly to a `block` with
   `phi(tmp(x), w, Pairs)` — no closure, no call, and no dependence on
   an exponential inlining loop.
2. **Constructor tags and stdlib primitives.** In λANF, `t : ctor_tag`
   is a global `positive` key into `ctor_env`, which gives both
   `ctor_arity` and `ctor_ordinal` (the 0-based index within one
   inductive, separate for 0-ary and boxed constructors). And as the
   19,616 `Ascii` allocations in `compile8.c` showed, stdlib `ascii`,
   `string`, `nat` and `Z` must be mapped before or at λANF lowering:
   `ascii` to immediate bytes `c: (byte << 1) | 1`, `string` to packed
   byte blocks in `arena[]`, and `Z` / `nat` to 31-bit signed/unsigned
   immediates with an overflow branch to multi-word arena bigints.

### Instruction-by-instruction lowering

Each hoisted λANF function lowers to a Nanofil IR `func` taking
`param(p, tmp(arena))`, `param(p, tmp(state))` (holding `young_idx`,
`major_idx`, `nursery_end`, and the shadow root stack pointer; `young_idx`
stays cached in a local `w` temporary between calls) and `param(w, tmp(Xi))`
for its λANF parameters. Following `LambdaANF_to_Clight_stack.max_allocs`,
all `Econstr` allocations along a call-free segment coalesce into **one**
nursery bound test `young_idx + max_words > NURSERY_END` at the head of
the segment (in [AnfLower.v](../anf/lower/AnfLower.v), at most `seg_cap`
= 128 words, so any test fits an empty nursery; a longer segment tests
again when it has used them):

| λANF form | Nanofil IR lowering (`arena : p`, values at class `w`) |
|---|---|
| `Econstr` (0-ary) | Bind `tmp(x)` at `w` to immediate `const(2 * ord + 1)`, continue with `e` |
| `Econstr` (`k`-ary) | Bump `idx = young_idx` by `k + 1`; `raw_store`s for header `(k << 10) \| ord` and `y1..yk` through one `flight` + `check(0, 4*reserved, write, 4)` that covers every word the segment reserved, shared by its later constructors; bind `tmp(x)` to `idx << 1`. A constant of the program body is stored once in the major heap (`anf_lower_major`) instead |
| `Eproj` | Shift `idx = shr(y, 1)`, scale `4 * idx` at class `l`, `flight` + `check` + `touch` + `raw_load(uw, 4*(i+1))` into `tmp(x)`; a run of projections from one block shares the check |
| `Ecase` | Test `and(x, 1)`: immediate chain switches on `shr(x, 1)`; boxed chain loads `hdr = arena[x >> 1]` once and branches on `and(hdr, 255)`; local `Efun` join arms merge at a `block` with `phi` |
| `Eapp` (local) | Intra-CFG `goto(poll(L_f))` feeding `L_f`'s entry `phi`s (polls every cycle, zero stack growth) |
| `Eapp` (call) | Known `f`: `call` `global(F)` then `ret`. Closure code `v` (the odd fid immediate projected from the closure record): `call` `anf_applyN(v, ...)`, a binary search on the fid ending in a direct call |
| `Eletapp` | Push boxed temporaries in `FV(e) \ {x}` onto `state`'s `w` root stack, flush `young_idx`, `call` `f`, reload `young_idx` and spilled `FV(e)` (updated if GC ran), continue with `e`; `Eletapp(x, f, ys, Ehalt x)` is a tail `Eapp` |
| `Eprim_val` / `Eprim` | Tagged 31-bit operations on `w` (e.g. `add`: `add(a, b - 1)` with 64-bit `l` overflow check when lowering `Z`) |
| `Ehalt` | Flush `young_idx` to `state`, `ret(tmp(x))` |

### Worked examples: `Cons` allocation and `list_sum` in checked IR

Allocating a 2-field `Cons(h, tl)` cell (boxed ordinal `0`, arity `2`,
so header `(2 << 10) | 0 = 2048`) after the segment's coalesced nursery
check emits one `flight`, one 12-byte `check`, and three `raw_store`
instructions sharing that proof:

```prolog
let(tmp(idx64), l, ext(uw), [tmp(yg)]).
let(tmp(off), l, shl, [tmp(idx64), const(2)]).
flight(tmp(dst), add, [address(tmp(arena)), tmp(off)], lower(tmp(arena))).
% The check covers the header and both fields.
let(tmp(a), a, check(0, 12, write, 4), [tmp(dst)]).
raw_store(w, 0, const(2048), tmp(a)).               % header: arity 2, ordinal 0
raw_store(w, 4, tmp(h), tmp(a)).                    % field 0
raw_store(w, 8, tmp(tl), tmp(a)).                   % field 1
let(tmp(yg1), w, add, [tmp(yg), const(3)]).         % bump young_idx by 3 words
let(tmp(x), w, shl, [tmp(yg), const(1)]).           % even-tagged boxed index
```

Walking that list in tail-recursive `list_sum` (`Nil` immediate `1`, `h`
at `+4`, `tl` at `+8`) uses nothing outside
[Syntax.v](../rocq/theories/core/Syntax.v)'s core subset today:

```prolog
% Checked Nanofil IR for tail-recursive list_sum(arena, xs, acc).
% Nil = 1 ((0 << 1) | 1); Cons(h, tl) at idx has h at +4, tl at +8.
func(list_sum, local, w,
     [param(p, tmp(arena)), param(w, tmp(xs0)), param(w, tmp(acc0))], [
    block(entry, [], [], goto(loop)),
    block(loop, [
        phi(tmp(xs), w, [entry-tmp(xs0), step-tmp(tl)]),
        phi(tmp(acc), w, [entry-tmp(acc0), step-tmp(acc1)])
    ], [
        let(tmp(tag), w, and, [tmp(xs), const(1)])
    ], branch(tmp(tag), done, step)),
    block(step, [], [
        let(tmp(idx), w, shr, [tmp(xs), const(1)]),
        let(tmp(idx64), l, ext(uw), [tmp(idx)]),
        let(tmp(off), l, shl, [tmp(idx64), const(2)]),
        flight(tmp(cell), add, [address(tmp(arena)), tmp(off)], lower(tmp(arena))),
        let(tmp(a), a, check(0, 12, read, 4), [tmp(cell)]),
        touch(tmp(a)),
        let(tmp(h), w, raw_load(uw, 4), [tmp(a)]),
        let(tmp(tl), w, raw_load(uw, 8), [tmp(a)]),
        let(tmp(h0), w, sub, [tmp(h), const(1)]),
        let(tmp(acc1), w, add, [tmp(acc), tmp(h0)])
    ], goto(poll(loop))),
    block(done, [], [], ret(tmp(acc)))
]).
```

Notice what [Regs.v](../rocq/backend/Regs.v) ([Regs.valid_alloc])
already makes of this function without any new compiler pass:

- Both field reads (`+4` and `+8`) share **one** `check(0, 12, read, 4)`
  (fused through `touch(tmp(a))` at offset `0`, as [Fuse.v](../rocq/backend/Fuse.v)
  expects) under M7's forward [[evidence]] rules ([m7.md](m7.md), [stage_func]),
  because `raw_load(uw, 4)` is [evidence_preserving].
- `xs` and `acc` are integer `w` phis; `Regs.v` colors phi partners into
  the same callee-saved/scratch GPRs (`%r10`, `%r11`, `%rbx`,
  `%r12`–`%r15`) so the loop back-edge updates registers in place.
- Only **one** `p` capability (`tmp(arena)`) is live in the entire
  function: one slot in `lowers[]`, regardless of how deep the functional
  data structure is.

### Exact root scanning without Pizderson frame blowup

In λANF, a non-tail call occurs only at `Eletapp(x, f, ft, ys, e)`. The
values that must survive the call are exactly `FV(e) \ {x}`. Because
every one of them has class `w`, neither `frame_slots.pl` /
`FrameSlots.v` nor `FilPizlonator` treats them as pointer roots, and
FUGC never inspects functional stack frames. Instead, `Eletapp` writes
the live boxed `w` temporaries into a contiguous `c: uint32_t roots[]`
slice in `state` before calling `f`, and reloads them into fresh SSA
temporaries on return in case a minor collection evacuated nursery
blocks into major.

## 5. Zero-barrier Cheney minor GC

Because pure Gallina never mutates an existing constructor field, an
object in the major slice (`0 .. major_idx`) can **never** point into
the nursery (`NURSERY_BASE .. young_idx`): every child of a promoted
block was allocated before its parent and is evacuated alongside it.
Unlike OCaml or CertiRocq's general C runtime (`gc_stack.c`), the minor
collector needs **no write barrier and no remembered set**.

When a segment's coalesced nursery test `young_idx + max_words > NURSERY_END`
fires, a self-contained Cheney evacuator copies only live nursery
survivors into `major_idx` and resets `young_idx = NURSERY_BASE`:

```c -O
#include <stddef.h>
#include <stdint.h>

struct anf_state {
    uint32_t young_idx;
    uint32_t major_idx;
    uint32_t nursery_base;
    uint32_t major_limit;
    uint32_t root_sp;
};

static uint32_t evacuate_word(uint32_t *arena, struct anf_state *st, uint32_t w) {
    if (w & 1U)
        return w;
    uint32_t idx = w >> 1;
    if (idx < st->nursery_base)
        return w;
    uint32_t hdr = arena[idx];
    if (hdr == 0xFFFFFFFFU)
        return arena[idx + 1] << 1;
    uint32_t arity = hdr >> 10;
    uint32_t dst = st->major_idx;
    st->major_idx = dst + arity + 1U;
    arena[dst] = hdr;
    for (uint32_t i = 1; i <= arity; i++)
        arena[dst + i] = arena[idx + i];
    arena[idx] = 0xFFFFFFFFU;
    arena[idx + 1] = dst;
    return dst << 1;
}

void minor_gc(uint32_t *arena, uint32_t *roots, struct anf_state *st) {
    uint32_t scan = st->major_idx;
    for (uint32_t r = 0; r < st->root_sp; r++)
        roots[r] = evacuate_word(arena, st, roots[r]);
    while (scan < st->major_idx) {
        uint32_t arity = arena[scan] >> 10;
        for (uint32_t i = 1; i <= arity; i++)
            arena[scan + i] = evacuate_word(arena, st, arena[scan + i]);
        scan += arity + 1U;
    }
    st->young_idx = st->nursery_base;
}
```

> Click **IR** on `minor_gc` or `evacuate_word` above on the site to
> inspect the exact checked Nanofil IR that nanofil's C frontend and
> pizlonator already emit for the collector itself.

### What happens when the major slice grows

Cheney minor evacuation reclaims the 95–99% of functional allocations
that die in the nursery, but long compilations still promote survivors.
Two regimes need distinguishing:

- **Per-unit and streaming runs.** A regex compile in `rxc` (`rx.ir`)
  holds ~30 MB live at most; [EmitModule.v](../rocq/backend/EmitModule.v)
  already compiles SQLite one module item at a time so assembly lines do
  not stay live across the whole file. Resetting `major_idx = 0` (and
  calling `MADV_DONTNEED` past a threshold) between independent units
  reclaims the entire major heap in `O(1)`.
- **Whole-module compiles.** SQLite's 78 MB IR text peaked at 1.3 GB in
  OCaml ([gallina-backend.md](gallina-backend.md), M4). If promoted data
  within a single unit ever approaches `major_limit`, two remedies stay
  inside the 32-bit `w` representation: a larger virtual major range (up
  to `8 GiB - 4 MiB` with `MAP_NORESERVE`), or a two-finger / semi-space
  major compaction pass run from the same `roots[]` stack when
  `major_idx + (young_idx - nursery_base) > major_limit`. If even the 8 GiB
  addressable limit is exceeded, the runtime traps with `OutOfMemory` —
  which [Panics.v](../rocq/theories/logic/Panics.v) classifies as a [refusal],
  not a safety failure.

## 6. IR extensions, `Semantics.v`, `Logic.v`, and the validator

### Does `call` have or need a tail form?

In [ir.pl](../src/ir.pl) and [Syntax.v](../rocq/theories/core/Syntax.v) today,
`call(Res, Callee, Args)` and `raw_call(Res, Callee, Args)` are ordinary
block instructions ([Syntax.inst]), **not** block-ending jumps
([Syntax.jump]); every Fil-C function pushes a Pizderson root frame on
entry (`filc_abi:lower_function/5`), restores it at `ret`, and tests
`%al` for unwinding after a call (`c_types.pl` treats C's `musttail`
attribute as a hint and lowers it to an ordinary call).

Whether λANF needs a tail-call instruction depends on which calls remain
after CFG lowering:

1. **Self-recursion, mutual `Efun` clusters, and join continuations.**
   No new IR form is needed. Lowering a tail `Eapp` within one function
   (or a mutually recursive cluster merged into one `func` with an entry
   tag dispatch) emits `goto(poll(L))` with `phi` arguments — zero stack
   frames and full register coalescing in `Regs.v`.
2. **Cross-function calls in direct-style ANF (`--direct`).** CertiRocq
   compiles in direct style by default (its `--cps` mode overflows the C
   stack on its own benchmarks). Cross-cluster `Eapp` depth is bounded
   by real call depth, and functional frames hold at most one `p` root
   (`arena`). Ordinary `call` followed by `ret` suffices unless a pass
   recurses deeply across unmerged higher-order functions.
3. **Unbounded cross-function tail calls.** Only if measurement on
   `Compile.compile` shows deep mutual or closure tail chains would we
   choose between a module-level dispatch trampoline (zero IR changes)
   and a genuine `tail_call` / `raw_tail_call` jump in [Syntax.jump]
   (popping the Pizderson frame before jumping when fast signatures
   match, at the cost of adding a constructor to every proof over
   `jump`). Keep `ir.pl` and `Syntax.v` untouched first and measure.

### Connecting to `Validate.v`, `Semantics.v`, and `Logic.v`

Because λANF lowers to standard checked Nanofil IR, it connects to the
formal campaign ([formal.md](formal.md), [logic.md](logic.md)) in four
distinct steps, each useful before the next is proved:

```diagram
Safety now: λANF lowering ─▶ Validate.valid ─▶ valid_no_unchecked ─▶ GIMSO
Panic-free: arena_inv ─▶ Logic.v WP rules ─▶ Logic.heap_never_panics ─▶ never_panics
Zero-check: entry span_test ─▶ Campaign 5 discharged(Cert) ─▶ raw movl
Refinement: MetaRocq λ□ ─▶ LambdaANF.eval ─▶ step_rel simulation ─▶ verified compiler
```

1. **Immediate GIMSO safety via the validator (`Validate.v`, `Soundness.v`).**
   Before any proof is written about `anf_lower`, its output passes
   [valid_fast] (`= [Validate.valid]`). By [valid_no_unchecked], no run
   ever reaches an [[unchecked]] access: a bug in `anf_lower` or in
   `minor_gc` can at worst trigger a clean Fil-C [[trap]], never memory
   corruption, even inside an untrusted C host process.
2. **Proving `[never_panics]` in [Logic.v](../rocq/theories/logic/Logic.v) without the full heap graph.**
   In today's validator, live check evidence is cleared at every
   `poll(L)` edge and `call`, because arbitrary C code might `free` a
   heap object. In [Logic.v](../rocq/theories/logic/Logic.v), however,
   [Runtime.v](../rocq/theories/core/Runtime.v)'s axiom [collector_live]
   guarantees that no safepoint ever frees a live region, and a pure
   λANF module never calls `free`. Even better, **spatial safety of
   `Eproj` does not depend on the GC graph invariant**: for any 32-bit
   `w` value `y` (`0 <= y < 2^32`) and any static field index
   `0 <= i < 1023`, the shifted word index `y >> 1` satisfies
   `0 <= y >> 1 < 2^31`, so the byte access `[4*(y>>1) + 4*(i+1), +4)`
   always lies below `2^33 + 4096` bytes (`SLAB_END` with the 4 KiB
   guard tail)! Only `Econstr` and `minor_gc` writes need the simple
   scalar bounds `0 <= major_idx <= nursery_base <= young_idx <= nursery_end`:

```rocq
Definition arena_bounds (base len : Z) (mj yg nb ne : Z) : Prop :=
  len = 2 ^ 33 + 4096 /\
  0 <= mj /\ mj <= nb /\
  nb <= yg /\ yg <= ne /\
  4 * ne <= 2 ^ 33.
```

   Combining `arena_bounds` with the Iris `live` token (`Heap.v`) proves
   [never_panics] via [Logic.heap_never_panics] by local arithmetic
   (`lia`) and Löb induction across `poll(L)` edges.
3. **Erasing bounds checks statically (`formal.md` Campaign 5).**
   Today's `ir.pl` cannot drop the `check` before an `Eproj` across a
   `poll` or `call` without a validator extension (`span_test` +
   [RenewIf] still tests the `FREE` flag natively and expires at
   safepoints). Once Campaign 5's `discharged(Cert)` gate accepts an
   entry `span_test(0, 2^33 + 4096)` paired with a `no-free` certificate
   from step 2, every `Eproj` lowers to a single bare x86-64 load
   (`movl 4(%rax,%rcx,4), %edx`) with zero check branches while keeping
   [valid_no_unchecked] closed.
4. **Functional correctness (`LambdaANF.eval` to [step_rel]).**
   Proving that the lowered IR computes the same result as Gallina uses
   the full representation relation — linking CertiRocq's big-step
   `bstep_cost` (`LambdaANF/eval.v`) to [Semantics.v](../rocq/theories/core/Semantics.v)'s
   small-step [step_rel] through Cheney's graph isomorphism on
   `arena[]`. Together with a verified backend simulation from `step_rel`
   to `Asm.v`, this closes the self-hosting loop noted at the end of
   [gallina-backend.md](gallina-backend.md).

### The C FFI boundary for `libnanofil`

Programs call the Gallina compiler through three Fil-C entry points,
declared in [nanofil.h](../anf/lib/nanofil.h). Their input and output
buffers use ordinary `p` capabilities:

```c
int nanofil_compile_ir(int command, const char *ir, size_t ir_len,
                       char **out, size_t *out_len);
int nanofil_compile_regex(const char *terms, size_t terms_len,
                          char **out, size_t *out_len);
void *nanofil_load(const void *image, size_t len);
```

On the first call, `libnanofil` initializes one persistent process-wide
arena and runs the compiler's entry point once. A collection moves its
closure and constants to the major heap, and the library records that
heap's length as a mark. Each later call rewinds to the mark with
`anf_arena_rewind`. If the heap grew more than 16 MiB past the mark,
the rewind also returns those pages to the kernel with `MADV_DONTNEED`.
A mutex serializes calls, so threads share the arena without compiling
concurrently.

Each call copies input into the arena in 1 MB pieces and copies output
back into a buffer that the caller frees. Shared-object output passes
through the Gallina assembler in [Encode.v](../rocq/backend/Encode.v)
and linker in [Elf.v](../rocq/backend/Elf.v). The compiler runs as
native Fil-C code; neither `clang` nor `filc++` compiles generated C or
C++ for it.

## 7. Knowns, hypotheses, and what needs measuring

| Status | Claim and basis / measurement needed |
|---|---|
| **Known** | `ocamlopt` compiles `rx.ir` in `0.26–0.34 s` (`56–60 MB`); Crane C++ mutator work is `~0.30 s` alongside `65–70%` in `libgc` over 17.65M allocations ([gallina-backend.md](gallina-backend.md), M6/M8) |
| **Known** | Crane `joom/refactor` (`SharedVariant`, 50 C++ files) reaches **`0.70 / 0.89 s`** (`41 MB`) natively on `rx.ir`, and compiles under `filcc` in 8 min wall (38 CPU min; monolithic M8 stopped at 8.9 GB in `computeFrameIndexMap`), running `rx.ir` in **`9.66 / 12.78 s`** (`228 MB`) and `lvm.ir` in **`51.0 / 45.9 s`** (`1.2 / 1.1 GB`) — 78% in the Fil-C runtime, **63% in FUGC marking** ([gallina-backend.md](gallina-backend.md)) |
| **Known** | CertiRocq C (`--anf-variant 8`, 16 shards) matches OCaml byte-for-byte: raw native `clang -O1` takes `8.89–13.77 s` on `rx.ir` (`165.4 s` / `994 MB` under `filcc -DVERIFFI`), while static string folding + `overrides.c` brings native C to **`1.06–1.32 s`** on `rx.ir` (`6.19–8.07 s` on `lvm.ir`) and `filcc -DVERIFFI -O1` (`143 s` build) to **`9.54 s` / `8.39 s` / `10.40 s`** (`424–512 MB`) on `rx.ir` ([CertiRocq C thread](https://ampcode.com/threads/T-01a1c7da-3aaf-76c0-bea7-1603749ae0bc)) |
| **Known** | `Regs.v` reaches `1.05×` of Prolog `-O` on regex code and compiles `rx.ir` in `0.30 s` (M7) |
| **Known (M0)** | On `list_sum`, `term_eqb` and persistent `avl` ([bench/arena/](../bench/arena/)), `nanofil-backend compile-allocated` over the 32-bit `w` arena runs at **`1.98×` `ocamlopt` today** (checked IR) and **`1.69×` with check erasure** (matching `filcc -O2` C arena's `1.64×`), vs. **`2.69×`** for a `void *` `-DVERIFFI` nursery and **`7.38×`** for per-node `malloc` + FUGC |
| **Known (stack)** | Joins and intra-cluster tail loops use constant stack; spilling only used frame slots (`d2784c6`, mean frame **483 → 159 B**) and inlining `orb` / `andb` into short-circuit arms (`5aeb3f5`, turning `existsb` and `forallb` into loops as in OCaml) brought `lvm.ir`'s stack **15.0 → 12.1 → 9.9 MiB**. The deepest remaining recursion on `lvm.ir` is `app` (**44,101 of 44,111** frames at 208 B, consing after recursion as `Order.v`'s `merge_steps` does). In `libnanofil.so` (`7f7251d`), each compile runs on a `makecontext` fiber of `64 MB + 16 B` per input byte, so callers pass on a **512 KB** process stack (§8, M3–M4) |
| **Known (M1)** | `zsys_mmap` (`MAP_NORESERVE`, `fugc_destructor_heap`) grants up to **`4 TiB`** in one reservation at **`8 KiB/GiB`** chunk-map overhead (**`+0.37 MiB`** RSS for the full `8 GiB + 4 KiB` arena), `zsys_madvise` (`MADV_DONTNEED`) reclaims `64 MiB` and `256 MiB` major slices immediately while keeping the `arena` capability valid, and [anf/](../anf/) passes 10,000 randomized tree-rewrite steps (1,851 minor GCs in a 256-word nursery) under `FUGC_SCRIBBLE=1 FUGC_VERIFY=1` |
| **Known (M2)** | [AnfLower.v](../anf/lower/AnfLower.v) lowers CertiRocq's `-O 1 --anf-variant 8` λANF of 13 programs (CertiRocq's 11 standalone tests, `Order.v`'s sort, `Asm.v`'s printer) to checked IR that [valid_fast] accepts, turning 5,169 of 8,106 hoisted functions into blocks; linked with [anf/](../anf/), every program prints `ocamlopt`'s bytes, also over a 256-word nursery under `FUGC_SCRIBBLE=1 FUGC_VERIFY=1` (up to 466,493 minor GCs). With unmapped `nat` / `ascii` / `string` on both sides and checks kept, wall time is **`3.2–6.9×`** `ocamlopt` on the six programs that run longer than startup and **`19.8×`** on `vs_hard`; in `order`, the collector takes 0.2% of the samples, `anf_apply2` 8% and CertiRocq's uncurry wrappers 12.5% (§8, M2) |
| **Known (M3)** | The full Gallina backend (`read_text`, [Compile.compile], [Compile.compile_promoted], [Compile.compile_allocated]) compiles through λANF → [AnfLower.v](../anf/lower/AnfLower.v) → `nanofil-backend compile-allocated` ([anf/backend/](../anf/backend/)), matching `ocamlopt` on **all 159 fixture runs** (53 IR fixtures × 3 commands, default + 4,096-word nursery under `FUGC_SCRIBBLE=1 FUGC_VERIFY=1`). After the per-call and short-circuit `orb`/`andb` rounds (`4a2ef2a`, `5aeb3f5`), it runs `rx.ir` in **`0.75 / 0.95 s`** (`89 MB`) vs. `0.23 / 0.29 s` (`57 MB`) in `ocamlopt` (**`3.3×`**) and the 4.4 MB `lvm.ir` in **`13.7 / 8.3 s`** (`422 MB`) vs. `3.4 / 2.6 s` (`279 MB`) (**`4.0× / 3.2×`**), missing the 2× mark; calls/prologues/epilogues take ~23%, spills 12%, bounds checks 11%, arena arithmetic 9%, and the collector **1.5%** (§8, M3) |
| **Known (M4)** | `libnanofil.so` ([anf/lib/](../anf/lib/)) links the arena-compiled Gallina backend, Gallina x86-64 assembler ([Encode.v](../rocq/backend/Encode.v), byte-identical to GNU `as` on 228 compiles), Gallina ELF shared-object linker ([Elf.v](../rocq/backend/Elf.v)) and Gallina regex compiler ([Rx.v](../anf/rx/Rx.v), byte-identical to [rx.pl](https://github.com/mbrock/filnix/blob/main/experiments/regex-nanofil/rx.pl) on 2,525 files), running each compile on a `makecontext` fiber (`64 MB + 16 B/byte`, up to **620 blocks** per regex in <5 s) and passing **795 IR compiles** and **57 regex compiles** on a **512 KB** process stack across both nurseries (`nanofil-anf-lib`). In-process via `memfd_create` + `dlopen`, `pcre2_jit_compile` compiles `hook.c`'s 39 patterns in **`1,488 ms` total** (vs. `12 s` via `rxc`) and passes `pcre2test -jit` on `testinput1` and `testinput2` (§8, M4) |

## 8. Milestones

Each milestone ends with a runnable gate and a recorded measurement, on
the pattern of [gallina-backend.md](gallina-backend.md).

**M0. Hand-lowered arena probe against `ocamlopt` and `filcc -DVERIFFI`.**
With the [CertiRocq C baseline](https://ampcode.com/threads/T-01a1c7da-3aaf-76c0-bea7-1603749ae0bc)
in hand (`8.89 s` native C and `165.4 s` / `994 MB` under
`filcc -DVERIFFI` on `rx.ir`), write three representative recursive
kernels (`list_sum`, `term_eqb`, AVL lookup + insert) directly in
Nanofil IR over the 32-bit arena, compiled by
`nanofil-backend compile-allocated`, both with standard `check`s and
with hoisted `span_test` / raw loads. Gate: difftest parity and `perf stat`
instruction + L1/L2 miss counts against `ocamlopt` and `filcc`.

*Done* ([bench/arena/](../bench/arena/)). `kernels.ir` (1,060 lines of
checked IR: `evacuate_word`, `minor_gc`, `list_build`, `list_sum`,
`term_build`, `term_eqb`, and persistent `FMapAVL`-shaped `avl_insert`,
`avl_bal` and `avl_lookup`) validates with [valid_fast], allocates with
[Regs.v](../rocq/backend/Regs.v), passes `difftest.sh` (`interp.pl` vs.
native Fil-C over a 64-word nursery forcing evacuations mid-recursion; a
planted un-reloaded `roots[]` bug fails immediately), and passes a
1,024-word nursery stress run (47,434 minor GCs) under
`FUGC_SCRIBBLE=1 FUGC_VERIFY=1`. Median wall times over 7 interleaved
CPU-pinned rounds on an orb (`scale = 3`: 24.6M `Cons` cells, 11.8M
`Term` blocks, 7.2M 24-byte `AVL` nodes; hardware PMU counters are
masked in the orb VM and can be collected on `swa`):

| Mode | `list_sum` | `term_eqb` | `avl` | Geomean | RSS |
|---|---:|---:|---:|---:|---:|
| `ocamlopt -O2` | 150.7 ms | 106.1 ms | 169.1 ms | **1.00×** | 9.5 MB |
| `c-arena-native` (`gcc -O2`) | 168.1 ms | 104.3 ms | 161.7 ms | **1.02×** | 19.3 MB |
| `c-arena-filcc` (`filcc -O2`) | 234.8 ms | 170.0 ms | 299.8 ms | **1.64×** | 46.7 MB |
| `arena-ir-erased` (`Regs.v`, no checks) | 236.3 ms | 179.0 ms | 309.0 ms | **1.69×** | 46.7 MB |
| `arena-ir-checked` (`Regs.v`, today) | 266.4 ms | 221.2 ms | 354.1 ms | **1.98×** | 46.7 MB |
| `filc-veriffi` (`void *` nursery) | 472.8 ms | 337.2 ms | 328.3 ms | **2.69×** | 99.8 MB |
| `filc-fugc` (per-node `malloc`) | 1082.4 ms | 1071.2 ms | 937.7 ms | **7.38×** | 35.9 MB |

Four findings shape M1–M5:

- **Within 2× of `ocamlopt` today, with zero IR or backend changes.**
  `arena-ir-checked` hits **1.98×** (`1.77×` to `2.09×`) using existing
  `check(0, Size, Rights, 4)` + `touch` + `FReused` field sharing.
- **Check erasure buys 15% (`1.98× → 1.69×`) and matches `filcc -O2` (`1.64×`).**
  Stripping the 96 inline check blocks (`erase_checks.py`: `list_sum`
  loop `36 → 24` x86-64 instructions, `list_build` `49 → 35`,
  `avl_lookup` `49 → 37`) brings `Regs.v` within 3% of Clang/LLVM `-O2`
  on the same arena. The remaining `1.02× → 1.69×` gap over native C is
  Fil-C's `poll` safepoints on loop back-edges and Pizderson frame
  push/pop on recursive calls (`term_eqb`, `avl_insert`).
- **FUGC per-node allocation is 7.38× (`10.10×` on `term_eqb`).** This
  supplies the runtime figure M8 could not measure on Crane: allocating
  tens of millions of short-lived 16–48 B functional nodes through
  `malloc` + FUGC is dominated by per-object allocation, `ensure_aux`
  and concurrent marking.
- **Even with mapped C ints, a `void *` nursery costs 2.69× and 2× RSS.**
  Isolating `-DVERIFFI` from CertiRocq's unary-`nat`/`Ascii` bloat still
  leaves a 1.6× runtime and 2.1× memory penalty over the 32-bit `w`
  arena from dual-space `intval` + `aux` writes and FUGC barriers.

**M1. The arena and Cheney collector as a verified-clean Fil-C module.**
Implement `anf_arena_init` (`zsys_mmap` / `zsys_madvise`), `minor_gc`,
shadow root helpers, packed byte blocks and 31-bit/bigint `Z` helpers in
~200 lines of C/IR compiled by nanofil. Stress with a 256-word nursery
under `FUGC_SCRIBBLE=1 FUGC_VERIFY=1` so evacuation runs every few
hundred constructors, plus `OutOfMemory` boundary tests. Gate: zero
panics or memory mismatches across 10,000 randomized tree-rewrite steps;
measured RSS of `MAP_NORESERVE` and `MADV_DONTNEED`.

*Done* ([anf/](../anf/)). `anf_arena.c` (`anf_arena_init`,
`anf_arena_reset`, `anf_arena_destroy`, `anf_minor_gc`, inline shadow
`roots[]` at `st + 1` so neither `arena` nor `st` allocates an `aux`
table, `ANF_ST_BYTES` no-scan byte blocks, canonical 31-bit /
base-`2^32` `ANF_ST_BIGINT` `Z` helpers, and `anf_oom` lowering
`__builtin_alloca((1ULL << 48) - 1)` to a core `alloc(16)` that every
runtime refuses with [OutOfMemory]) compiles cleanly through both Prolog
`nanofil -O` and `nanofil-backend compile-allocated` ([valid_fast] +
[Regs.valid_alloc], byte-identical on `compile`, `compile-promoted` and
`compile-nfb`). Under `FUGC_SCRIBBLE=1 FUGC_VERIFY=1` over a **256-word
nursery**, `test_arena.c` passes a `28^2`-pair differential `Z` suite
spanning `0` through `2^192` (49 minor GCs), adversarial `ANF_ST_BYTES`
blocks containing raw nursery-pointer-lookalike words (22 minor GCs),
**10,000 randomized algebraic tree-rewrite steps** with DAG diamond
sharing and mid-run `MADV_DONTNEED` resets (**1,851 minor GCs**, 63,658
words promoted, zero panics or mismatches), and `SIGTRAP` [OutOfMemory]
boundary checks (major exhaustion, oversized allocation, shadow root
overflow); five planted bugs (omitted forwarding marker, scanning
`ANF_ST_BYTES` or `ANF_ST_BIGINT` payloads, `-2^30` normalization
off-by-one, and omitted `major_limit` check) each fail immediately.
Orb RSS lifecycle on the full `8 GiB + 4 KiB` (`2^33 + 4096` B) arena
(`probe_mmap.c`, under `FUGC_SCRIBBLE=1 FUGC_VERIFY=1`):

| Stage (`8 GiB + 4 KiB` slab) | `VmRSS` | `ΔRSS` | `AnonDirty` |
|---|---:|---:|---:|
| Process baseline | 29.04 MiB | +0.00 MiB | 8.29 MiB |
| `anf_arena_init` (`+1 MiB` roots) | 29.41 MiB | **+0.37 MiB** | 8.41 MiB |
| Fault `4 MiB` nursery + guard | 33.24 MiB | +4.20 MiB | 12.78 MiB |
| Fault `64 MiB` in `major` | 97.43 MiB | +68.40 MiB | 76.80 MiB |
| `MADV_DONTNEED` reset (`64 MiB`) | 33.47 MiB | **+4.44 MiB** | 12.81 MiB |
| Fault `256 MiB` in `major` | 289.47 MiB | +260.43 MiB | 268.84 MiB |
| `MADV_DONTNEED` reset (`256 MiB`) | 33.51 MiB | **+4.48 MiB** | 12.85 MiB |
| After 5 FUGC cycles (arena live) | 33.66 MiB | +4.63 MiB | 13.26 MiB |

Two runtime details from `libpas` explain these numbers and guide M2–M4:

- **`8 KiB/GiB` chunk-map cost up to `4 TiB`.** In `verse_heap`,
  `finish_allocate_large` skips `pas_zero_memory` on
  `FILC_OBJECT_FLAG_MMAP` allocations and records one 4-byte
  `verse_heap_chunk_map_entry` per 512 KiB chunk (`8 KiB/GiB` of virtual
  span: measured `+0.61 MiB` RSS at `16 GiB`, `+2.50 MiB` at `256 GiB`,
  `+8.51 MiB` at `1 TiB`, `+32.51 MiB` at `4 TiB`).
- **Keep one persistent module arena; reset with `MADV_DONTNEED`.** While
  `arena` is live, FUGC never touches its payload even under
  `FUGC_SCRIBBLE=1 FUGC_VERIFY=1`. Because `fugc_destructor_heap` joins
  `fugc_scribble_set` when `FUGC_SCRIBBLE=1`, however, sweeping a *dead*
  (unmapped/unreachable) `MMAP` object calls `c: memset(start, 0xac, size)` across its
  full virtual length; keeping a single module-lifetime `8 GiB` arena and
  releasing promoted pages via `anf_arena_reset` (`zsys_madvise`) avoids
  dead-slab scribbling while reclaiming physical RAM in `O(1)`.

**M2. Core λANF → Nanofil IR compiler with CFG join recovery.**
Write `AnfLower.v` in Gallina, tapping CertiRocq's λANF pipeline after
`closure_conversion_hoist` (`--anf-variant 8` — no `inline_shrink_loop`):
recover local tail-called `Efun` continuations as `block` + `phi`,
compile self/cluster `Eapp` to `goto(poll(L))`, assign dense IDs to
hoisted functions for pure-`w` closures, coalesce `max_allocs` nursery
checks, and emit checked [Syntax.module] items validated by [valid_fast]
and lowered by [Compile.compile_allocated]. Gate: CertiRocq's standalone
programs and `rocq/backend/Asm.v` + `Order.v` match `ocamlopt` byte for
byte.

*Done* ([anf/lower/](../anf/lower/)). CertiRocq is tapped where `show_IR`
gets the result of `CertiRocq_pipeline`, after its whole λANF pipeline
under `-O 1 --anf-variant 8` (closure conversion, hoisting,
dead-parameter elimination and duplicate merging included):
[certirocq-anf-tap.patch](../nix/certirocq-anf-tap.patch), applied by
[certirocq-anf.nix](../nix/certirocq-anf.nix) on top of
[certirocq.nix](../nix/certirocq.nix), makes `CertiRocq Show IR` write
the program as Prolog clauses (`anf_ctor(T, I, Arity, Ord, Name)` from
`ctor_env`, `anf_ftag(T, Arity)`, `anf_name(F, Name)`, `anf_body(E)`).
[AnfLower.v](../anf/lower/AnfLower.v)
(1,247 lines of Gallina, extracted to `anf-lower`) reads them and writes
a checked module that `nanofil-backend compile-allocated` judges with
[valid_fast] and allocates with [Regs.v](../rocq/backend/Regs.v); nothing
in `ir.pl`, `Syntax.v`, `Validate.v` or the toolchain changed.

- **Join recovery.** A hoisted function that is never a value, never
  called by `Eletapp`, and all of whose tail callers lie in one cluster
  becomes a block of that cluster's IR function, with its parameters and
  the cached `young_idx` in its head's phis; a jump back to the same or
  an earlier body is `goto(poll(L))`. On the gate, 5,169 of 8,106
  hoisted functions become blocks.
- **Closures.** Functions used as values get dense fids (by arity, then
  name); a closure's code is its fid immediate, and a call through it
  goes to `anf_applyN`, a binary search on the fid ending in a direct
  `call`.
- **Allocation and roots.** One nursery test per call-free segment (at
  most 128 words), whose slow path spills the live values to `roots[]`
  and calls `anf_lower_reserve` ([anf_lower_rt.c](../anf/lower/anf_lower_rt.c),
  `anf_minor_gc`); one write check covers the segment's reserved words;
  around each `Eletapp` the live values go to `roots[]` and come back.
  The program body's closed constants are stored once in the major
  heap, which shrank `color`'s `anf_main` from 8.5 MB to 2.8 MB of IR
  (`compile-allocated`: 21 s, 221 MB).
- `Eprim_val` and `Eprim` (primitive integers, floats and strings) are
  refused as M3 work; no gate program uses them.

The gate ([tests/run.sh](../anf/lower/tests/run.sh), in
[shell.nix](../anf/lower/shell.nix)'s environment) runs CertiRocq's 11
standalone test programs, `order` (`Order.msort` / `sort` on 1,500
random terms) and `asm` (`Asm.v`'s printer on 300 groups of every line
kind), each writing its value as bytes, against the same Gallina
extracted to OCaml with nothing mapped and built by `ocamlopt`. All 13
print the reference's bytes with the default `2^20`-word nursery and
again with a 256-word nursery under `FUGC_SCRIBBLE=1 FUGC_VERIFY=1`.
The check `nanofil-anf-lower` ([nix/anf-lower.nix](../nix/anf-lower.nix))
runs the gate on demand; it builds CertiRocq, so no workflow runs it.
Times are the best of three wall times with a 1 GB stack on both sides,
process startup included (`clos`, which computes almost nothing, takes
12 ms against 3 ms):

The first table records the lowered programs' size and output.

| Program | Hoisted fns | Blocks | Fids | Asm lines | Output bytes |
|---|---:|---:|---:|---:|---:|
| `demo1` | 405 | 390 | 1 | 28,039 | 4,301 |
| `demo2` | 411 | 392 | 4 | 25,273 | 1,101 |
| `list_sum` | 148 | 88 | 14 | 48,963 | 3 |
| `vs_easy` | 1,984 | 1,119 | 495 | 622,854 | 4 |
| `vs_hard` | 1,970 | 1,118 | 490 | 636,405 | 4 |
| `binom` | 229 | 138 | 27 | 98,085 | 4 |
| `color` | 491 | 245 | 107 | 302,934 | 9 |
| `clos` | 161 | 93 | 19 | 53,279 | 1 |
| `rec_clos` | 161 | 91 | 15 | 57,954 | 100,001 |
| `rec_clos2` | 162 | 92 | 15 | 56,957 | 400,001 |
| `sha_fast` | 560 | 276 | 120 | 243,571 | 112 |
| `order` | 724 | 571 | 36 | 136,807 | 33,841 |
| `asm` | 700 | 556 | 37 | 184,551 | 138,451 |

The second records collections, wall time, and the 8 MB stack test.
The two GC columns use the default and 256-word nurseries, respectively.

| Program | GCs | GCs (256 words) | Arena | `ocamlopt` | Ratio | 8 MB stack |
|---|---:|---:|---:|---:|---:|---|
| `demo1` | 0 | 639 | 11 ms | 3 ms | startup | ok |
| `demo2` | 0 | 173 | 11 ms | 3 ms | startup | ok |
| `list_sum` | 0 | 46 | 12 ms | 3 ms | startup | ok |
| `vs_easy` | 0 | 220 | 12 ms | 3 ms | startup | ok |
| `vs_hard` | 52 | 215,176 | 277 ms | 14 ms | **19.8×** | ok |
| `binom` | 0 | 291 | 17 ms | 6 ms | startup | ok |
| `color` | 9 | 40,949 | 63 ms | 13 ms | 4.8× | ok |
| `clos` | 0 | 1 | 12 ms | 3 ms | startup | ok |
| `rec_clos` | 23 | 108,064 | 125 ms | 27 ms | 4.6× | arena overflows |
| `rec_clos2` | 59 | 258,067 | 272 ms | 84 ms | 3.2× | both overflow |
| `sha_fast` | 8 | 35,116 | 79 ms | 18 ms | 4.4× | ok |
| `order` | 112 | 466,493 | 687 ms | 99 ms | 6.9× | ok |
| `asm` | 34 | 146,080 | 232 ms | 51 ms | 4.5× | arena overflows |

- **Fail-first.** Leaving the reloaded roots unbound after a call (the
  values from before the call stay in use) makes the 256-word runs of
  `demo1` and `binom` trap and that of `order` fail.
- **The gap is calls, not collection.** In `order`, `perf` puts 0.2% of
  the samples in `anf_minor_gc`, 8% in `anf_apply2` and 12.5% in
  CertiRocq's `y_wrapper` uncurry wrappers; the hottest function (24%)
  makes a known call that returns a closure and applies it through
  `anf_apply2`, a curried call that `-O 1 --anf-variant 8` leaves in
  place, and every `Eletapp` stores `young_idx`
  and pushes and pops its roots through two checks on `st` and two on
  `roots[]`. `vs_hard` allocates about 33× OCaml's minor words (52
  collections of the `2^20`-word nursery against 1.62M `minor_words`),
  with 13% of its samples in `anf_apply2` and most of the rest in the
  `y_known` / `y_wrapper` wrappers; that the extra words are the
  wrappers' closures is an inference, not measured.
- **Stack.** Joins and loops take no stack, but `rec_clos`, `rec_clos2`
  and `asm` recurse directly over 50k–100k-element lists (`List.app`,
  `String.append`) and overflow the default 8 MB stack, where `ocamlopt`
  overflows on `rec_clos2` only.
- **Build cost.** Tapping all 13 programs takes 19 s; `anf-lower` takes
  5 s and 156 MB on `color`.

**M3. Stdlib mappings (`Z`, `nat`, `ascii`, `string`) and `Compile.compile`.**
Map `ascii` to immediate `w` tags, `string` to packed arena byte blocks,
and `Z` / `nat` to 31-bit tagged immediates with arena bigint fallback,
held by a `SelfTest.v` differential suite against `vm_compute` (including
values across `2^30`, `2^31` and `2^64`, as `CraneSelfTest.v`
does). Compile `read_text`, [Compile.compile], [Compile.compile_promoted]
and [Compile.compile_allocated] to a Fil-C binary via `nanofil-backend`.
Gate: byte-identical assembly on all 376 C corpus units and 38 IR
fixtures, and runtime on `rx.ir` within 2× of `ocamlopt` (or the gap
profiled to instruction level).

*Equivalence done; speed at 3.2–4.0× OCaml, missing the 2× target*
([anf/backend/](../anf/backend/), [anf/lower/](../anf/lower/); on-demand
check `nix build -L .#checks.x86_64-linux.nanofil-anf-backend`).
[Prims.v](../anf/lower/Prims.v) and [anf_prims.c](../anf/lower/anf_prims.c)
map `nat`, `positive`, `N` and `Z` to 31-bit immediates or bigint
blocks, `ascii` to its byte code, and `string` to packed byte blocks
(with zero-copy slices past 64 bytes so byte-by-byte matching does not
copy, and inline two-word `String.eqb`), plus the backend's own string
helpers (`Maps.string_hash`, `Order.atom_compare`,
`IrText.string_of_rev`), held by `selftest` across `2^30`, `2^31`,
`2^32` and `2^64` (all 14 lower-gate programs pass, 0 differing).

Five optimization rounds in `AnfLower.v` and `Regs.v` brought the ratio
from `10–13×` to `4.1–4.6×`, `3.6–4.3×`, `3.2–4.0×`, `3.0–3.7×`, and
then **`2.9–3.7×`**:

- **Simplification, closure resolution, and register state.** `AnfLower.v`
  simplifies 4-deep constructor/projection wrappers so curried calls
  collapse to one direct call, resolves single-target closure/environment
  tag fields to direct calls (leaving 816 table calls of 3,039 through
  `anf_fnsN` pointer tables), and threads
  `(arena, st, young_idx, root_sp, nursery_end)` as parameters so
  inter-function calls never touch `st`.
- **Cheaper inter-function calls (`4a2ef2a`).** Lowered functions return
  their value and `young_idx` in two registers (`tuple([l, l])`, `%rdx`
  and `%rcx`; C entries still return one word), scale even-tagged boxed
  words with one shift (`w << 1`) instead of two, build a shadow-root
  frame only when a function actually spills, and request alignment `1`
  on arena checks so no alignment branch is emitted. On the backend side,
  `Regs.v` gives `local` functions a private direct-call entry with two
  more register argument words, omits the Pizderson frame in leaf
  functions that make no calls, writes the catching origin once in the
  prologue, and skips zeroing `lowers[]` slots overwritten by incoming
  parameters.
- **Short-circuit booleans (`5aeb3f5`).** `AnfLower.v` inlines `orb`,
  `andb` and their kin and sinks the recursive call into the arm that
  needs it, so `existsb` and `forallb` stop at the first deciding
  element and compile to loops as in OCaml; a 521-block PCRE2 function
  went from `7.1 s` to **`2.7 s`** in `compile-allocated` (`ocamlopt`:
  `0.57 s`).
- **One frame pointer for the state and the roots' top.** A lowered
  function takes `(arena, rp, young_idx, nursery_end)`, where `rp`
  points at the top of the shadow roots and its own frame starts. It
  used to take `st` and `root_sp` and build its frame's pointer from
  them at its entry, so `st` and that pointer held two callee-saved
  registers and `root_sp` a third value. The slow path of the nursery
  test and the primitives that allocate find the state with
  `zgetlower(rp)` (the state and its roots are one mapping), take the
  young index from the word past the caller's spilled values and leave
  the new one there. `struct anf_state` and the C entries
  (`anf_main`, `anf_applyN`) are unchanged. In five interleaved runs
  pinned to one core of swa (median), `rx.ir` went from `0.64 / 0.83 s`
  to **`0.61 / 0.77 s`** (`ocamlopt`: `0.21 / 0.27 s`) and today's
  5.5 MB `lvm.ir` from `8.9 / 6.7 s` to **`8.3 / 6.3 s`** (`2.2 / 1.9 s`),
  **4–7%** faster. The assembly is 8% shorter, and `lvm.ir` needs
  **7.5 MiB** of stack instead of 9.7 MiB.
- **Flights share their parameters' lowers.** `Regs.v`
  ([share_param_lowers]) lets a flight off a pointer parameter, such as
  every address in the arena, read its lower from the parameter's
  `lowers[]` root instead of copying it to a root of its own, when no
  other temporary shares that root; a parameter is written only at the
  entry. Two thirds of the copies go, and the same runs take
  **`0.59 / 0.75 s`** on `rx.ir` and **`8.1 / 6.1 s`** on `lvm.ir`
  (2–4% faster), and **19.5 s** instead of 20.0 s on the 2.7 MB IR of
  Emacs's `byte-opt.el`.

Results:

- **Equivalence gate.** Across all 53 IR fixtures (`tests/filc` and
  `rocq/backend/tests`) × `compile`, `compile-promoted` and
  `compile-allocated`, **0 of 159 runs differ** in stdout, stderr or
  exit status from `ocamlopt`, both with the default nursery and with a
  4,096-word nursery under `FUGC_SCRIBBLE=1 FUGC_VERIFY=1`.
- **Speed and memory** (best of 15 interleaved runs on `rx.ir`, median
  of 2 interleaved runs on the 4,433,538 B packaged `lvm.ir`, identical
  assembly emitted):

| Input | Command | Arena | `ocamlopt` | Ratio | RSS |
|---|---|---:|---:|---:|---:|
| `rx.ir` (367 KB) | `compile` | **0.75 s** | 0.23 s | **3.3×** | 89 / 57 MB |
| `rx.ir` (367 KB) | `compile-allocated` | **0.95 s** | 0.29 s | **3.3×** | 89 / 57 MB |
| `lvm.ir` (4.4 MB) | `compile` | **13.7 s** | 3.4 s | **4.0×** | 422 / 279 MB |
| `lvm.ir` (4.4 MB) | `compile-allocated` | **8.3 s** | 2.6 s | **3.2×** | 422 / 279 MB |

  Before M3's optimizations the four runs took `2.2 s`, `2.9 s`, `43.8 s`
  and `26.8 s` (`10–13×`), and `0.90 s`, `1.22 s`, `15.4 s` and `11.0 s`
  (`4.1–4.6×`) as first pushed (`3a14460`).
- **Build cost.** Tapping takes 2 min (21.6 MB of λANF); `anf-lower`
  takes 38 s and 1.1 GB (18,487 hoisted functions → 3,089 IR functions,
  64 MB of IR); `nanofil-backend compile-allocated` takes ~5 min and
  1.4 GB, dominated by quadratic validator lookups on functions of up to
  66,000 temporaries.
- **Where the 3.3× gap is, and what was rejected.** On `rx.ir`, **86%**
  of samples are in the lowered functions, **4%** in string primitives,
  and **1.5%** in the collector. Inside the lowered code, **calls,
  prologues and epilogues take ~23%** (stack check, up to 5 callee-saved
  registers, Pizderson frame on non-leaf functions, and stack arguments
  once `arena` and `st` consume four fast-call GPRs), **register spills
  12%** (five arena-state temporaries stay live across every function
  and compete for the seven allocatable GPR homes), **bounds checks
  11%**, and **arena address arithmetic 9%**. Blindly inlining functions
  of ≤10 nodes with join points gained only 5% on `rx.ir` while growing
  the IR by 37% and slowing `rec_clos2` by 1.8× (wider recursive
  frames), so it is not landed.
- **Frame slots, `existsb`, and remaining `app` / `merge_steps` stack depth.**
  Keeping frame slots in `Regs.v` only for temporaries a function
  actually spills (`d2784c6`,
  [frame block](https://github.com/mbrock/filnix/blob/main/blocks/2026/11/b-2026-11-11-anf-frames.xml))
  cut the mean frame from **483 to 159 bytes** (largest **84 KB → 512 B**,
  `Order.v`'s `merge_steps` **544 → 208 B**) and lowered `lvm.ir`'s peak
  stack from **15.0 to 12.1 MiB**; short-circuiting `orb`/`andb`
  (`5aeb3f5`,
  [orb block](https://github.com/mbrock/filnix/blob/main/blocks/2026/11/b-2026-11-11-anf-orb.xml))
  turned `existsb` (previously 43,831 of 43,841 deepest frames) into a
  loop and brought `lvm.ir` down to **9.9 MiB**. At maximum depth on
  `lvm.ir`, **44,101 of 44,111 frames** now belong to `app` (208 bytes
  each), which conses after its recursive call in both builds just as
  `merge_steps` does.

**M4. In-process `libnanofil` and three-stage self-hosting.**

Link the arena-compiled Gallina backend as a pure Fil-C shared library
(`libnanofil.so`) so programs can compile IR and regex bytecode
in-process without spawning `nanofil-backend`.

The remaining bootstrap must show that the compiler can rebuild itself.
Stage 1 is the OCaml build. It compiles the λANF of the backend and
lowerer to stage 2, a Fil-C executable. Stage 2 then compiles the same
input to stage 3 assembly. The gate requires byte-identical stage-2 and
stage-3 assembly, plus all 39 hook patterns passing under
`FUGC_SCRIBBLE=1` and `FUGC_VERIFY=1` with recorded cold-miss latency.

*The in-process library is built; the three-stage bootstrap remains open.*
The implementation is in [anf/lib/](../anf/lib/) and
[anf/rx/](../anf/rx/). Its on-demand check is
`nix build -L .#checks.x86_64-linux.nanofil-anf-lib`.

- **The library compiles and loads code without a child process.**
  The interface in §6 provides five IR commands: `compile`,
  `compile-promoted`, `compile-allocated`, `object-allocated`, and
  `shared-allocated`. The last assembles and links directly in Gallina
  through [Encode.v](../rocq/backend/Encode.v) and
  [Elf.v](../rocq/backend/Elf.v). The assembler matches GNU `as`
  **byte-for-byte on 228 compiles**.

  The loader uses `memfd_create` and `dlopen`, with no disk files.
  Because Fil-C's `dlclose` leaves loaded objects mapped, `nanofil_load`
  keeps a content-keyed cache (`ded56a6`, 64-bit hash + byte comparison
  against a page-sharing read-only mapping of the anonymous file) and
  returns an already-loaded object's handle when given identical bytes,
  even after `dlclose`. Each *new* image gets a unique spelling of its
  `/proc/self/fd` path (`/.` and `//`) so reused descriptor numbers
  never make `dlopen` alias two distinct images.

  The gate matches the reference on **all 795 IR compiles** and
  **all 57 regex compiles** (53 IR fixtures × 5 commands × 3 rounds, and
  19 regex files × 3 rounds), running on a **512 KB** process stack.
  Both the default and 4,096-word nurseries pass under
  `FUGC_SCRIBBLE=1` and `FUGC_VERIFY=1`, and all 28 loadable shared objects
  load.

  Two planted bugs show that the gate detects broken state reuse.
  Rewinding to word 1 instead of the saved mark fails with the small
  nursery. Opening every image as plain `/proc/self/fd/N` fails the load
  gate by returning an earlier image's handle.

  On the 367 KB `rx.ir` input, `libnanofil` takes **`0.93 s`** for
  `compile`, **`1.24 s`** for `compile-allocated` and **`1.45 s`** for
  `shared-allocated` (producing a 144 KB `.so`).

- **PCRE2 compiles patterns in-process.**
  [Rx.v](../anf/rx/Rx.v) ports
  [rx.pl](https://github.com/mbrock/filnix/blob/main/experiments/regex-nanofil/rx.pl) to Gallina and emits
  identical bytes on **2,525 files**. Across 1,362 PCRE2 test functions
  of ≤128 blocks, a fresh-process compile takes an **18 ms median** and
  at most 150 ms.

  Linked into PCRE2 with `PCRE2_RX_NANOFIL` (even on a **512 KB** process
  stack), the library compiles 39 of `hook.c`'s 41 patterns, and all 39
  agree with the interpreter. Compilation takes **1,488 ms total** across
  the 39 patterns (`10–141 ms` each), versus 12 s with a cold `rxc`
  cache, and passes `pcre2test -jit` on `testinput1` and `testinput2`
  under `FUGC_SCRIBBLE=1` and `FUGC_VERIFY=1`.

- **`makecontext` fibers isolate host thread stacks; compile time sets the 620-block cap.**
  Under Fil-C, a thread's stack is fixed when the process starts
  (`zthread_create2` ignores `pthread_attr_setstacksize`, using
  `ulimit -s` or 2 MB when unlimited). Since `7f7251d` and `f7b6769`,
  `libnanofil` runs each compile on a `makecontext` fiber of **`64 MB +
  16 B` per input byte** (`ANF_FIBER_MB` overrides it). Fil-C's
  `makecontext` reads only `uc_stack.ss_size`, allocates and demand-pages
  the fiber stack itself, enforces that fiber's stack limit, and lets
  FUGC scan it, so the size costs virtual address space and zero time
  (2, 64 and 256 MB fibers compile PCRE2's tests at identical speed, and
  a 512 KB host stack compiles both `rx.ir` and 412-block patterns).
  `nanofil_compile_regex` now caps patterns at **620 blocks** to bound
  compile time rather than stack: every PCRE2 function up to 609 blocks
  compiles in under **5 s** (`521` blocks takes `3.1 s`, down from `9 s`
  before `5aeb3f5`), while `830–1,029`-block patterns take `6–13 s`
  (down from `37 s`, dominated by the validator) and stay on PCRE2's
  interpreter. Fil-C's `dlclose` still does not unload shared objects,
  so each *distinct* compiled pattern image (13–140 KB) stays mapped
  until exit; recompiling the same pattern hits `nanofil_load`'s content
  cache (0 new executable regions across 20 recompiles in the PCRE2
  hook, against 20 before `ded56a6`), though the compile itself still
  runs each time.

**M5. `never_panics`, Campaign 5 check erasure, and λANF simulation.**
Prove `arena_bounds` + `live` preservation in [Logic.v](../rocq/theories/logic/Logic.v)
to establish [never_panics] for lowered modules ([Logic.heap_never_panics]),
discharge the arena `check`s through Campaign 5's certificate gate so
`Eproj` and `Econstr` emit single `movl` instructions with
[valid_no_unchecked] intact, and prove forward simulation from
`LambdaANF.eval` to [Semantics.v](../rocq/theories/core/Semantics.v)'s
[step_rel].

## Decisions wanted

Each has a recommendation so M0 can start without waiting.

1. **Where to tap MetaRocq / CertiRocq.** Recommended: tap
   post-closure-conversion λANF under `--anf-variant 8` (reusing
   CertiRocq's erasure, uncurrying, lambda-lifting and closure
   conversion while skipping `inline_shrink_loop`, since CFG join
   recovery handles `f_case_*` continuations in linear time), rather than
   writing uncurrying and closure conversion again from `λ□`.
2. **Grammar stability in M0–M4.** Recommended: change nothing in
   `ir.pl` or `Syntax.v` through M4. Use existing `check`s with M7
   adjacency reuse, `goto(poll(L))` for intra-function tail loops, and
   ordinary `call` for cross-function calls; revisit Campaign 5 check
   discharge and any `tail_call` terminator only with M0 and M3 profiles
   in hand.
3. **One Fil-C capability for the arena, no runtime escape hatch.**
   Recommended: allocate the arena through `zsys_mmap` (`p` capability
   with `FILC_OBJECT_FLAG_MMAP`) rather than adding any unchecked raw
   pointer mode to the runtime, so GIMSO and [valid_no_unchecked] hold
   unconditionally from M0 onward.
