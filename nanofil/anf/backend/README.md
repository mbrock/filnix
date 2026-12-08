# The Gallina backend through λANF (`nanofil/anf/backend/`)

Milestone M3 of [lambda-anf.md](../../docs/lambda-anf.md): the reader
of IR text and the three compilers of [rocq/backend](../../rocq/backend)
(`compile`, `compile_promoted`, `compile_allocated`), the same Gallina
that `nanofil-backend` is extracted from, compiled by CertiRocq to λANF,
lowered by [AnfLower.v](../lower/AnfLower.v) and compiled by
`nanofil-backend compile-allocated` into a Fil-C program over the arena
of [nanofil/anf](../).

## Files

- `Drive.v`: what the OCaml driver's `compile`, `compile-promoted` and
  `compile-allocated FILE.ir` do, in Gallina: `run` reads the text,
  compiles it and gives the assembly as a stream of chunks of 64 lines,
  each computed when the one before it is printed, then the exit status
  and its reason (0; 1 for a module that is refused or text that is not
  read; 3 for one outside the compiler).
- `Tap.v`: registers the backend's own string functions
  (`Maps.string_hash`, `Order.atom_compare`, `IrText.string_of_rev`, ...)
  as primitives, besides those of [../lower/Prims.v](../lower/Prims.v),
  and taps `run`'s λANF.
- `driver.c`: reads FILE.ir in pieces of 1 MB, applies `run` to the
  command and the pieces, writes each chunk and exits as
  `nanofil-backend` does.
- `run.sh`: the gate. On every IR fixture (`tests/filc` and
  `rocq/backend/tests`), for each of the three commands, the program
  must print what `nanofil-backend` prints, say the same on stderr and
  exit with its status, with the default nursery and with a 4096-word
  one under `FUGC_SCRIBBLE=1 FUGC_VERIFY=1`. `ANF_BENCH="rx.ir lvm.ir"`
  also times both builds on those files.

## Running the gate

As a Nix check, only when asked: it builds CertiRocq, and compiling the
lowered backend takes about 5 minutes and 1.4 GB (the whole check, 9
minutes on an orb).

```sh
nix build -L .#checks.x86_64-linux.nanofil-anf-backend
```

Or by hand, from the repository's root, as for [../lower](../lower/README.md):

```sh
nix build -o /tmp/filcc .#filcc-staging
nix-shell nanofil/anf/lower/shell.nix --run \
  'python3 nanofil/tests/watch.py --label anf-backend --timeout 5400 -- nanofil/anf/backend/run.sh'
```

On an orb, tapping takes 2 minutes (21.6 MB of λANF), `anf-lower` 38 s
and 1.1 GB (18,487 hoisted functions into 3,089 IR functions, 64 MB of
IR), and `nanofil-backend compile-allocated` about 5 minutes and 1.4 GB,
most of it in the validator, whose lookups grow with the square of a
function's temporaries (the largest has 66,000).

## Results

All 162 runs (54 fixtures, three commands) print what `nanofil-backend`
prints, with both nurseries. The table gives the times on the two large
inputs of [lambda-anf.md](../../docs/lambda-anf.md), the median of five
interleaved runs pinned to one core of a Ryzen 9 7950X3D (swa). Here
lvm.ir is Lua 5.4.7's lvm.c through today's `nanofil cc-ir`, 5.5 MB.
Both builds print the same assembly.

| input | command | arena | ocamlopt | ratio |
| --- | --- | ---: | ---: | ---: |
| rx.ir (367 KB) | compile | 0.59 s | 0.21 s | 2.9× |
| rx.ir | compile-allocated | 0.75 s | 0.26 s | 2.9× |
| lvm.ir (5.5 MB) | compile | 8.1 s | 2.2 s | 3.7× |
| lvm.ir | compile-allocated | 6.1 s | 1.9 s | 3.1× |

Before the frame pointer `rp` replaced the state and the roots' top
and the flights shared their parameters' lowers (below), the arena
build took 0.64 s, 0.83 s, 8.9 s and 6.7 s in the same runs. On the
2.7 MB IR that the Emacs comphack emitter writes for `byte-opt.el`
it takes 19.5 s for either command, against 4.8 and 5.1 s in the
OCaml build. On an orb, with the 4.4 MB lvm.ir of the time, it took
0.75 s, 0.95 s, 13.7 s and 8.3 s, and times vary by about 10% from run
to run. The arena peaks at
89 MB on rx.ir and 422 MB on lvm.ir, against 57 MB and 279 MB. Without
the simplification, the tables, the calling convention and the closure
facts of `AnfLower.v`, the same runs took 2.2 s, 2.9 s, 43.8 s and
26.8 s. M3 as first pushed (3a14460) took 0.90 s, 1.22 s, 15.4 s and
11.0 s in the same runs. Since then, calls between lowered functions
have become cheaper:

- `AnfLower.v` returns a lowered function's value and the young index
  in two registers instead of one packed word. It finds a block from its
  word with one shift instead of two, and it builds the frame of shadow
  roots only in a function that spills to it. Its arena checks ask for
  alignment 1, so the backend emits no alignment test.
- `Regs.v` gives each local function a private entry for the module's
  direct calls, which takes two more words in registers. A function that
  calls nothing links no Fil-C frame. The entry stores the catching
  origin once, where every call used to store it, and it does not zero
  the roots that the incoming arguments fill. A frame holds slots only
  for what the function spills, so the mean frame is 159 bytes instead
  of 483.
- `AnfLower.v` inlines `orb`, `andb` and the like, so `existsb` and
  `forallb` stop at the first element that decides them, as in OCaml.
  Before, they walked every list to its end. A PCRE2 function of 521
  blocks went from 7.1 s to 2.7 s in compile-allocated, against
  0.57 s in the OCaml build.
- A lowered function takes one pointer, `rp`, to the top of the
  shadow roots, where it used to take the state and the roots' top as
  an index and make its frame's pointer from them at its entry. That
  frees a callee-saved register and an argument word in every function
  and call. The runtime finds the state as the start of `rp`'s mapping.
  The backend runs 4–7% faster, its assembly is 8% shorter, and lvm.ir
  needs 7.5 MiB of stack instead of 9.7 MiB.
- `Regs.v` lets a flight off a pointer parameter, such as every
  address in the arena, read its lower from the parameter's root
  instead of copying it into a root of its own, when no other
  temporary shares the parameter's root. A parameter is written only
  at the entry, so that root holds its lower for the whole function.
  Two thirds of the copies go (100,815 to 34,486 in the backend's
  assembly), and the backend runs 2–4% faster.

Both builds need a stack that grows with the input, and run.sh gives
them 1 GB. On lvm.ir the arena build needs 9.9 MiB. It needed 15.0 MiB
with the frames of 4a2ef2a, and 12.1 MiB while `existsb` still walked
whole lists ([../lower](../lower/README.md) explains why it did). At
the deepest point, 44,101 of its 44,111 frames now belong to the body
of `app`, at 208 bytes a frame. `app` and Order.v's `merge_steps`
cons after their recursive calls in both builds.

Where the rest goes, on rx.ir: 86% of the time is in the lowered
functions, 4% in the string primitives, 1.5% in the collector. The
hottest functions are small and called very often (the atom case of
`term_eqb`, `Z_as_OT.compare`, `ZMap`'s `bal`, `find` and `create`,
`gt_le_dec`).

Calls, prologues and epilogues take about 23% of all the time. A call
still pays for the stack check, up to five callee-saved registers and
the Fil-C frame. It also passes the arguments after the young index
and the nursery's end on the stack, because the arena and `rp` take
the four argument registers of the fast convention. Bounds checks take
another 11% and arena address arithmetic 9%. Of the samples in lowered
code on rx.ir, spills and reloads of values take 10%, saving and
restoring callee-saved registers 4%, and reads and copies of pointer
bounds in frame slots 3.4%. Moves between registers take 13% of the
samples but little of the time: a call's two results arrive in
`%rdx` and `%rcx` and are narrowed from `l` to `w`, and removing those
copies altogether, by returning `w` words, made the backend only 0–2%
faster. Inlining every function of
ten nodes or fewer, with join points for the rest of the caller, made
rx.ir only 5% faster, made the IR 37% bigger and the frames of deep
recursions bigger (the rec_clos2 program of [../lower](../lower/README.md)
took 1.8 times as long), so
`AnfLower.v` does not do it.
