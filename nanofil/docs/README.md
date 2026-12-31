# nanofil

nanofil is a C compiler written in Gallina, the programming language of
Rocq. It emits x86-64 assembly that links with code built by Fil-C.
When a C function reads `a[i]`, the compiler makes the bounds check an
explicit instruction in its intermediate representation (IR). A proof
in Rocq shows that a module the IR validator accepts can panic on a
bad index but can never perform an unchecked access. An optional
checker gives a [memory safety guarantee for whole x86-64 functions](../rocq/backend/Amd64AuditSafety.v)
that pass its checks. Rocq also proves memory safety for a
[certified assembly file](../rocq/backend/Certified.v#copied_safe) and for
[calls across linked files](formal.md#what-happens-when-a-call-crosses-files)
when the image passes its checks and the loader, runtime and libraries
meet their contracts.

## Start

- [Does nanofil prove GIMSO?](https://filnix.org/gimso/) gives the
  short answer, then shows what happens if a comparison goes missing.
- [Can safe assembly give the wrong answer?](https://filnix.org/assembly-audit/)
  compares a store of the wrong value with a store to the wrong address.
  Rocq runs both versions and shows which edit the checker rejects.
- [Did the compiler read the right byte?](https://filnix.org/read-byte/)
  shows a load that stays in bounds and gets the wrong answer. You
  can also try a forbidden read that gets the answer right.
- [What does it take to store one pointer?](https://filnix.org/checked-access/)
  follows a pointer through a store and a load. You can turn on marking
  and see what the compiler saves across a call to the collector.
- [Why check the same pointer twice?](https://filnix.org/loop-check/)
  shows a loop that writes to one address. You can make the runtime
  revoke write permission between visits to the same instruction.
- [The nanofil compiler in Rocq](gallina-backend.md) shows how to build
  the native compiler and inspect the IR and assembly for a loop.
- [The playground](https://filnix.org/nanofil/play/#sum) compiles the same
  loop in your browser. Select **Rocq assembly** to see how the backend
  assigns registers and emits x86-64 instructions.
- [Using nanofil from a JIT](jit.md) follows a Ruby method into
  `libnanofil`. SJIT hands the library IR and gets back a shared object
  it can load in the running process.
- [Checking native code](sfi.md) explains how a verifier checks that
  memory accesses in generated x86-64 code stay inside an arena.
- [λANF on nanofil IR](lambda-anf.md) traces how we compile Gallina
  programs, including nanofil's own backend.

## Explainers

- [How Fil-C works](filc.md): capabilities, the collector, safepoints
  and the libc sandwich, the memory-safe C nanofil targets.
- [How Iris works](iris.md): from Hoare logic to Iris, how it is built
  in Rocq, and nanofil's machine as an Iris language.
- [How zegarmistrz works](zegarmistrz.md): secret-poison tracking for
  constant-time cryptography, Fil-C's OpenSSL assembly modes, and one
  tainted run as a universal proof.
- [Concepts](concepts/): each term the Prolog, the Rocq and these
  documents share, explained once.

## The formal campaign

- [Who remembers why the load is safe?](lowering.md) follows one
  missing check through register allocation. We explain how we used
  the assembly checker to prove a theorem about the ordinary compiler.
- [How much time does rq save?](https://filnix.org/rq/) compares
  persistent sessions with fresh checks of the same proof edits.
  The [agent trials](https://filnix.org/rq/#agents) include every
  attempt, even the proofs that passed on the first try.
- [The formal campaign](formal.md): checks removed only where a
  machine-checked proof says they cannot fire; the plan, campaign by
  campaign, and what is built.
- [A program logic for never_panics](logic.md): moving the proofs that
  programs never panic to Iris, and how far it has come.
- [Campaign 0: Lua's residual checks](residual.md): which checks remain
  after nanofil's own evidence, measured on Lua.
- [Campaign 1: the core model in Rocq](rocq.md): the model, the
  validator and the machine, the decisions taken and the gates.
- [Campaign 2: the runtime as axioms](runtime-axioms.md): the facts
  about Fil-C's runtime the model takes as given, each with a native test.
- [Campaign 7: trap-obligation census](trap-census.md): what the compiler
  left for the proof to check in GNU Hello.
- [Contracts at the zsys_ boundary](zsys.md): an exploration of
  libpizlo's pizlonated system calls as the boundary instead of libc,
  what Hello reaches through user glibc, how much of user glibc
  nanofil compiles to IR, and Hello running on a glibc whose units it
  reaches are nanofil's.
- [A spike: proofs that link user glibc's IR](glibc-ir.md): two
  programs proved with glibc's own strlen and write in the module, and
  libpizlo's zsys_write as the one contract.
- [Proving GNU Hello over userland glibc](hello-glibc.md): sixteen
  concrete surprises in glibc, Fil-C and our specifications that
  turned up while proving the real C library code.
- [How GNU Hello was proved never to panic](hello-chronicle.md): a
  short history of the campaign from the first idea to the theorem,
  with its phases, decisions, problems, models and tools.
- [Proving glibc at scale](glibc-proofs.md): a diagnosis of the four
  proof styles in `rocq/glibc/` and a design for shared-assertion spec
  testing, field-keyed region lifting, and `--checks=reference` proof linking.
- [Poison and constant time in Rocq](poison.md): zegarmistrz's poison
  rules over checked IR, the double-store sanitizer bug, two-run
  constant-time noninterference, and the AES S-box spikes.

## The compiler

- [The Rocq source](../rocq/) includes the compiler and its proofs.
  Follow [C lowering](../rocq/frontend/CLower.v),
  [optimization](../rocq/opt/Opt.v), [register allocation](../rocq/backend/Regs.v)
  and [assembly generation](../rocq/backend/Compile.v).
- [A guide to the reference compiler](guide.md) follows one C function
  through the [Prolog implementation](../src/) used for comparison tests.
- [The campaign: executable capability semantics](campaign.md): the
  foundation and its priorities; read it before semantic work.
- [Pizlonation](pizlonation.md): the checked stage's contract, its
  proofs, safepoints and pointer effects.
- [The explicit-free lifetime oracle](lifetime.md): the interpreter's
  model of `free`.
- [Fil-C ABI findings](abi-findings.md): the ABI as verified against the
  pinned Fil-C.
- [Undefined behaviour](ub.md): what Fil-C and nanofil do with
  overflow, shifts, aliasing and uninitialized reads.
- [Nonlocal returns](setjmp.md), [floating point](float.md),
  [fixed-register inline asm](asm-fixed.md) and
  [full-width vector access](vector-access.md): their contracts.
- [NFB, a bytecode for nanofil IR](nfb.md): an RFC draft for the IR as
  little-endian words, with one encoding per module; the numbers the
  encoder and decoder of [nfb.pl](../src/nfb.pl) assign.
- [A guide to nanofil's IR and NFB bytecode (Argon)](nfb-guide-argon.md):
  how the IR and its checked stage work, how NFB encodes a module into
  words, and how the Prolog and Gallina sides fit together.
- [The IR and NFB: a guide](nfb-guide-wonder.md): the IR (modules,
  blocks, phis, classes, the unchecked and checked stages) and then
  NFB for a newcomer, with real encoded words from the corpus.
- [The nanofil IR and NFB: a newcomer's guide](nfb-guide-wonderful.md):
  the IR, its checked stage and NFB's words, written by Meta's Muse
  Wonderful (muse-wonder-full-1.0).
- [dterm](dterm.md): how these pages draw Prolog and Rocq, and
  documentation as a relation; its [workbench](../web/workbench/)
  sets the same terms side by side.

### Check evidence

- [M7: reusing access-check evidence](m7.md): one check's proof covering
  later accesses, round by round, with the reviews.
- [Forward facts](forward.md) and [half checks](half.md): the `-O`
  default's evidence, as filcc's forward pass keeps it.
- [Scheduled checks](schedule.md): earlier traps as filcc's scheduler
  makes them; an opt-in prototype.
- [One branch for both bounds](bounds.md): the two bounds tests as one
  comparison.
- [Lowers per root](lowers.md): the GC-root contract of a frame.

## Measurement

- [Package survey](survey.md): how much of filnix's ported C builds with
  nanofil alone, and what stops the rest.
- [Code quality](perf.md): where `-O` spends its instructions, the
  benchmark gate and the plan.
- [Real C corpus](corpus.md) and [Lua 5.4](lua.md): whole programs
  built by nanofil, against filcc.
- [Upstream Fil-C's test suite](filc-tests.md): Fil-C's own tests built
  by nanofil, failures by kind.
- [One arithmetic, three readings](arith.md): constant folding against
  the interpreter and clang.

## Milestones

The milestones that are still partly reference; search M4 for a C
feature.

- [PLAN.md](../PLAN.md): milestones and decisions.
- [M3: pointer class and Fil-C lowering](m3.md),
  [M4: C frontend](m4.md) and
  [M5: analyses and promotion](m5.md).

## Archive

Records of finished or retired work, kept as written. What still holds
has moved into the code and the documents above.

- [Where it stands, October 2026](../../pages/nanofil-status/): what it
  built, how fast its code ran and compiled, then.
- [The frontend's one typed tree](archive/frontend.md): the review,
  design and step-by-step record that made the frontend's four walks one.
- [Toward a shorter, truer nanofil](archive/factorings.md): completed
  refactorings and what each bought.
- [M1: IR, relational interpreter, QBE subset](archive/m1.md),
  [M2: naive x86-64 backend](archive/m2.md) and
  [M6: scalar stack caching](archive/m6.md), retired.
- [Prolog hosts](archive/hosts.md): Trealla and Scryer, measured in
  October 2026.
- [The handoff](archive/handoff.md): the original design notes.
