# Filnix - Nix Packaging for Fil-C

## What is Fil-C?

**Fil-C** is a memory-safe implementation of C and C++ created by Filip Pizlo. It achieves complete memory safety while remaining **fanatically compatible** with existing C/C++ code. The key principle: **GIMSO (Garbage In, Memory Safety Out)** — even adversarial or buggy C code cannot escape Fil-C's safety guarantees.

### Key Facts

- **Based on**: LLVM/Clang 20.1.8 (supports C17, C++20)
- **No escape hatches**: No `unsafe` keyword — memory safety cannot be bypassed
- **Production-ready**: Successfully runs OpenSSL, CPython, OpenSSH, curl, SQLite, Emacs, and 100+ other programs
- **Platform**: Linux/X86_64 only
- **Performance**: 1.5x - 4x overhead vs unsafe C
- **Upstream**: https://github.com/pizlonator/fil-c

### How Fil-C Works

Fil-C has three main components:

1. **FilPizlonator LLVM Pass**: Instruments all LLVM IR to track capabilities alongside pointers

   - Every pointer becomes (value, capability) pair
   - Bounds checks inserted before every memory access
   - All pointers tracked for garbage collection

2. **InvisiCap Runtime**: Novel pointer representation using "invisible capabilities"

   - Pointers in registers: stored as two values (address + capability)
   - Pointers in memory: address in primary space, capability in shadow space
   - Capability contains bounds (lower/upper) and type information
   - Use-after-free prevented: freed objects have `upper = lower`, causing all accesses to trap

3. **FUGC Garbage Collector**: Built on libpas allocator infrastructure
   - **libpas**: Phil's Awesome System - configurable memory allocator from WebKit
   - fil-c extends libpas with new "verse_heap" configuration for GC
   - Concurrent, parallel marking with no stop-the-world pauses
   - Keeps freed objects alive until all references die
   - Guarantees use-after-free detection
   - Optional `free()` — can rely purely on GC

### Memory Safety Guarantees

Fil-C prevents:

- **Use-after-free**: Freed objects trapped until GC collects
- **Out-of-bounds access**: All accesses checked against capability bounds
- **Type confusion**: Type information tracked in capabilities
- **Pointer races**: Atomic operations on capabilities
- **Syscall violations**: Runtime wrappers validate all syscalls

## This Repository (mbrock/filnix)

This Nix flake packages the Fil-C compiler toolchain for reproducible, hermetic builds.

### Continuous Integration Delivery

This is an experimental project: keep agents working, not waiting.

- `main` is the integration branch. Commit and push verified, scoped work to it yourself with `scripts/ship` as soon as it is coherent; there is no lander, receipt, hold or queue. Push small commits often rather than batching up a long branch.
- `scripts/ship` rebases onto `origin/main` and pushes; if main moved meanwhile it rebases and pushes again. Resolve a rebase conflict preserving both sides' intent, then run it again.
- Before pushing, run the checks for what you changed (the relevant unit tests, a targeted `nix build`, a screenshot for UI). Do not run the whole suite for every change and do not wait on CI before continuing.
- After the push, CI runs the nanofil smoke check, narrowly triggered proof/backend/docs checks, the site publisher and the foundation cache check. Full compiler matrices, browser sweeps and distribution tests run twice daily or on demand. Rocq and Gate stay on push. The glibc proof check (`nanofil-glibc`) is paused and runs only when someone starts its workflow by hand. None blocks a push. If a run your commit triggered goes red, fix forward on main; if you notice someone else's red run, tell them or fix it.
- The one pre-push gate is the toolchain cache: `scripts/ship` and the pre-push hook require the outputs in `scripts/ship-outputs.txt` (filcc, filcc-staging, baseline, site-swipl) in Cachix + cache.nixos.org before main moves, because otherwise every orb and CI job compiles LLVM. Pushes touching only `nanofil/` (except `nanofil/web/play/swipl.nix`), `docs/`, `pages/`, `.github/` or Markdown skip it. A toolchain, port or nixpkgs change that misses the cache is published from swa (`scripts/ship` there, or `scripts/ship --publish-only --rev REV` for a pushed branch); an orb cannot publish, so push such work as a branch and ask mbrock or a thread on runner swa.
- Keep commits limited to your own work. No force-pushing main, no `--no-verify`, and no deployments or releases unless asked.
- Releases (`scripts/release`, which tags `origin/main` and triggers `.github/workflows/release.yml`) publish to GitHub and ghcr.io; cut one only when the user asks. Wider distributions in `scripts/ci-outputs.txt` and ports are campaign work; follow `docs/port-campaign-operations.md`.

### Relationship to Upstream

**Upstream fil-c** (pizlonator/fil-c):

- Development repository for Fil-C compiler
- Shell-script-based build system (`build_all.sh`, etc.)
- Monolithic: includes compiler + 100+ ported programs

**This repository** (mbrock/filnix):

- Nix packaging of fil-c compiler and runtime
- Transforms shell scripts into Nix derivations
- Modular: separates compiler from applications
- Reproducible, cacheable builds
- Integration with Nix ecosystem

### Ported Software

The `ports/` directory contains patches from upstream fil-c for building software with memory safety:

- **ports/patches.nix**: Maps package names to versions and patches
- **ports/patch/\*.patch**: Individual patches for each ported package
- **ports.nix**: Nix expressions that apply these patches to nixpkgs packages

The porting workflow extracts patches from upstream fil-c's vendored sources and applies them to standard nixpkgs packages, enabling memory-safe builds without vendoring source code.

### What This Packages

From the upstream fil-c repository, we package:

1. **Modified LLVM/Clang** with FilPizlonator pass
2. **Runtime libraries**: libpas, FUGC, Fil-C runtime
3. **Standard libraries**: libc++, musl (or glibc)
4. **System headers** and build infrastructure

### Build Structure

The upstream fil-c build process has these stages:

1. Configure LLVM with CMake
2. Build Clang with FilPizlonator instrumentation pass
3. Build OS includes (Linux headers)
4. Build libc (musl or glibc) with memory safety
5. Build Fil-C runtime and FUGC
6. Build libcxx (C++ standard library)

This flake replicates these stages as Nix derivations.

### The stream

- News goes in a block, not at the end of a long document: a bug found, a proof closed, a measurement, a question for mbrock. `scripts/block new KIND SLUG` writes one under `blocks/`, `scripts/block check` checks it, and `blocks/README.md` has the format. Documents say what is true now; update them in place.

### Writing for the site

filnix.org (pages/, docs/, nanofil/docs/, blocks/, the text in packages/site/, and the module headers of `.v`, `.pl` and `.nix` files drawn as pages) is written the way fil-c.org is: an engineer explaining the project to another engineer.

- Use complete subject–verb–object sentences. No verbless slogan fragments ("Every pointer checked. A whole system in Nix."), no inversions ("Beside the distribution it builds..."), no vague taglines ("Read the code as structure").
- For narrative structure and cutting infodumps on site pages, follow `pages/WRITING.md` (open with the problem, keep one story, motivate before naming mechanisms, leave exhaustive detail in READMEs, and state tradeoffs plainly).
- An index or overview page starts by saying plainly what the thing is ("What is Filnix?"), then lists its parts under ordinary headings with ordinary links. No hero headlines, eyebrow labels, call-to-action buttons or arrows.
- A code module's header (`(** ... *)` in Rocq, `/* ... */` in Prolog, `# ...` in Nix) is the lede of its page on the site. Start with complete sentences saying what problem the file solves, and put lemma, field or predicate descriptions on the definitions themselves rather than stuffing parenthetical citations (`(os_wi_store)`, `(os_wi_stable)`, `(errno_own, errno_any)`) into long paragraphs.
- In Rocq `.v` files (`nanofil/rocq/glibc/zsys/OsBlocks.v`, `nanofil/rocq/theories/logic/ContractFrame.v`, and `nanofil/rocq/glibc/zsys/OsWorld.v` are the exemplars), write preludes, section introductions, and per-item `(** ... *)` comments as literate prose that can be read out loud: complete subject–verb–object sentences, outside-in motivation before naming internal symbols, a 2–3 sentence orientation paragraph after every `(** ## Section *)` heading, `[[concept]]` links where separation-logic or Fil-C ideas are introduced, and no Markdown `*italics*` or pipe tables inside `.v` comments.
- State only what the repository shows. Say "being proved" or "a design" when that is the state, and put numbers in the build (`data-count`, history.py) rather than in prose.
- Web prose, headings, labels and drawn terms use Public Sans; code uses DM Mono. PDFs keep Equity for prose. Do not add other fonts.
- The course (`pages/course/`) is the one exception to the rules about hero headlines and fonts. Its pages open with a large question over a drawing, on yellow, and set prose in STIX Two Text and headings in Old Standard TT (`pages/course/course.css`). Terms, code and the rules about sentences are the same as everywhere else. Drawn declarations and concept links in a course page are filled in by `packages/site/excerpts.py`, so name them instead of copying code, and link a source for every claim about recent events.
- After writing or editing a page, document, block or module, run `scripts/prose-check FILE...` (`-v --all-comments --max-passages 64` for `.v` files) to get a Jev readability and slop check on every passage.

### Compiler and Runtime Review

- A change to the Fil-C toolchain itself needs an Oracle review before it lands. That covers the compiler and its instrumentation, capability tracking, the GC, and the runtime or user glibc as built for nixpkgs. Develop the proposed approach, then give Oracle the relevant code and invariants and ask about soundness and alternatives, leaving room for independent analysis.
- Resolve review findings and run targeted regressions before updating the toolchain pin. Passing package tests alone does not establish memory safety. This review requirement does not apply to ordinary package-local build fixes.
- Modeling and proof work, such as the nanofil semantics, Rocq rules and contracts, and proofs over captured IR, does not need this review. For that work Fable (anthropic/claude-fable-5-2) is a recommended oracle for checking a new rule or contract, and sometimes a good model to run a hard proof. Asking it is a judgment call, not a gate.

### Nanofil checks

- Long checks print timestamped progress through `nanofil/tests/watch.py`, which also kills a step that hangs. Keep that, and keep logs.
- A check that has become slow is worth fixing (split, cache, or fix the algorithm), but slowness is not a reason to block anyone: CI runs smoke on push and the full compiler suite twice daily or on demand. `nanofil-rocq-full` (the mutation campaign) remains opt-in, via `workflow_dispatch` on the Nanofil Rocq workflow or `nix build .#checks.x86_64-linux.nanofil-rocq-full`.

### NixOS and finix: the whole system is the product

- The unit is a whole system whose `pkgs` is pkgsFilc (`nixosModules.default`, `finixModules.default`, one core in `lib/filc-system.nix`). Services are Fil-C because modules pick `pkgs.X`, not because filnix names them.
- Exceptions are the only knob. Each is a whole native package, written as a Nix value (`filc.native = native: { inherit (native) x; }`), never a string list. The built-in ones are data with a reason in `lib/native-exceptions.nix`, and the docs table is generated from it.
- No per-service or per-tool switches. If a service needs a Fil-C fix, put it in its port.
- Prove the negative: tests and machines pass when every native process is an allowed exception (`filc-ps`), not when a hand-listed set is Fil-C.
- Anything a user downloads or boots is a flake output that the campaign builds and caches. CI only substitutes it and smoke-tests it. Images ship their pinned flake and the binary cache.
- Keep the module small and readable; one Fil-C daemon on a stock NixOS is a docs recipe, not module support.

### Key Files in This Repo

- **flake.nix**: Main Nix flake exposing fil-c packages
- **ports.nix**: Main ports definition file - list of packages ported to Fil-C
- **pyports.nix**: Python packages ported to Fil-C
- **ports/**: Port infrastructure
  - **default.nix**: DSL for configuring package builds and overlay machinery
  - **overlay.nix**: Converts ports.nix to a nixpkgs overlay
  - **patch/**: Patches extracted from upstream fil-c for each ported package
- **scripts/query-package.nix**: Introspection tool for nixpkgs packages
- **scripts/query-package.sh**: Shell wrapper for package queries
- **emacs/emacs.nix**: Emacs configuration bundle for Fil-C development

## Package Introspection

The repository includes tooling to query comprehensive package metadata from nixpkgs:

### Query a Package

```bash
# Via shell script (uses flake's pinned nixpkgs)
./scripts/query-package.sh nethack
```

### What It Returns

The query tool extracts complete build metadata:

- **functionArgs**: Required/optional parameters from package definition
- **buildInputs**: Native, build, and propagated inputs (with type: derivation/setup-hook)
- **buildConfig**: configureFlags, makeFlags, cmakeFlags, mesonFlags, patches
- **buildFlags**: outputs, doCheck, parallelization, hardening settings
- **nixVars**: NIX_CFLAGS_COMPILE, NIX_HARDENING_ENABLE, etc.
- **derivation**: Actual build structure (builder, args, custom build phases)
- **meta**: description, homepage, license, platforms, maintainers

This is useful for understanding how nixpkgs builds packages and what needs to be adapted for Fil-C.

## Resources

- Upstream repository: https://github.com/pizlonator/fil-c
- Fil-C documentation: See upstream README
- LLVM/Clang docs: https://llvm.org/docs/
- libpas (runtime): From WebKit project, where Filip Pizlo led GC and compiler development
