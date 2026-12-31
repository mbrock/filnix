# We build nanofil’s Gallina backend, extract it to OCaml and compare
# its output with the Prolog compiler. The model and soundness proofs
# supply the libraries the backend uses. The build records the time
# for each module and checks the assumptions of the backend theorems.
# The Iris proofs have a separate build.
#
#   nix build -L .#checks.x86_64-linux.nanofil-backend
#   nix build -L .#checks.x86_64-linux.nanofil-backend-full
#
# The quick check runs the tests in rocq/backend/tests on IR fixtures
# and selected C programs. The full check adds the corpus, with and
# without optimization for several passes. It also checks translation
# units from zlib, GNU Hello and Lua. The lists below give each test’s
# inputs. The history in docs/gallina-backend.md explains the passes.
#
# We compare the assembly printer, calling convention plans, module
# emission and binary IR transport separately. We then compare the
# insertion and optimization of checks, promotion, copy propagation
# and register allocation. The compile tests compare complete output
# and record the inputs the reader refuses. The reader also gets
# adversarial texts split into pieces of one and seven bytes.
#
# The encoder tests compare section bytes, symbols and relocations
# with the objects that two versions of GNU as produce. C drivers run
# against shared objects from both toolchains. The native half check
# test also compiles read-back.ir with combined checks and runs the
# resulting function with a stub thread and failure reporter. The
# website parser reads every sentence of the Rocq backend.
{
  pkgs,
  filcc,
  full ? false,
  # 1 to 4: one part of the full check (fullParts below).
  part ? null,
}:
let
  inherit (pkgs.lib) fileset;
  rocq = import ./rocq-packages.nix { inherit pkgs; };
  backendBuild = import ./backend-build.nix { inherit pkgs; };
  nativeBuildInputs = [
    rocq.rocq-cli
    rocq.stdlib
    pkgs.swi-prolog
    pkgs.python3
  ];
  src = fileset.toSource {
    root = ../.;
    fileset = fileset.unions [
      ../src
      ../bin
      ../tests
      ../rocq/backend/tests
      ../web/rocq/rocq_syntax.pl
      ../web/rocq/tests/parse.sh
      ../web/rocq/tests/reprint.pl
    ];
  };
  quick = "tests/filc/*.ir tests/c/ldouble.c tests/c/prog/address-difference.c tests/c/prog/alias.c tests/c/prog/asm-fixed.c tests/c/prog/constructor.c tests/c/prog/source-bytes.c tests/c/prog/thread-local.c";
  quickAbi = "${quick} tests/c/fstructs.c tests/c/variadic.c tests/c/prog/structs.c tests/c/prog/memcpy-small.c tests/c/prog/weak-symbols.c tests/c/prog/byval.c tests/c/prog/atomic-rmw.c";
  corpus = "tests/filc/*.ir tests/c/*.c tests/c/prog/*.c";
  edge = "rocq/backend/tests/edge/*.ir";
  pizlonate = "rocq/backend/tests/pizlonate/*.ir";
  compile = "${edge} ${pizlonate} rocq/backend/tests/compile/*.ir";
  promote = "rocq/backend/tests/promote/*.ir";
  regs = "rocq/backend/tests/regs/*.ir";
  # zlib, GNU hello and Lua, built through nanofil-cc as their own
  # checks build them, keeping each preprocessed translation unit.
  # None of their flags makes nanofil-cc set NANOFIL_STD or
  # NANOFIL_COMMON, which emit.sh would not know of.
  cc = import ./nanofil-cc.nix { inherit pkgs filcc; };
  packages = ''
    mkdir units zlib hello lua
    export NANOFIL_KEEP_I=$PWD/units
    tar -xf ${pkgs.zlib.src} -C zlib --strip-components=1
    (cd zlib && CC=${filcc}/bin/clang ./configure --static >configure.log &&
      make -j$NIX_BUILD_CORES CC=${cc} libz.a example minigzip >make.log 2>&1) ||
      { tail -50 zlib/make.log; exit 1; }
    tar -xf ${pkgs.hello.src} -C hello --strip-components=1
    (cd hello && CC=${filcc}/bin/clang ./configure --disable-nls >configure.log 2>&1 &&
      make -j$NIX_BUILD_CORES CC=${cc} >make.log 2>&1) ||
      { tail -50 hello/make.log; exit 1; }
    tar -xf ${pkgs.lua5_4.src} -C lua --strip-components=1
    make -C lua/src -j$NIX_BUILD_CORES CC=${cc} SYSLIBS="-Wl,-E -ldl" \
      CFLAGS="-O2 -std=gnu99 -DLUA_USE_LINUX -DLUA_USE_JUMPTABLE=0" all >lua/make.log 2>&1 ||
      { tail -50 lua/make.log; exit 1; }
    unset NANOFIL_KEEP_I
    echo "kept $(ls units | wc -l) translation units of zlib, hello and Lua"
    tests/par.sh rocq/backend/tests/emit.sh units/*.i | tee emit-packages.log
    tests/par.sh rocq/backend/tests/pizlonate.sh units/*.i | tee pizlonate-packages.log
    tests/par.sh rocq/backend/tests/check-reuse.sh units/*.i | tee check-reuse-packages.log
    tests/par.sh rocq/backend/tests/check-renew.sh units/*.i | tee check-renew-packages.log
    tests/par.sh rocq/backend/tests/check-guard.sh units/*.i | tee check-guard-packages.log
    tests/par.sh rocq/backend/tests/check-hoist.sh units/*.i | tee check-hoist-packages.log
    tests/par.sh rocq/backend/tests/schedule.sh units/*.i | tee schedule-packages.log
    tests/par.sh rocq/backend/tests/half-check.sh units/*.i | tee half-check-packages.log
    MODE=combined tests/par.sh rocq/backend/tests/checks.sh units/*.i | tee checks-packages.log
    tests/par.sh rocq/backend/tests/compile.sh units/*.i | tee compile-packages.log
    COMMAND=compile-promoted tests/par.sh rocq/backend/tests/compile.sh units/*.i | tee compile-promoted-packages.log
    tests/par.sh rocq/backend/tests/regs.sh units/*.i | tee regs-packages.log
  '';
  # The whole corpus with and without -O, the translation units of the
  # packages, and the checks every build ends with, in four parts of
  # roughly equal time. part = N builds only the Nth, which is how CI
  # runs them, as four jobs (.github/workflows/nanofil-backend.yml): in
  # one job on CI's two cores the whole check took about two hours, and
  # a job is given one.
  fullParts = [
    ''
      tests/par.sh rocq/backend/tests/asm.sh ${corpus} | tee asm.log
      NANOFIL_OPT=-O tests/par.sh rocq/backend/tests/asm.sh ${corpus} | tee asm-O.log
      tests/par.sh rocq/backend/tests/abi.sh ${corpus} | tee abi.log
      tests/par.sh rocq/backend/tests/nfb.sh ${corpus} rocq/backend/tests/nfb/*.ir | tee nfb.log
      NANOFIL_OPT=-O tests/par.sh rocq/backend/tests/nfb.sh ${corpus} rocq/backend/tests/nfb/*.ir | tee nfb-O.log
      tests/par.sh rocq/backend/tests/nfb-compile.sh tests/filc/*.ir ${edge} | tee nfb-compile.log
      tests/par.sh rocq/backend/tests/emit.sh ${corpus} ${edge} | tee emit.log
      NANOFIL_OPT=-O tests/par.sh rocq/backend/tests/emit.sh ${corpus} ${edge} | tee emit-O.log
      tests/par.sh rocq/backend/tests/pizlonate.sh ${corpus} ${pizlonate} | tee pizlonate.log
      NANOFIL_OPT=-O tests/par.sh rocq/backend/tests/pizlonate.sh ${corpus} ${pizlonate} | tee pizlonate-O.log
    ''
    ''
      MODE=plain tests/par.sh rocq/backend/tests/check-reuse.sh ${corpus} ${pizlonate} | tee check-reuse-plain.log
      MODE=forward tests/par.sh rocq/backend/tests/check-reuse.sh ${corpus} ${pizlonate} | tee check-reuse.log
      NANOFIL_OPT=-O MODE=getter tests/par.sh rocq/backend/tests/check-reuse.sh ${corpus} ${pizlonate} | tee check-reuse-O.log
      MODE=zero tests/par.sh rocq/backend/tests/check-renew.sh ${corpus} ${pizlonate} | tee check-renew-zero.log
      MODE=any tests/par.sh rocq/backend/tests/check-renew.sh ${corpus} ${pizlonate} | tee check-renew.log
      NANOFIL_OPT=-O MODE=hull tests/par.sh rocq/backend/tests/check-renew.sh ${corpus} ${pizlonate} | tee check-renew-O.log
      tests/par.sh rocq/backend/tests/check-guard.sh ${corpus} ${pizlonate} | tee check-guard.log
      NANOFIL_OPT=-O tests/par.sh rocq/backend/tests/check-guard.sh ${corpus} ${pizlonate} | tee check-guard-O.log
    ''
    ''
      tests/par.sh rocq/backend/tests/check-hoist.sh ${corpus} ${pizlonate} | tee check-hoist.log
      NANOFIL_OPT=-O tests/par.sh rocq/backend/tests/check-hoist.sh ${corpus} ${pizlonate} | tee check-hoist-O.log
      tests/par.sh rocq/backend/tests/schedule.sh ${corpus} ${pizlonate} | tee schedule.log
      NANOFIL_OPT=-O tests/par.sh rocq/backend/tests/schedule.sh ${corpus} ${pizlonate} | tee schedule-O.log
      tests/par.sh rocq/backend/tests/half-check.sh ${corpus} ${pizlonate} | tee half-check.log
      NANOFIL_OPT=-O tests/par.sh rocq/backend/tests/half-check.sh ${corpus} ${pizlonate} | tee half-check-O.log
      MODE=combined tests/par.sh rocq/backend/tests/checks.sh ${corpus} ${pizlonate} | tee checks-combined.log
      NANOFIL_OPT=-O MODE=extended tests/par.sh rocq/backend/tests/checks.sh ${corpus} ${pizlonate} | tee checks-extended-O.log
    ''
    (
      ''
        tests/par.sh rocq/backend/tests/promote.sh ${corpus} ${compile} ${promote} | tee promote.log
        tests/par.sh rocq/backend/tests/compile.sh ${corpus} ${compile} | tee compile.log
        COMMAND=compile-promoted tests/par.sh rocq/backend/tests/compile.sh ${corpus} ${compile} ${promote} | tee compile-promoted.log
        REGS_GC=1 tests/par.sh rocq/backend/tests/regs.sh ${corpus} ${compile} ${promote} ${regs} | tee regs.log
      ''
      + packages
      + finalChecks
    )
  ];
  finalChecks = ''
    python3 tests/watch.py --label "assembly audit" -- python3 rocq/backend/tests/audit.py | tee audit.log
    python3 tests/watch.py --label "native half check" -- rocq/backend/tests/gimso.sh | tee gimso.log
    python3 tests/watch.py --label "native pointer round trip" -- rocq/backend/tests/round-trip.sh | tee round-trip.log
    python3 tests/watch.py --label "native pointer exchange" -- rocq/backend/tests/exchange.sh | tee exchange.log
    python3 tests/watch.py --label "native countdown" -- rocq/backend/tests/count-down.sh | tee count-down.log
    python3 tests/watch.py --label "native renewals" -- rocq/backend/tests/renewals.sh | tee renewals.log
    python3 tests/watch.py --label "native x87 transfers" -- rocq/backend/tests/x87.sh | tee x87.log
    python3 tests/watch.py --label "proof assumptions" -- rocq/backend/tests/closed.sh | tee closed.log
    python3 tests/watch.py --label "read cases" -- rocq/backend/tests/read.sh --cases | tee read-cases.log
    for piece in 1 7; do
      NANOFIL_BACKEND_PIECE=$piece python3 tests/watch.py --label "read cases, pieces of $piece" -- \
        rocq/backend/tests/read.sh --cases | tee read-cases-$piece.log
    done
    python3 tests/watch.py --label "read fixtures" -- rocq/backend/tests/read.sh tests/filc/*.ir ${compile} | tee read.log
    AS=${filcc}/bin/as tests/par.sh rocq/backend/tests/encode.sh tests/filc/*.ir ${compile} ${promote} ${regs} | tee encode.log
    NANOFIL_GAS=2.46 AS=${pkgs.binutils-unwrapped}/bin/as \
      tests/par.sh rocq/backend/tests/encode.sh tests/filc/*.ir ${compile} ${promote} ${regs} | tee encode-2.46.log
    AS=${filcc}/bin/as python3 tests/watch.py --label "shared objects" -- \
      rocq/backend/tests/shared.sh tests/filc/*.ir | tee encode-shared.log
    # CI supplies a selection here and checks large sets in separate jobs.
    python3 tests/watch.py --label "backend parse/typecheck" --warn-after 300 --timeout 1800 -- \
      bash web/rocq/tests/parse.sh rocq/backend/*.v
  '';
in
assert
  part == null || (full && part >= 1 && part <= builtins.length fullParts);
pkgs.runCommandCC
  (
    if !full then
      "nanofil-backend"
    else if part == null then
      "nanofil-backend-full"
    else
      "nanofil-backend-full-${toString part}-of-${toString (builtins.length fullParts)}"
  )
  {
    passthru = {
      inherit backendBuild;
      # Each runner checks a disjoint slice against the same compiled imports.
      # The parser fixtures also run in the main comparison job.
      reprintPart =
        part: count:
        assert part >= 1 && part <= count;
        pkgs.runCommand
          "nanofil-backend-reprint-${toString part}-of-${toString count}"
          { inherit nativeBuildInputs; }
          ''
            set -o pipefail
            mkdir -p nanofil "$out"
            cp -r ${src}/web nanofil/
            cp -r --preserve=timestamps ${backendBuild}/tree/rocq nanofil/
            chmod -R u+w nanofil/rocq
            cd nanofil
            files=(rocq/backend/*.v)
            selected=()
            for ((i=${toString (part - 1)}; i<''${#files[@]}; i+=${toString count})); do
              selected+=("''${files[i]}")
            done
            python3 ${src}/tests/watch.py --label "backend parse/typecheck" --warn-after 300 --timeout 1800 -- \
              bash web/rocq/tests/parse.sh "''${selected[@]}" | tee "$out/reprint.log"
          '';
    };
    inherit nativeBuildInputs;
  }
  (
    ''
      set -o pipefail
      cp -r ${src} nanofil
      chmod -R u+w nanofil
      mv nanofil/rocq/backend/tests backend-tests
      rm -rf nanofil/rocq
      cp -r --preserve=timestamps ${backendBuild}/tree/rocq nanofil/rocq
      chmod -R u+w nanofil/rocq
      mv backend-tests nanofil/rocq/backend/tests
      cp ${backendBuild}/timings.log nanofil/timings.log
      cd nanofil
      patchShebangs bin tests rocq/backend
      export FILCC=${filcc}/bin/clang NANOFIL_JOBS=$NIX_BUILD_CORES
      bin/nanofil --save-state "$TMPDIR/nanofil.state"
      export NANOFIL_STATE=$TMPDIR/nanofil.state
    ''
    + (
      if !full then
        ''
          tests/par.sh rocq/backend/tests/asm.sh ${quick} | tee asm.log
          tests/par.sh rocq/backend/tests/abi.sh ${quickAbi} | tee abi.log
          tests/par.sh rocq/backend/tests/nfb.sh ${quickAbi} rocq/backend/tests/nfb/*.ir | tee nfb.log
          tests/par.sh rocq/backend/tests/nfb-compile.sh tests/filc/*.ir ${edge} | tee nfb-compile.log
          tests/par.sh rocq/backend/tests/emit.sh ${quickAbi} ${edge} | tee emit.log
          tests/par.sh rocq/backend/tests/pizlonate.sh ${quickAbi} ${pizlonate} | tee pizlonate.log
          MODE=plain tests/par.sh rocq/backend/tests/check-reuse.sh ${quickAbi} ${pizlonate} | tee check-reuse-plain.log
          MODE=forward tests/par.sh rocq/backend/tests/check-reuse.sh ${quickAbi} ${pizlonate} | tee check-reuse.log
          NANOFIL_OPT=-O MODE=getter tests/par.sh rocq/backend/tests/check-reuse.sh ${quickAbi} ${pizlonate} | tee check-reuse-O.log
          MODE=zero tests/par.sh rocq/backend/tests/check-renew.sh ${quickAbi} ${pizlonate} | tee check-renew-zero.log
          MODE=any tests/par.sh rocq/backend/tests/check-renew.sh ${quickAbi} ${pizlonate} | tee check-renew.log
          NANOFIL_OPT=-O MODE=hull tests/par.sh rocq/backend/tests/check-renew.sh ${quickAbi} ${pizlonate} | tee check-renew-O.log
          tests/par.sh rocq/backend/tests/check-guard.sh ${quickAbi} tests/c/prog/guards.c tests/c/prog/guard-free.c ${pizlonate} | tee check-guard.log
          NANOFIL_OPT=-O tests/par.sh rocq/backend/tests/check-guard.sh ${quickAbi} tests/c/prog/guards.c tests/c/prog/guard-free.c ${pizlonate} | tee check-guard-O.log
          tests/par.sh rocq/backend/tests/check-hoist.sh ${quickAbi} tests/c/prog/guards.c tests/c/prog/guard-free.c ${pizlonate} | tee check-hoist.log
          NANOFIL_OPT=-O tests/par.sh rocq/backend/tests/check-hoist.sh ${quickAbi} tests/c/prog/guards.c tests/c/prog/guard-free.c ${pizlonate} | tee check-hoist-O.log
          tests/par.sh rocq/backend/tests/schedule.sh ${quickAbi} tests/c/prog/schedule-*.c ${pizlonate} | tee schedule.log
          NANOFIL_OPT=-O tests/par.sh rocq/backend/tests/schedule.sh ${quickAbi} tests/c/prog/schedule-*.c ${pizlonate} | tee schedule-O.log
          tests/par.sh rocq/backend/tests/half-check.sh ${quickAbi} ${pizlonate} | tee half-check.log
          NANOFIL_OPT=-O tests/par.sh rocq/backend/tests/half-check.sh ${quickAbi} ${pizlonate} | tee half-check-O.log
          MODE=combined tests/par.sh rocq/backend/tests/checks.sh ${quickAbi} ${pizlonate} | tee checks-combined.log
          NANOFIL_OPT=-O MODE=extended tests/par.sh rocq/backend/tests/checks.sh ${quickAbi} ${pizlonate} | tee checks-extended-O.log
          tests/par.sh rocq/backend/tests/promote.sh ${quickAbi} ${compile} ${promote} | tee promote.log
          tests/par.sh rocq/backend/tests/compile.sh ${quickAbi} ${compile} | tee compile.log
          COMMAND=compile-promoted tests/par.sh rocq/backend/tests/compile.sh ${quickAbi} ${compile} ${promote} | tee compile-promoted.log
          REGS_GC=1 tests/par.sh rocq/backend/tests/regs.sh ${quickAbi} ${compile} ${promote} ${regs} | tee regs.log
        ''
        + finalChecks
      else if part == null then
        pkgs.lib.concatStrings fullParts
      else
        builtins.elemAt fullParts (part - 1)
    )
    + ''
      mkdir -p $out/bin
      cp rocq/backend/nanofil-backend $out/bin/
      cp *.log $out/
    ''
  )
