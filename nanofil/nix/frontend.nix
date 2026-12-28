# The Gallina C frontend, lowering passes (rocq/frontend), and unchecked-IR
# middle-end optimizer plus its soundness proof suite (rocq/opt): extracted to
# OCaml and held byte-for-byte to SWI-Prolog across every C test fixture, C23
# fixture, preprocessor torture suite, IEEE 754 corpus, typechecker corpus, IR
# lowering corpus, record-layout corpus, and optimizer suite, with zero-axiom
# Print Assumptions verification on rocq/opt/*Proof.v and a parse.sh grammar
# round-trip check over every rocq/opt and rocq/frontend .v file.
#
#   nix build -L .#checks.x86_64-linux.nanofil-frontend
{ pkgs }:
let
  rocq = import ./rocq-packages.nix { inherit pkgs; };
  ocamlPackages = rocq.rocq-core.ocamlPackages;
  inherit (pkgs.lib) fileset;
  src = fileset.toSource {
    root = ../.;
    fileset = fileset.unions [
      ../src
      ../tests
      ../rocq/frontend/tests
      ../rocq/backend/tests/audit-c.py
      ../rocq/backend/tests/audit-local.c
      ../rocq/backend/tests/audit-output.c
      ../rocq/backend/tests/audit-pointer.c
      ../rocq/backend/tests/audit-setter.c
      ../rocq/backend/tests/gimso.c
      ../rocq/backend/tests/count-down.c
      ../web/rocq/rocq_syntax.pl
      ../web/rocq/tests/parse.sh
      ../web/rocq/tests/reprint.pl
    ];
  };
  # The frontend now imports the assembly audit. Reuse its compiled
  # proofs and the compiler tree that the backend check already builds.
  backendBuild = import ./backend-build.nix { inherit pkgs; };
  compilerSrc = fileset.toSource {
    root = ../.;
    fileset = fileset.difference (fileset.unions [
      ../rocq/opt
      ../rocq/frontend
    ]) ../rocq/frontend/tests;
  };
  compiler =
    pkgs.runCommandCC "nanofil-gallina"
      {
        nativeBuildInputs = [
          rocq.rocq-cli
          rocq.stdlib
          ocamlPackages.ocaml
          ocamlPackages.findlib
        ];
        buildInputs = [ ocamlPackages.zarith ];
      }
      ''
        cp -r ${compilerSrc} nanofil
        chmod -R u+w nanofil
        cp -r --preserve=timestamps ${backendBuild}/tree/rocq nanofil/
        chmod -R u+w nanofil/rocq
        make -C nanofil/rocq/frontend -j"$NIX_BUILD_CORES" | tee build.log
        mkdir -p $out/bin
        cp nanofil/rocq/frontend/nanofil-frontend $out/bin/
        mkdir $out/tree && cp -r nanofil/rocq $out/tree/rocq
        cp build.log $out/
      '';
in
pkgs.runCommandCC "nanofil-frontend"
  {
    passthru = { inherit compiler; };
    nativeBuildInputs = [
      pkgs.swi-prolog
      pkgs.python3
      rocq.rocq-cli
      rocq.stdlib
      ocamlPackages.ocaml
      ocamlPackages.findlib
    ];
    buildInputs = [ ocamlPackages.zarith ];
  }
  ''
    set -o pipefail
    cp -r ${src} nanofil
    chmod -R u+w nanofil
    mv nanofil/rocq/frontend/tests frontend-tests
    mv nanofil/rocq/backend/tests backend-tests
    rm -rf nanofil/rocq
    cp -r --preserve=timestamps ${compiler}/tree/rocq nanofil/rocq
    chmod -R u+w nanofil/rocq
    mv frontend-tests nanofil/rocq/frontend/tests
    mv backend-tests nanofil/rocq/backend/tests
    cd nanofil
    patchShebangs tests rocq/frontend/tests web/rocq/tests
    make -C rocq/frontend -j"$NIX_BUILD_CORES" | tee build.log
    make -C rocq/frontend -j"$NIX_BUILD_CORES" audit-proofs | tee audit-proofs.log
    python3 tests/watch.py --label "audited C assembly" -- \
      python3 rocq/backend/tests/audit-c.py | tee audit-c.log
    make -C rocq/opt proofs -j"$NIX_BUILD_CORES" | tee opt-proofs.log
    python3 tests/watch.py --label "frontend diff" -- \
      bash rocq/frontend/tests/diff.sh | tee diff.log
    python3 tests/watch.py --label "frontend parse/typecheck" -- \
      bash web/rocq/tests/parse.sh rocq/opt/*.v rocq/frontend/*.v | tee parse.log
    mkdir -p $out/bin
    cp rocq/frontend/nanofil-frontend $out/bin/
    cp build.log audit-proofs.log audit-c.log opt-proofs.log diff.log parse.log $out/
  ''
