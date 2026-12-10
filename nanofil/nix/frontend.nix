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
      ../web/rocq/rocq_syntax.pl
      ../web/rocq/tests/parse.sh
      ../web/rocq/tests/reprint.pl
    ];
  };
  # The compiler alone: the theories, backend, optimizer and frontend
  # compiled and extracted, with the compiled tree kept so the check
  # below does not compile it again (store timestamps are all equal, so
  # make finds every .vo up to date). nanofil-cc.nix runs bin/nanofil-frontend.
  compilerSrc = fileset.toSource {
    root = ../.;
    fileset =
      fileset.difference
        (fileset.unions [
          ../rocq/theories
          ../rocq/backend
          ../rocq/opt
          ../rocq/frontend
        ])
        (
          fileset.unions [
            ../rocq/theories/logic
            ../rocq/backend/tests
            ../rocq/backend/crane
            ../rocq/frontend/tests
          ]
        );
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
    rm -rf nanofil/rocq
    cp -r --preserve=timestamps ${compiler}/tree/rocq nanofil/rocq
    chmod -R u+w nanofil/rocq
    mv frontend-tests nanofil/rocq/frontend/tests
    cd nanofil
    patchShebangs tests rocq/frontend/tests web/rocq/tests
    make -C rocq/frontend -j"$NIX_BUILD_CORES" | tee build.log
    make -C rocq/opt proofs -j"$NIX_BUILD_CORES" | tee opt-proofs.log
    python3 tests/watch.py --label "frontend diff" -- \
      bash rocq/frontend/tests/diff.sh | tee diff.log
    python3 tests/watch.py --label "frontend parse/typecheck" -- \
      bash web/rocq/tests/parse.sh rocq/opt/*.v rocq/frontend/*.v | tee parse.log
    mkdir -p $out/bin
    cp rocq/frontend/nanofil-frontend $out/bin/
    cp build.log opt-proofs.log diff.log parse.log $out/
  ''
