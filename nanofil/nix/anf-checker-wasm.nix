# This derivation builds the course's proof checker (`anf/checker/`) as a
# WebAssembly module, `$out/checker.wasm`, for the page Is it proved?.
#
# Rocq checks the theorems about the checker in the same build, and
# `Print Assumptions` fails it if one of them rests on an axiom. The
# module then takes the playground backend's route
# (`anf-backend-wasm.nix`): CertiRocq's `-O 3` pipeline, `SfiWasm.v`
# through `anf-lower --wasm`, and `wasm-validate`. Last, Node runs
# `anf/checker/test.mjs`, which asks the module about the page's examples.
# The site ships a committed copy, `anf/checker/checker.wasm`; copy this
# output over it when the checker, the lowering or the runtime changes.
{ pkgs }:
let
  certirocq = import ./certirocq-anf.nix { inherit pkgs; };
  inherit (certirocq) rocq ocamlPackages;
  inherit (pkgs.lib) fileset;
  src = fileset.toSource {
    root = ../.;
    fileset =
      fileset.difference
        (fileset.unions [
          ../anf/lower
          ../anf/checker
          ../rocq/theories
          ../rocq/backend
        ])
        (
          fileset.unions [
            ../anf/lower/tests
            ../anf/lower/native
            ../anf/lower/sfi_door
            ../anf/lower/wasm/run_backend_wasm.mjs
            ../anf/lower/wasm/run_wasm.mjs
            ../anf/lower/wasm/test-lower-wasm.sh
            ../anf/lower/shell.nix
            ../anf/lower/README.md
            ../rocq/theories/logic
            ../rocq/backend/tests
            ../rocq/backend/crane
          ]
        );
  };
in
pkgs.runCommandCC "nanofil-anf-checker-wasm"
  {
    nativeBuildInputs = [
      rocq.rocq-core
      ocamlPackages.ocaml
      ocamlPackages.findlib
      pkgs.wabt
      pkgs.nodejs
    ];
    buildInputs = [
      certirocq
      rocq.stdlib
      ocamlPackages.zarith
    ];
  }
  ''
    set -euo pipefail
    cp -r ${src} nanofil
    chmod -R u+w nanofil
    cd nanofil

    export ROCQPATH=${certirocq}/lib/coq/9.3/user-contrib:${rocq.stdlib}/lib/coq/9.3/user-contrib''${COQPATH:+:$COQPATH}''${ROCQPATH:+:$ROCQPATH}
    unset COQPATH
    export OCAMLPATH=${certirocq}/lib/ocaml/${ocamlPackages.ocaml.version}/site-lib''${OCAMLPATH:+:$OCAMLPATH}
    export CAML_LD_LIBRARY_PATH=${certirocq}/lib/ocaml/${ocamlPackages.ocaml.version}/site-lib/stublibs''${CAML_LD_LIBRARY_PATH:+:$CAML_LD_LIBRARY_PATH}

    # The theorems first: they need only the standard library.
    mkdir work
    cp anf/lower/Prims.v anf/checker/*.v work/
    (
      cd work
      rocq compile -R . Checker Checker.v
      rocq compile -R . Checker Front.v
      rocq compile -R . Checker Russell.v
      {
        echo 'From Checker Require Import Checker Russell.'
        for t in check_is_the_rules careful_is_sound careful_never_proves_false \
          careless_proves_anything careless_is_not_sound careless_use_is_not_safe \
          no_such_catalogue every_row_differs_at_itself no_use_on_itself; do
          echo "Print Assumptions $t."
        done
      } > Axioms.v
      rocq compile -R . Checker Axioms.v | tee axioms
      test "$(grep -c '^Closed under the global context$' axioms)" = 9
      rocq compile -w -all -R . Checker Prims.v
      rocq compile -w -all -R . Checker Tap.v
    )

    make -C rocq/backend -j"$NIX_BUILD_CORES" \
      Compile.vo Layout.vo Asm.vo IrText.vo Encode.vo Elf.vo ../theories/core/Maps.vo
    make -C anf/lower -j"$NIX_BUILD_CORES" anf-lower

    mkdir -p "$out"
    anf/lower/anf-lower --wasm work/Checker.Front.run.ir "$out/checker.wasm"
    wasm-validate --enable-tail-call "$out/checker.wasm"
    cp anf/lower/wasm/anf_wasm_rt.mjs anf/checker/checker.mjs "$out/"
    node anf/checker/test.mjs "$out"
  ''
