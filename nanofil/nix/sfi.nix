# This package installs the OCaml SfiIr compiler and both standalone
# verifiers. It checks that all six soundness theorems close without
# extra axioms and runs a client against the installed library.
{ pkgs }:
let
  rocq = import ./rocq-packages.nix { inherit pkgs; };
  ocamlPackages = rocq.rocq-core.ocamlPackages;
  inherit (pkgs.lib) fileset;
  src = fileset.toSource {
    root = ../.;
    fileset =
      fileset.difference
        (fileset.unions [
          ../anf/lower
          ../rocq/theories
          ../rocq/backend
        ])
        (
          fileset.unions [
            ../anf/lower/tests
            ../anf/lower/native
            ../anf/lower/sfi_door
            ../anf/lower/wasm
            ../anf/lower/shell.nix
            ../anf/lower/README.md
            ../rocq/theories/logic
            ../rocq/backend/tests
            ../rocq/backend/crane
          ]
        );
  };
in
pkgs.stdenv.mkDerivation (finalAttrs: {
  name = "nanofil-sfi";
  inherit src;
  nativeBuildInputs = [
    rocq.rocq-cli
    rocq.stdlib
    ocamlPackages.ocaml
    ocamlPackages.findlib
  ];
  propagatedBuildInputs = [ ocamlPackages.zarith ];
  passthru.shell = pkgs.mkShell {
    packages = [
      ocamlPackages.ocaml
      ocamlPackages.findlib
      finalAttrs.finalPackage
    ];
  };

  buildPhase = ''
    runHook preBuild
    cd anf/lower
    make -j"$NIX_BUILD_CORES" backend
    make -j"$NIX_BUILD_CORES" sfi

    # Verify zero extra axioms across all master SFI soundness theorems.
    out_assump=$(printf '%s\n' \
      'From Anf Require Import AnfSfi AnfSfiSound AnfSfiEncodeSound AnfSfiByteExec AnfSfiElfSound.' \
      'Print Assumptions anf_sfi_sound.' \
      'Print Assumptions sfi_step_agrees_amd64_step.' \
      'Print Assumptions decode_x86_raw_sound.' \
      'Print Assumptions byte_exec_sound.' \
      'Print Assumptions verify_sfi_elf_sound.' \
      'Print Assumptions verify_sfi_elf_top_sound.' \
      | rocq repl -q -R ../../rocq/theories Nanofil -R ../../rocq/backend Backend -R . Anf)
    closed=$(printf '%s\n' "$out_assump" | grep -c '^Closed under the global context$' || true)
    if [ "$closed" -ne 6 ]; then
      echo "expected 6 closed SFI theorems, got $closed:"
      printf '%s\n' "$out_assump"
      exit 1
    fi
    runHook postBuild
  '';

  installPhase = ''
    runHook preInstall
    mkdir -p "$out/bin"
    install -m 755 anf-sfi-verify anf-sfi-verify-elf "$out/bin/"
    mkdir -p "$OCAMLFIND_DESTDIR"
    ocamlfind install nanofil-sfi META nanofil_sfi.mli sfi_example.ml \
      extraction/nanofil_sfi.{cmi,cma,cmx,cmxa,a}
    runHook postInstall
  '';

  doInstallCheck = true;
  installCheckPhase = ''
    runHook preInstallCheck
    export OCAMLPATH="$OCAMLFIND_DESTDIR:$OCAMLPATH"
    cd "$TMPDIR"
    cp "$(ocamlfind query nanofil-sfi)/sfi_example.ml" .
    ocamlfind ocamlopt -package nanofil-sfi -linkpkg sfi_example.ml -o example
    ./example tiny.so
    "$out/bin/anf-sfi-verify-elf" tiny.so
    ocamlfind ocamlc -package nanofil-sfi -linkpkg sfi_example.ml -o example.byte
    ./example.byte tiny.byte.so
    cmp tiny.so tiny.byte.so
    runHook postInstallCheck
  '';
})
