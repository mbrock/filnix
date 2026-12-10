# Proof-certified SFI verifier and soundness proofs (docs/sfi.md):
# compiles AnfSfi*.v and SfiIrTest.v under nanofil's pinned Rocq 9.3.0
# (rocq-packages.nix), asserts that all six master soundness theorems
# close with zero extra axioms, and installs the extracted OCaml
# verifiers `anf-sfi-verify` and `anf-sfi-verify-elf` in $out/bin.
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
pkgs.runCommandCC "nanofil-sfi"
  {
    nativeBuildInputs = [
      rocq.rocq-cli
      rocq.stdlib
      ocamlPackages.ocaml
      ocamlPackages.findlib
      pkgs.gnumake
    ];
    buildInputs = [
      ocamlPackages.zarith
    ];
  }
  ''
    set -euo pipefail
    cp -r ${src} nanofil
    chmod -R u+w nanofil
    cd nanofil/anf/lower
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

    mkdir -p "$out/bin"
    install -m 755 anf-sfi-verify anf-sfi-verify-elf "$out/bin/"
  ''
