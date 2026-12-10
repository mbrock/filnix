# The Gallina C frontend and lowering passes (rocq/frontend: CPp, CLex,
# CParse, CIeee, CTypes, CLaunder, CLower*, CLayouts) through CertiRocq's
# λANF (certirocq-anf.nix), AnfLower.v, and `nanofil-backend compile-allocated`,
# linked with the arena of anf/ and Fil-C, and checked byte-for-byte against
# the OCaml extraction across every C test fixture and all 20 Fil-C glibc
# system headers under both default and 4096-word stress nurseries with FUGC
# verification.
#
# Opt-in check:
#   nix build -L .#checks.x86_64-linux.nanofil-anf-frontend
{ pkgs, filcc }:
let
  inherit (pkgs.lib) fileset;
in
import ./anf-gate.nix { inherit pkgs filcc; } {
  name = "nanofil-anf-frontend";
  label = "anf-frontend";
  script = "anf/frontend/run.sh";
  fileset =
    fileset.difference
      (fileset.unions [
        ../anf/anf_arena.h
        ../anf/anf_arena.c
        ../anf/lower
        ../anf/frontend
        ../rocq/theories
        ../rocq/backend
        ../rocq/opt
        ../rocq/frontend
        ../tests
      ])
      (
        fileset.unions [
          ../anf/lower/tests
          ../anf/lower/native
          ../anf/lower/sfi_door
          ../anf/lower/shell.nix
          ../anf/lower/README.md
          ../rocq/theories/logic
          ../rocq/backend/tests
          ../rocq/backend/crane
        ]
      );
  install = ''
    mkdir -p $out/bin
    cp gate.log $out/
    cp work/anf-frontend $out/bin/
  '';
}
