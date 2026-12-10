# M3's gate (docs/lambda-anf.md, anf/backend/run.sh): the Gallina
# backend's reader and three compilers, driven by anf/backend/Drive.v,
# go through CertiRocq's λANF (certirocq-anf.nix), AnfLower.v and
# `nanofil-backend compile-allocated`, are linked with the arena of
# anf/, and must print what the OCaml build of the backend prints on
# every IR fixture for compile, compile-promoted and compile-allocated,
# with the default nursery and with a 4096-word one under
# FUGC_SCRIBBLE=1 FUGC_VERIFY=1. $out/gate.log has the counts.
#
# Opt-in check (compiling the lowered backend takes ~5 min and 1.4 GB):
#   nix build -L .#checks.x86_64-linux.nanofil-anf-backend
{ pkgs, filcc }:
let
  inherit (pkgs.lib) fileset;
in
import ./anf-gate.nix { inherit pkgs filcc; } {
  name = "nanofil-anf-backend";
  label = "anf-backend";
  script = "anf/backend/run.sh";
  warnAfter = 1800;
  timeout = 5400;
  fileset =
    fileset.difference
      (fileset.unions [
        ../anf/anf_arena.h
        ../anf/anf_arena.c
        ../anf/lower
        ../anf/rx
        ../anf/backend
        ../rocq/theories
        ../rocq/backend
        ../tests/filc
        ../tests/watch.py
      ])
      (
        fileset.unions [
          ../anf/lower/tests
          ../anf/lower/native
          ../anf/lower/sfi_door
          ../anf/lower/shell.nix
          ../anf/lower/README.md
          ../rocq/theories/logic
          ../rocq/backend/crane
        ]
      );
}
