# M2's gate (docs/lambda-anf.md, anf/lower/tests/run.sh): CertiRocq's
# standalone programs and the Gallina backend's Asm.v printer and
# Order.v sort go through CertiRocq's λANF (certirocq-anf.nix),
# AnfLower.v and `nanofil-backend compile-allocated`, are linked with
# the arena of anf/, and must print what the same programs extracted
# to OCaml print, with the default nursery and with a 256-word one
# under FUGC_SCRIBBLE=1 FUGC_VERIFY=1. $out/gate.log has the table of
# counts and times.
#
# Opt-in check (scripts/nanofil-checks skips it unless named):
#   nix build -L .#checks.x86_64-linux.nanofil-anf-lower
{ pkgs, filcc }:
let
  inherit (pkgs.lib) fileset;
in
import ./anf-gate.nix { inherit pkgs filcc; } {
  name = "nanofil-anf-lower";
  label = "anf-gate";
  script = "anf/lower/tests/run.sh";
  fileset =
    fileset.difference
      (fileset.unions [
        ../anf/anf_arena.h
        ../anf/anf_arena.c
        ../anf/lower
        ../rocq/theories
        ../rocq/backend
        ../tests/watch.py
      ])
      (
        fileset.unions [
          ../anf/lower/native
          ../anf/lower/sfi_door
          ../anf/lower/shell.nix
          ../anf/lower/README.md
          ../rocq/theories/logic
          ../rocq/backend/tests
          ../rocq/backend/crane
        ]
      );
}
