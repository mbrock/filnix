# This check is libnanofil's gate (docs/lambda-anf.md, M4;
# anf/lib/run.sh). It builds the Gallina backend through λANF, as
# anf-backend.nix does, with the regex compiler of anf/rx, and links it
# into the Fil-C shared library libnanofil.so. One process then calls
# the library on every IR fixture with the five IR commands and on every
# file of anf/rx/tests with the regex command, three rounds over the
# library's one arena, with the default nursery and with a 4096-word
# one under FUGC_SCRIBBLE=1 FUGC_VERIFY=1. Each compile must give what
# the OCaml build gives, and nanofil_load must load each shared object.
# $out has the gate's log and the library.
#
# Opt-in check (compiling the lowered backend takes ~5 min and 1.4 GB):
#   nix build -L .#checks.x86_64-linux.nanofil-anf-lib
{ pkgs, filcc }:
let
  inherit (pkgs.lib) fileset;
in
import ./anf-gate.nix { inherit pkgs filcc; } {
  name = "nanofil-anf-lib";
  label = "anf-lib";
  script = "anf/lib/run.sh";
  # The library compiles on a fiber. Its caller runs with a 512 KB stack.
  needStack = false;
  warnAfter = 1800;
  timeout = 5400;
  extraEnv = ''
    patchShebangs bin/nanofil
    export SWIPL=${pkgs.swi-prolog}/bin/swipl
  '';
  fileset =
    fileset.difference
      (fileset.unions [
        ../anf/anf_arena.h
        ../anf/anf_arena.c
        ../anf/lower
        ../anf/rx
        ../anf/backend
        ../anf/lib
        ../bin/nanofil
        ../src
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
  install = ''
    mkdir -p $out
    cp gate.log work/libnanofil.so anf/lib/nanofil{,_fixnum}.h $out/
  '';
}
