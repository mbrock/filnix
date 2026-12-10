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
# Run it when you want it: it builds CertiRocq, which is not in the
# binary cache, and compiling the lowered backend takes about 5 minutes
# and 1.4 GB, so no workflow builds it.
#
#   nix build -L .#checks.x86_64-linux.nanofil-anf-lib
{ pkgs, filcc }:
let
  certirocq = import ./certirocq-anf.nix { inherit pkgs; };
  inherit (certirocq) rocq ocamlPackages;
  src = pkgs.lib.fileset.toSource {
    root = ../.;
    fileset = pkgs.lib.fileset.unions [
      ../anf
      ../rocq/theories
      ../rocq/backend
      ../tests/filc
      ../tests/watch.py
    ];
  };
in
pkgs.runCommandCC "nanofil-anf-lib"
  {
    nativeBuildInputs = [
      rocq.rocq-core
      ocamlPackages.ocaml
      ocamlPackages.findlib
      pkgs.python3
    ];
    buildInputs = [
      certirocq
      rocq.stdlib
      ocamlPackages.zarith
    ];
  }
  ''
    set -o pipefail
    cp -r ${src} nanofil
    chmod -R u+w nanofil
    cd nanofil
    patchShebangs anf/lib/run.sh
    export ROCQPATH=${certirocq}/lib/coq/9.3/user-contrib:${rocq.stdlib}/lib/coq/9.3/user-contrib''${COQPATH:+:$COQPATH}''${ROCQPATH:+:$ROCQPATH}
    unset COQPATH
    export OCAMLPATH=${certirocq}/lib/ocaml/${ocamlPackages.ocaml.version}/site-lib''${OCAMLPATH:+:$OCAMLPATH}
    export CAML_LD_LIBRARY_PATH=${certirocq}/lib/ocaml/${ocamlPackages.ocaml.version}/site-lib/stublibs''${CAML_LD_LIBRARY_PATH:+:$CAML_LD_LIBRARY_PATH}
    (ulimit -s 1048576) || { echo "the gate needs a 1 GB stack; this builder's hard limit is $(ulimit -Hs) KB"; exit 1; }
    export FILCC=${filcc}/bin/clang ANF_WORK=$PWD/work
    python3 tests/watch.py --label anf-lib --warn-after 1800 --timeout 5400 -- \
      anf/lib/run.sh | tee gate.log
    mkdir -p $out
    cp gate.log work/libnanofil.so anf/lib/nanofil.h $out/
  ''
