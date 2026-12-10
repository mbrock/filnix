# The environment of M2's gate (tests/run.sh, docs/lambda-anf.md):
# Rocq 9.3.0 with CertiRocq and its λANF tap (nix/certirocq-anf.nix),
# OCaml with findlib and zarith, and CERTIROCQ_SRC for its tests/lib.
#
#   nix-shell nanofil/anf/lower/shell.nix
{
  pkgs ? import (builtins.getFlake (toString ../../..)).inputs.nixpkgs {
    system = "x86_64-linux";
  },
}:
let
  certirocq = import ../../nix/certirocq-anf.nix { inherit pkgs; };
  inherit (certirocq) rocq ocamlPackages;
in
pkgs.mkShell {
  packages = [
    rocq.rocq-core
    rocq.stdlib
    certirocq
    ocamlPackages.ocaml
    ocamlPackages.findlib
    ocamlPackages.zarith
    pkgs.python3
  ];
  CERTIROCQ_SRC = certirocq.src;
  shellHook = ''
    export ROCQPATH=${certirocq}/lib/coq/9.3/user-contrib:${rocq.stdlib}/lib/coq/9.3/user-contrib''${COQPATH:+:$COQPATH}''${ROCQPATH:+:$ROCQPATH}
    unset COQPATH
    export OCAMLPATH=${certirocq}/lib/ocaml/${ocamlPackages.ocaml.version}/site-lib''${OCAMLPATH:+:$OCAMLPATH}
    export CAML_LD_LIBRARY_PATH=${certirocq}/lib/ocaml/${ocamlPackages.ocaml.version}/site-lib/stublibs''${CAML_LD_LIBRARY_PATH:+:$CAML_LD_LIBRARY_PATH}
  '';
}
