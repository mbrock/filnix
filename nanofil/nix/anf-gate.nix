# This file defines the shared builder for nanofil's CertiRocq λANF gates
# (anf-lower, anf-backend, anf-frontend, and anf-lib). Each gate runs its
# script under nanofil's pinned Rocq 9.3.0 + CertiRocq λANF tap toolchain
# with a tightened source fileset and a 1 GB stack preflight check.
{
  pkgs,
  filcc,
}:
{
  name,
  label,
  script,
  fileset,
  extraEnv ? "",
  warnAfter ? 1200,
  timeout ? 3600,
  install ? ''
    mkdir -p $out
    cp gate.log $out/
  '',
  needStack ? true,
}:
let
  certirocq = import ./certirocq-anf.nix { inherit pkgs; };
  inherit (certirocq) rocq ocamlPackages;
  src = pkgs.lib.fileset.toSource {
    root = ../.;
    inherit fileset;
  };
in
pkgs.runCommandCC name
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
    patchShebangs ${script}
    export ROCQPATH=${certirocq}/lib/coq/9.3/user-contrib:${rocq.stdlib}/lib/coq/9.3/user-contrib''${COQPATH:+:$COQPATH}''${ROCQPATH:+:$ROCQPATH}
    unset COQPATH
    export OCAMLPATH=${certirocq}/lib/ocaml/${ocamlPackages.ocaml.version}/site-lib''${OCAMLPATH:+:$OCAMLPATH}
    export CAML_LD_LIBRARY_PATH=${certirocq}/lib/ocaml/${ocamlPackages.ocaml.version}/site-lib/stublibs''${CAML_LD_LIBRARY_PATH:+:$CAML_LD_LIBRARY_PATH}
    ${pkgs.lib.optionalString needStack ''
      (ulimit -s 1048576) || { echo "the gate needs a 1 GB stack; this builder's hard limit is $(ulimit -Hs) KB"; exit 1; }
    ''}
    export FILCC=${filcc}/bin/clang ANF_WORK=$PWD/work CERTIROCQ_SRC=${certirocq.src}
    ${extraEnv}
    python3 tests/watch.py --label ${label} --warn-after ${toString warnAfter} --timeout ${toString timeout} -- \
      ${script} | tee gate.log
    ${install}
  ''
