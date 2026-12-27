# The C frontend and the standalone backend share the compiled
# Rocq libraries. The result also contains the compiler that
# the backend comparisons run on each test file.
{ pkgs }:
let
  inherit (pkgs.lib) fileset;
  rocq = import ./rocq-packages.nix { inherit pkgs; };
  ocamlPackages = rocq.rocq-core.ocamlPackages;
  compilerSrc = fileset.toSource {
    root = ../.;
    fileset =
      fileset.difference
        (fileset.unions [
          ../rocq/theories
          ../rocq/backend
        ])
        (
          fileset.unions [
            ../rocq/theories/logic
            ../rocq/backend/tests
            ../rocq/backend/crane
          ]
        );
  };
in
pkgs.runCommandCC "nanofil-backend-build"
  {
    nativeBuildInputs = [
      rocq.rocq-cli
      rocq.stdlib
      ocamlPackages.ocaml
      ocamlPackages.findlib
    ];
    buildInputs = [ ocamlPackages.zarith ];
  }
  ''
    set -o pipefail
    cp -r ${compilerSrc} nanofil
    chmod -R u+w nanofil
    make -C nanofil/rocq/backend -j"$NIX_BUILD_CORES" | tee timings.log
    mkdir -p $out/bin $out/tree
    cp nanofil/rocq/backend/nanofil-backend $out/bin/
    cp -r nanofil/rocq $out/tree/rocq
    cp timings.log $out/
  ''
