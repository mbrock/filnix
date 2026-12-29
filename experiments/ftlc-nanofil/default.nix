# This reference compiler sends FTLC's output to the backend extracted from Rocq.
# The flake builds the direct compiler without these dependencies.
let
  filnix = builtins.getFlake (toString ../..);
  inherit (filnix.packages.x86_64-linux) ftlc filcc-staging;
  pkgs = import filnix.inputs.nixpkgs { system = "x86_64-linux"; };
  rocq = import ../../nanofil/nix/rocq-packages.nix { inherit pkgs; };
  ocaml = rocq.rocq-core.ocamlPackages;
  extraction = import ../../nanofil/nix/backend-build.nix { inherit pkgs; };
  backend =
    pkgs.runCommandCC "ftlc-rocq-backend"
      {
        nativeBuildInputs = [
          ocaml.ocaml
          ocaml.findlib
        ];
        buildInputs = [ ocaml.zarith ];
      }
      ''
        cp ${./backend.ml} backend.ml
        dir=${extraction}/tree/rocq/backend/extraction
        ocamlfind ocamlopt -package zarith -linkpkg -I "$dir" \
          "$dir/nanofil_backend.cmx" backend.ml -o "$out"
      '';
in
pkgs.callPackage ./compiler.nix {
  inherit ftlc filcc-staging backend;
}
