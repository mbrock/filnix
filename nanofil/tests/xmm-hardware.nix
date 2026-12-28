# Compare raw register bits with the host rather than the host language's floats.
let
  flake = builtins.getFlake ("git+file://" + toString ../..);
  backend = flake.checks.x86_64-linux.nanofil-backend.backendBuild;
  pkgs = import flake.inputs.nixpkgs { system = "x86_64-linux"; };
in
pkgs.runCommandCC "xmm-hardware"
  {
    inherit (backend) buildInputs;
    nativeBuildInputs = backend.nativeBuildInputs ++ [ pkgs.python3 ];
    preferLocalBuild = true;
  }
  ''
    tree=${backend}/tree/rocq
    cat > Test.v <<'EOF'
    From Stdlib Require Extraction ExtrOcamlBasic ExtrOcamlNativeString ExtrOcamlZBigInt ExtrOcamlNatInt.
    From Backend Require Import Amd64Xmm.
    Extraction "model.ml" xmm_decode xmm_step.
    EOF
    rocq c -q -R "$tree/theories" Nanofil -R "$tree/backend" Backend Test.v
    cp ${./xmm-hardware.ml} driver.ml
    ocamlfind ocamlopt -w -a -package zarith -linkpkg model.mli model.ml driver.ml -o check
    set -o pipefail
    python3 ${./xmm-hardware.py} ./check | tee $out
  ''
