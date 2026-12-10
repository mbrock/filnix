# CertiRocq (https://github.com/CertiCoq/certicoq), Rocq's verified
# compiler from Gallina through MetaRocq erasure and LambdaANF to
# CompCert Clight C. certirocq-anf.nix adds the λANF tap for the
# λANF lowering gate (docs/lambda-anf.md); it was first built for a C
# build of the Gallina backend (docs/gallina-backend.md, M8).
#
# Pinned to the upstream `rocq-9.3` branch (commit d00db36d) and built
# against nanofil's single pinned Rocq 9.3.0 + stdlib 9.2.0 + OCaml 5.5.2
# (rocq-packages.nix + metarocq.nix), without WasmCert or a full CompCert
# proof build:
#
# - CompCert 3.18: only the LGPL-2.1 Clight AST definitions CertiRocq's
#   codegen imports (export/Clightdefs.vo, cfrontend/Csyntax.vo,
#   common/Globalenvs.vo) are compiled (~19 s), with `configure` patched
#   to accept Rocq 9.3 and no MenhirLib required.
# - CertiRocq: built with dune (`-p rocq-certirocq`, `(mode vo)`), dropping
#   the unused Wasm backend and proof-only LambdaANF/Compiler correctness
#   modules so only the executable compiler pipeline and plugin are built.
{ pkgs }:
let
  metarocq = import ./metarocq.nix { inherit pkgs; };
  inherit (metarocq)
    rocq
    rp93
    coq
    equations
    ExtLib
    stdlib
    ;
  ocamlPackages = rocq.rocq-core.ocamlPackages;
  unfreePkgs = import pkgs.path {
    system = pkgs.stdenv.hostPlatform.system;
    config.allowUnfree = true;
  };
  unfreeRp93 = unfreePkgs.rocqPackages_9_3.overrideScope (
    final: prev: {
      rocq-core = rocq.rocq-core;
      stdlib = rocq.stdlib;
    }
  );
  dummyMenhir = pkgs.runCommand "dummy-menhirlib" { } ''
    mkdir -p $out/lib/coq/9.3/user-contrib/MenhirLib
  '';
  compcert =
    (unfreeRp93.callPackage
      (pkgs.path + "/pkgs/development/rocq-modules/compcert")
      {
        version = "3.18";
        MenhirLib = dummyMenhir;
      }
    ).overrideAttrs
      (old: {
        outputs = [
          "out"
          "lib"
        ];
        postPatch = (old.postPatch or "") + ''
          substituteInPlace configure --replace-fail '9.0*|9.1*|9.2*)' '9.0*|9.1*|9.2*|9.3*)'
        '';
        buildPhase = "make depend && make -j$NIX_BUILD_CORES export/Clightdefs.vo cfrontend/Csyntax.vo common/Globalenvs.vo";
        installPhase = ''
          mkdir -p $out $lib/lib/coq/9.3/user-contrib/compcert
          for d in lib common x86_64 x86 aarch64 cfrontend export; do
            mkdir -p $lib/lib/coq/9.3/user-contrib/compcert/$d
            cp -f $d/*.v $d/*.vo $d/*.glob $lib/lib/coq/9.3/user-contrib/compcert/$d/ 2>/dev/null || true
          done
        '';
      });
  compcertLib = compcert.lib;
in
pkgs.stdenv.mkDerivation {
  pname = "rocq-certirocq";
  version = "9.3-d00db36d";
  src = pkgs.fetchFromGitHub {
    owner = "CertiCoq";
    repo = "certicoq";
    rev = "d00db36d36617415fb8ca158a51995b2b318e062";
    hash = "sha256-A0Rk3V1H9OMo69WUwij9mHeV5RQ1tGU8BSGiQxFSGEo=";
  };
  patches = [ ./certirocq-nanofil.patch ];
  nativeBuildInputs = [
    rocq.rocq-core
    coq
    ocamlPackages.ocaml
    ocamlPackages.findlib
    ocamlPackages.dune_3
    pkgs.python3
    pkgs.which
  ];
  propagatedBuildInputs = [
    pkgs.gmp
    ocamlPackages.stdlib-shims
    stdlib
    ExtLib
    equations
    rp93.flocq
    metarocq.erasure-plugin
    metarocq.safechecker-plugin
    compcertLib
  ];
  postPatch = ''
    # Drop unused Wasm backend, vanilla extraction, old CPS, and heavy proof-only files
    rm -rf theories/CodegenWasm theories/ExtractionVanilla theories/LambdaANF/CPS-old plugins/vanilla
    rm -f theories/Compiler/correctness.v \
          theories/Codegen/LambdaANF_to_Clight_correct.v \
          theories/Codegen/tactics.v \
          theories/LambdaBox_to_LambdaANF/anf_correct.v \
          theories/LambdaBox_to_LambdaANF/anf_corresp.v \
          theories/LambdaBox_to_LambdaANF/anf_divergence.v \
          theories/LambdaBox_to_LambdaANF/anf_global.v \
          theories/LambdaBox_to_LambdaANF/anf_toplevel.v \
          theories/LambdaBox_to_LambdaANF/anf_util.v \
          theories/LambdaBox_to_LambdaANF/wf.v \
          theories/LambdaANF/*_correct.v \
          theories/LambdaANF/*_corresp.v \
          theories/LambdaANF/logical_relations.v \
          theories/LambdaANF/logical_relations_cc.v \
          theories/LambdaANF/closure_conversion_util.v \
          theories/LambdaANF/closure_conversion_invariants.v \
          theories/LambdaANF/dead_param_elim_util.v \
          theories/LambdaANF/lambda_lifting_util.v \
          theories/LambdaANF/shrink_cps_toplevel.v \
          theories/LambdaANF/toplevel_theorems.v \
          theories/LambdaANF/bounds.v \
          theories/LambdaANF/freshen.v \
          theories/LambdaANF/rel_comp.v \
          theories/LambdaANF/relations.v \
          theories/LambdaANF/ctx_approx.v \
          theories/LambdaANF/tags.v \
          theories/Libraries/HashMap.v
    # Truncate proof-only sections at the bottom of alpha_conv.v, hoisting.v and inline_letapp.v
    sed -i '31,$d' theories/LambdaANF/alpha_conv.v
    sed -i '105,$d' theories/LambdaANF/hoisting.v
    sed -i '53,$d' theories/LambdaANF/inline_letapp.v
    sed -i 's/LambdaANF\.logical_relations//g; s/logical_relations//g; s/LambdaANF\.closure_conversion_util//g' \
      theories/LambdaANF/alpha_conv.v theories/LambdaANF/hoisting.v theories/LambdaANF/inline_letapp.v
  '';
  buildPhase = ''
    runHook preBuild
    if [ -z "''${ROCQPATH-}" ]; then ROCQPATH=''${COQPATH-}; fi
    unset COQPATH
    export ROCQPATH="${compcertLib}/lib/coq/9.3/user-contrib''${ROCQPATH:+:$ROCQPATH}"
    dune build -p rocq-certirocq -j "$NIX_BUILD_CORES"
    runHook postBuild
  '';
  installPhase = ''
    runHook preInstall
    mkdir -p "$OCAMLFIND_DESTDIR" "$out/lib/coq/9.3/user-contrib"
    dune install --prefix="$out" --libdir "$OCAMLFIND_DESTDIR" rocq-certirocq
    if [ -d "$OCAMLFIND_DESTDIR/coq/user-contrib" ]; then
      cp -r "$OCAMLFIND_DESTDIR/coq/user-contrib/"* "$out/lib/coq/9.3/user-contrib/"
      rm -rf "$OCAMLFIND_DESTDIR/coq"
    fi
    mkdir -p "$out/lib/coq/9.3/user-contrib/CertiRocq/Plugin/runtime"
    cp -f runtime/*.h runtime/*.c \
      "$out/lib/coq/9.3/user-contrib/CertiRocq/Plugin/runtime/"
    cp -r ${compcertLib}/lib/coq/9.3/user-contrib/compcert "$out/lib/coq/9.3/user-contrib/"
    runHook postInstall
  '';
  passthru = {
    inherit
      rocq
      rp93
      coq
      ocamlPackages
      metarocq
      ;
    compcert = compcertLib;
  };
}
