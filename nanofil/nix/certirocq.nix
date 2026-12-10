# CertiRocq (https://github.com/CertiCoq/certicoq), Rocq's verified
# compiler from Gallina through MetaRocq erasure and LambdaANF to
# C. certirocq-anf.nix adds the λANF tap for the λANF lowering gate
# (docs/lambda-anf.md); it was first built for a C build of the
# Gallina backend (docs/gallina-backend.md, M8).
#
# Pinned to upstream `main` (commit 2d6b30d8, including `-O 2` λANF
# optimizations and `-O 3` verified MetaRocq λ□ optimizations) and built
# against nanofil's single pinned Rocq 9.3.0 + stdlib 9.2.0 + OCaml 5.5.2
# (rocq-packages.nix + metarocq.nix), without WasmCert or a full CompCert
# proof build:
#
# - CompCert 3.18: only the LGPL-2.1 Clight AST and behavior definitions
#   CertiRocq's compiler imports (export/Clightdefs.vo, cfrontend/Csyntax.vo,
#   common/Globalenvs.vo, common/Behaviors.vo) are compiled (~20 s), with
#   `configure` patched to accept Rocq 9.3 and no MenhirLib required.
# - CertiRocq: built with dune (`-p rocq-certirocq`, `(mode vo)`),
#   restricting theories/dune to the 73 modules imported by the executable
#   compiler pipeline and plugin and dropping the unused Wasm/vanilla
#   backends (certirocq-nanofil.patch).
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
        buildPhase = "make depend && make -j$NIX_BUILD_CORES export/Clightdefs.vo cfrontend/Csyntax.vo common/Globalenvs.vo common/Behaviors.vo";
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
  version = "9.3-2d6b30d8";
  src = pkgs.fetchFromGitHub {
    owner = "CertiCoq";
    repo = "certicoq";
    rev = "2d6b30d883ce55dc6c48f73b8b9737c3c0805b12";
    hash = "sha256-RavYK3EWkRmbsSpqFD7qTUEbD71fPXVHbkcCOeLh63Q=";
  };
  patches = [
    ./certirocq-nanofil.patch
  ];
  nativeBuildInputs = [
    rocq.rocq-core
    coq
    ocamlPackages.ocaml
    ocamlPackages.findlib
    ocamlPackages.dune_3
    pkgs.pkg-config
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
    metarocq.all
    compcertLib
  ];
  postPatch = ''
    rm -rf theories/CodegenWasm plugins/cplugin plugins/plugin_compcert
  '';
  buildPhase = ''
    runHook preBuild
    export ROCQPATH="''${ROCQPATH:+$ROCQPATH:}''${COQPATH-}"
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
