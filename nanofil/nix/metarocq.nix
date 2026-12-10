# MetaRocq (9.1 branch, commit e1985d07, with the verified λ□
# optimizations in Erasure/Optimizations) ported to nanofil's pinned
# Rocq 9.3.0 and stdlib 9.2.0 (rocq-packages.nix) via metarocq-rocq93.patch.
# Built in one Dune pass so CertiRocq shares the exact same Rocq 9.3.0
# and OCaml 5.5.2 toolchain as the rest of nanofil.
{ pkgs }:
let
  rocq = import ./rocq-packages.nix { inherit pkgs; };
  rp93 = pkgs.rocqPackages_9_3.overrideScope (
    final: prev: {
      rocq-core = rocq.rocq-core;
      stdlib = rocq.stdlib;
      # rocq-core is configured with -native-compiler ondemand, so stdlib
      # ships .vo objects without prebuilt .cmxs native modules.
      equations = prev.equations.overrideAttrs (old: {
        postPatch = (old.postPatch or "") + ''
          find theories -name dune -exec sed -i 's/(rocq.theory/(rocq.theory (mode vo)/g' {} +
        '';
      });
    }
  );
  inherit (rp93)
    coq
    equations
    ExtLib
    stdlib
    ;
  lib = pkgs.lib;
  ocamlPackages = rocq.rocq-core.ocamlPackages;

  corePackages = [
    "rocq-metarocq-utils"
    "rocq-metarocq-common"
    "rocq-metarocq-template"
    "rocq-metarocq-pcuic"
    "rocq-metarocq-template-pcuic"
    "rocq-metarocq-safechecker"
    "rocq-metarocq-erasure"
  ];

  all = rp93.mkCoqDerivation {
    pname = "metarocq";
    version = "9.3-e1985d07";
    src = pkgs.fetchFromGitHub {
      owner = "MetaRocq";
      repo = "metarocq";
      rev = "e1985d078620e275079a908fe7596a462a5bc281";
      hash = "sha256-CnmuyM2Dy5g+HE/3Efa+0ykJu/Z82KW1qvlinC6wSKE=";
    };
    patches = [ ./metarocq-rocq93.patch ];
    useDune = true;
    mlPlugin = true;
    nativeBuildInputs = [
      rocq.rocq-core
      ocamlPackages.dune_3
    ];
    propagatedBuildInputs = [
      equations
      ExtLib
      stdlib
      ocamlPackages.zarith
      ocamlPackages.stdlib-shims
    ];
    postPatch = ''
      find theories -name dune -exec sed -i 's/(rocq.theory/(rocq.theory (mode vo)/g' {} +
    '';
    buildPhase = ''
      runHook preBuild
      export ROCQPATH="''${ROCQPATH:+$ROCQPATH:}''${COQPATH-}"
      unset COQPATH
      dune build -p ${lib.concatStringsSep "," corePackages} -j "$NIX_BUILD_CORES"
      runHook postBuild
    '';
    installPhase = ''
      runHook preInstall
      mkdir -p "$OCAMLFIND_DESTDIR" "$out/lib/coq/${coq.coq-version}"
      dune install --prefix="$out" --libdir "$OCAMLFIND_DESTDIR" ${lib.concatStringsSep " " corePackages}
      mv "$OCAMLFIND_DESTDIR/coq/user-contrib" "$out/lib/coq/${coq.coq-version}/user-contrib"
      rm -rf "$OCAMLFIND_DESTDIR/coq"
      runHook postInstall
    '';
  };
in
{
  inherit
    rocq
    rp93
    coq
    equations
    ExtLib
    stdlib
    all
    ;
  utils = all;
  common = all;
  template-rocq = all;
  pcuic = all;
  template-pcuic = all;
  safechecker = all;
  erasure = all;
  safechecker-plugin = all;
  erasure-plugin = all;
}
