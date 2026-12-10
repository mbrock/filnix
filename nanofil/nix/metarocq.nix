# MetaRocq (9.3 branch) built against nanofil's pinned Rocq 9.3.0 and
# stdlib 9.2.0 (rocq-packages.nix), so CertiRocq shares the exact same
# Rocq and OCaml 5.5.2 toolchain as the rest of nanofil.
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

  src = pkgs.fetchFromGitHub {
    owner = "MetaRocq";
    repo = "metarocq";
    rev = "1e7e0c8d8f7ece44be1a151073c091c30508cb2b";
    hash = "sha256-P0d+Ws8SSFznJiUzR2XgHXbkgvsI+dlr9weHGfiWjy0=";
  };

  packages = {
    "utils" = [ ];
    "common" = [ "utils" ];
    "template-rocq" = [ "common" ];
    "pcuic" = [ "common" ];
    "safechecker" = [ "pcuic" ];
    "template-pcuic" = [
      "template-rocq"
      "pcuic"
    ];
    "erasure" = [
      "safechecker"
      "template-pcuic"
    ];
    "safechecker-plugin" = [
      "template-pcuic"
      "safechecker"
    ];
    "erasure-plugin" = [
      "template-pcuic"
      "erasure"
    ];
  };

  template-rocq = metarocq_ "template-rocq";

  metarocq_ =
    package:
    let
      metarocq-deps = map metarocq_ packages.${package};
      pkgpath = "./${package}";
    in
    rp93.mkCoqDerivation {
      pname = "metarocq-${package}";
      version = "9.3-1e7e0c8d";
      inherit src;
      mlPlugin = true;
      propagatedBuildInputs = [
        equations
        ExtLib
        stdlib
        coq.ocamlPackages.zarith
        coq.ocamlPackages.stdlib-shims
      ]
      ++ metarocq-deps;

      patchPhase = ''
        patchShebangs ./configure.sh
        patchShebangs ./template-rocq/update_plugin.sh
        patchShebangs ./template-rocq/gen-src/to-lower.sh
        patchShebangs ./safechecker-plugin/clean_extraction.sh
        patchShebangs ./erasure-plugin/clean_extraction.sh
        echo "CAMLFLAGS+=-w -60 # Unused module" >> ./safechecker/Makefile.plugin.local
        sed -i -e 's/mv $i $newi;/mv $i tmp; mv tmp $newi;/' \
          ./template-rocq/gen-src/to-lower.sh \
          ./safechecker-plugin/clean_extraction.sh \
          ./erasure-plugin/clean_extraction.sh
      '';

      configurePhase = ''
        touch ${pkgpath}/metarocq-config
      ''
      +
        lib.optionalString
          (lib.elem package [
            "erasure"
            "template-pcuic"
            "safechecker-plugin"
            "erasure-plugin"
          ])
          ''
            echo "-I ${template-rocq}/lib/coq/${coq.coq-version}/user-contrib/MetaRocq/Template/" > ${pkgpath}/metarocq-config
          '';

      preBuild = ''
        cd ${pkgpath}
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
    ;
  utils = metarocq_ "utils";
  common = metarocq_ "common";
  template-rocq = template-rocq;
  pcuic = metarocq_ "pcuic";
  template-pcuic = metarocq_ "template-pcuic";
  safechecker = metarocq_ "safechecker";
  erasure = metarocq_ "erasure";
  safechecker-plugin = metarocq_ "safechecker-plugin";
  erasure-plugin = metarocq_ "erasure-plugin";
}
