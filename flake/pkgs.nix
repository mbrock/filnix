# This file builds the per-system Fil-C toolchains, cross-compiled Nixpkgs
# package sets, and shared helper derivations that flake checks and packages
# reuse.
{
  self,
  nixpkgs,
  nixlib,
  system,
}:
let
  pkgs = import nixpkgs { inherit system; };

  filcc = import ../toolchain.nix { inherit pkgs; };
  stagingSources = import ../lib/sources.nix {
    inherit pkgs;
    variant = "staging";
  };
  filcc-staging = import ../toolchain.nix {
    inherit pkgs;
    sources = stagingSources;
  };
  sarcasm = import ../packages/sarcasm.nix { inherit pkgs; };
  sarcasm-prolog = import ../packages/sarcasm-prolog.nix {
    inherit pkgs filcc;
    trealla = pkgsFilc.trealla;
  };
  zstd-sarcasm = import ../ports/zstd-sarcasm.nix {
    inherit pkgs;
    zstd = pkgsFilc.zstd;
  };
  projeny = pkgs.callPackage ../packages/projeny.nix { };
  runfilc = import ../tools/runfilc.nix { inherit pkgs filcc; };

  # The Fil-C package set. blockRustGo marks unported Rust and Go packages
  # broken (lib/block-rust-go.nix); crossOverlays apply after the ports.
  mkPkgsFilc =
    {
      staging ? false,
      blockRustGo ? false,
      crossOverlays ? [ ],
      permittedInsecurePackages ? [ ],
      checkedStdenv ? null,
    }:
    let
      cc = if staging then filcc-staging else filcc;
      checked = checkedStdenv != null;
    in
    import nixpkgs {
      localSystem = system;
      crossSystem =
        if checked then
          {
            inherit system;
            isStatic = true;
            isFtlcChecked = true;
          }
        else
          {
            config = "${pkgs.stdenv.hostPlatform.parsed.cpu.name}-unknown-linux-gnufilc0";
          };
      config.permittedInsecurePackages = permittedInsecurePackages;
      # Nixpkgs 26.11 marks GTK 2 broken to announce its removal; it
      # still builds, natively and for Fil-C.
      config.problems.handlers."gtk+".broken = "ignore";
      config.replaceCrossStdenv =
        if checked then
          checkedStdenv
        else
          { buildPackages, baseStdenv }:
          let
            stdenv = baseStdenv.override {
              inherit cc;
            };
          in
          if blockRustGo then
            import ../lib/block-rust-go.nix {
              inherit (buildPackages) lib stdenvAdapters;
            } stdenv
          else
            stdenv;
      crossOverlays =
        nixlib.optional (!checked) (final: prev: { gnufilc0 = cc; })
        ++ [ (import ../ports/overlay.nix pkgs) ]
        # The Rust bridge emits Fil-C objects, not FTLC source archives.
        ++ nixlib.optional (!checked && system == "x86_64-linux") (
          import ../ports/fil-rust.nix {
            inherit pkgs filcc-staging;
          }
        )
        # tzdata's now.ck compares zones from the build date on, so
        # 2026c fails it from 2026-11-01 (Vancouver and Phoenix agree from
        # then). It lints the data, not zic or zdump; run the rest.
        ++ [
          (final: prev: {
            tzdata = prev.tzdata.overrideAttrs { checkTarget = "check_mild back.ck"; };
          })
        ]
        ++ crossOverlays;

      overlays = [
        (import ../ports/build-tools.nix)
      ];
    };

  pkgsFilc = mkPkgsFilc { };

  # The package set of a whole Fil-C system (lib/filc-system.nix):
  # Unported Rust and Go refused, and the native exceptions taken from a
  # native Nixpkgs, the built-in ones for `os` and those `native`
  # picks from it.
  mkPkgsFilcSystem =
    {
      os,
      native ? _: { },
      nativePackages ? pkgs,
      nativeNix ? true,
      staging ? false,
      overlays ? [ ],
    }:
    let
      builtin = nixlib.filterAttrs (
        name: e: nixlib.elem os e.os && (name != "nix" || nativeNix)
      ) (import ../lib/native-exceptions.nix system);
    in
    mkPkgsFilc {
      inherit staging;
      blockRustGo = true;
      crossOverlays = [
        (
          final: prev:
          nixlib.mapAttrs (name: _: nativePackages.${name}) builtin
          // native nativePackages
        )
      ]
      ++ overlays;
    };

  # Shared by every system that adds no exceptions of its own.
  pkgsFilcSystem = nixlib.genAttrs [ "nixos" "finix" ] (
    os: mkPkgsFilcSystem { inherit os; }
  );

  # Explicit reproduction outputs only; pkgsFilc.php84_25 itself stays marked
  # insecure unless the caller opts in.
  php84_25 = pkgsFilc.php84_25.overrideAttrs (old: {
    meta = removeAttrs old.meta [ "knownVulnerabilities" ];
  });

  optfil = import ../packages/optfil {
    inherit
      pkgs
      pkgsFilc
      filcc
      sarcasm
      ;
  };

  # On staging, the PostgreSQL server marks its main segment with
  # zmark_shared and is built with -fzmark-shared (docs/zmark-shared.md).
  # Release systems still refuse it (lib/block-rust-go.nix).
  pkgsFilcStaging = mkPkgsFilc {
    staging = true;
    crossOverlays = [
      (final: prev: {
        postgresql_18 = prev.postgresql_18.overrideAttrs (old: {
          patches = old.patches ++ [ ../patches/postgresql-filc-zmark-shared.patch ];
          env = old.env // {
            CFLAGS = old.env.CFLAGS + " -fzmark-shared";
          };
        });
      })
    ];
  };

  # The GNOME 46 desktop (gnome/overlay.nix) as a whole NixOS
  # system's package set. Staging only: llvmpipe needs the runtime's
  # LLVM JIT.
  pkgsFilcGnome = mkPkgsFilcSystem {
    os = "nixos";
    staging = true;
    overlays = [
      (import ../gnome/common.nix)
      (import ../gnome/overlay.nix)
      (import ../gnome/media.nix)
    ];
  };

  # The GNOME 51 desktop that Nixpkgs 26.11 ships (gnome/51), being
  # ported; it replaces pkgsFilcGnome once its VM tests pass.
  pkgsFilcGnome51 = mkPkgsFilcSystem {
    os = "nixos";
    staging = true;
    overlays = import ../gnome/51;
  };

  filc-shell-stuff = import ../shells/world.nix {
    inherit
      pkgs
      filcc
      runfilc
      ;
    ports = pkgsFilc;
  };

  filc-world-shell = filc-shell-stuff.filc-world-shell;
  baseline = import ../shells/baseline.nix {
    inherit
      pkgs
      filcc
      sarcasm
      projeny
      ;
    ports = pkgsFilc;
  };

  virt = import ../virt.nix {
    inherit pkgs filcc;
    ports = pkgsFilc;
    inherit (filc-shell-stuff) world-pkgs;
  };

  emacs-safe = import ../emacs/emacs.nix {
    inherit pkgs pkgsFilc;
  };

  emacs-unsafe = import ../emacs/emacs.nix {
    inherit pkgs;
    pkgsFilc = pkgs;
  };

  makeLibei =
    erlang: pkgsFilc.callPackage ../packages/libei.nix { inherit erlang; };
  libei = makeLibei pkgs.erlang;
  libei_27 = makeLibei pkgs.erlang_27;
  libei_28 = makeLibei pkgs.erlang_28;

  demo = import ../demo.nix {
    inherit
      pkgs
      pkgsFilc
      filcc
      libei
      ;
    filc-emacs = emacs-safe.filc-emacs;
  };

  nixosImage = import ../nixos/image.nix {
    inherit pkgs;
    inherit (self.nixosConfigurations.base) config;
  };

  # Ruby with individual gems for testing - auto-generated for all available gems.
  rubyWithGem = pkgs.lib.mapAttrs (
    name: _: pkgsFilc.ruby.withPackages (ps: [ ps.${name} ])
  ) pkgsFilc.rubyPackages;

  # The site's SWI-Prolog 10, which nixpkgs does not have; ship
  # publishes it so the Pages build substitutes it.
  site-swipl = import ../nanofil/web/play/swipl.nix { inherit pkgs; };

  # Proof-certified SFI soundness proofs and extracted ELF64 verifier.
  nanofil-sfi = import ../nanofil/nix/sfi.nix { inherit pkgs; };
in
{
  inherit
    pkgs
    filcc
    stagingSources
    filcc-staging
    sarcasm
    sarcasm-prolog
    zstd-sarcasm
    projeny
    runfilc
    mkPkgsFilc
    pkgsFilc
    mkPkgsFilcSystem
    pkgsFilcSystem
    php84_25
    optfil
    pkgsFilcStaging
    pkgsFilcGnome
    pkgsFilcGnome51
    filc-shell-stuff
    filc-world-shell
    baseline
    virt
    emacs-safe
    emacs-unsafe
    libei
    libei_27
    libei_28
    demo
    nixosImage
    rubyWithGem
    site-swipl
    nanofil-sfi
    ;
}
