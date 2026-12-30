# This file defines the per-system flake packages and runnable apps for Filnix,
# sharing distribution bundles and site builds without duplicate evaluation.
{
  self,
  nixpkgs,
  nixlib,
  system,
  devtoolsFor,
  set,
}:
let
  inherit (set)
    pkgs
    filcc
    filcc-staging
    pkgsFilc
    php84_25
    pkgsFilcStaging
    sarcasm
    sarcasm-prolog
    zstd-sarcasm
    projeny
    runfilc
    optfil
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
    site-swipl
    nanofil-sfi
    ;

  php-dist = import ../packages/php-dist { inherit pkgs pkgsFilc; };
  php84_25-dist = import ../packages/php-dist {
    inherit pkgs pkgsFilc;
    base = php84_25;
  };
  php85-staging-dist = import ../packages/php-dist {
    inherit pkgs;
    pkgsFilc = pkgsFilcStaging;
    base = pkgsFilcStaging.php85;
    suffix = "-staging";
  };
  bind-dist = import ../packages/bind-dist { inherit pkgs pkgsFilc; };
  bind-staging-dist = import ../packages/bind-dist {
    inherit pkgs;
    pkgsFilc = pkgsFilcStaging;
    suffix = "-staging";
  };
  site = import ../packages/site {
    inherit pkgs nixpkgs;
    filcc = filcc-staging;
    filnix = self;
    swipl = site-swipl;
  };
in
{
  packages =
    nixlib.optionalAttrs (system == "x86_64-linux") {
      ftlc = pkgs.callPackage ../packages/ftlc.nix { };
      ftlc-tools = pkgs.callPackage ../packages/ftlc-tools.nix {
        inherit (self.packages.${system}) ftlc;
        inherit (self.legacyPackages.${system}) pkgsFtlcChecked pkgsFtlcCheckedSmall;
      };
      ftlc-ptr = pkgs.callPackage ../compiler/ftlc/checked/compiler.nix {
        inherit (self.packages.${system}) ftlc;
        inherit filcc-staging;
      };
      ftlc-moppe = pkgs.callPackage ../experiments/ftlc-moppe {
        inherit (self.packages.${system}) ftlc-ptr;
      };
      ftlc-demo-lua = self.packages.${system}.ftlc-ptr.lua;
      ftlc-demo-sqlite = self.packages.${system}.ftlc-ptr.sqlite;
      ftlc-demo-bzip2 = self.packages.${system}.ftlc-ptr.bzip2;
      ftlc-demo-zlib = self.packages.${system}.ftlc-ptr.zlib;
      ftlc-demo-zstd = self.packages.${system}.ftlc-ptr.zstd;
      ftlc-demo-sbase = self.packages.${system}.ftlc-ptr.sbase;
      ftlc-filc = pkgs.callPackage ../experiments/ftlc-nanofil/compiler.nix {
        inherit (self.packages.${system}) ftlc;
        inherit filcc-staging;
      };
      libnanofil = import ../nanofil/nix/libnanofil.nix {
        inherit pkgs;
        inherit (self.checks.${system}) nanofil-anf-lib;
      };

      # The base Fil-C NixOS as a compressed qcow2, and a VM that
      # boots it (nixos/image.nix).
      nixos-image = nixosImage.image;
      nixos-vm = nixosImage.vm;
      # Its EC2 variant as a VHD, which .github/workflows/ami.yml imports.
      nixos-ami = self.nixosConfigurations.amazon.config.system.build.ami;
    }
    // {
      default = filcc;
      baseline = baseline.baseline;
      # Fil-C, runtime and native ELF files in a closure (docs/nixos.md).
      filc-audit = pkgs.writeShellApplication {
        name = "filc-audit";
        runtimeInputs = [
          pkgs.binutils-unwrapped
          pkgs.findutils
        ];
        text = builtins.readFile ../lib/filc-audit.sh;
      };
      baseline-shell = baseline.shell;
      inherit
        filcc
        filcc-staging
        projeny
        sarcasm
        sarcasm-prolog
        zstd-sarcasm
        nanofil-sfi
        php-dist
        php84_25-dist
        php85-staging-dist
        bind-dist
        bind-staging-dist
        optfil
        site
        site-swipl
        ;
      inherit (sarcasm) minilute;
      inherit (pkgsFilc) openssl-sarcasm;
      # Vulnerable PHP for reproductions, never the default or :latest.
      inherit php84_25;
      php84_25-docker = import ../packages/php-dist/docker.nix {
        inherit pkgs;
        dist = php84_25-dist;
      };
      # Experimental: opcache's JIT, compiled through C (docs/php.md).
      php-jit = pkgsFilc.php84-jit;
      # Native against Fil-C PHP 8.5 on real applications (bench/php).
      php-bench = import ../bench/php { inherit pkgs pkgsFilc pkgsFilcStaging; };
      # PHP 8.5 with the same JIT, on the staging toolchain.
      php85-jit = pkgsFilcStaging.php85-jit;
      php74-dist = import ../packages/php-dist {
        inherit pkgs pkgsFilc;
        php = pkgsFilc.php74.withExtensions (
          { enabled, all }:
          enabled
          ++ (with all; [
            bz2
            shmop
            sysvmsg
            sysvshm
          ])
        );
      };
      filroot = import ../packages/filroot { inherit pkgs optfil; };
      # The site's nanofil playground, built with the staging toolchain;
      # ship publishes it so Pages does not rebuild staging clang.
      site-play = site.play;
      php-docker = import ../packages/php-dist/docker.nix {
        inherit pkgs;
        dist = php-dist;
      };
      bind-docker = import ../packages/bind-dist/docker.nix {
        inherit pkgs;
        dist = bind-dist;
      };
      # The PostgreSQL server with -fzmark-shared (docs/zmark-shared.md),
      # staging only; the campaign builds it (scripts/ci-outputs.txt).
      postgresql-staging-zmark = pkgsFilcStaging.postgresql_18;
      php85-staging-docker = import ../packages/php-dist/docker.nix {
        inherit pkgs;
        dist = php85-staging-dist;
      };
      bind-staging-docker = import ../packages/bind-dist/docker.nix {
        inherit pkgs;
        dist = bind-staging-dist;
      };
      inherit
        libei
        libei_27
        libei_28
        ;

      inherit filc-world-shell;
      inherit (virt) filc-nspawn filc-qemu filc-docker;
      inherit (demo)
        lighttpd-demo
        ttyd-emacs-demo
        lua-with-stuff
        python-with-stuff
        python-web-demo
        perl-demos
        perl-with-stuff
        libei-ping-demo
        sinatra-demo
        ;

      push-baseline = pkgs.writeShellApplication {
        name = "filc-push-baseline";
        runtimeInputs = [
          pkgs.nix
          pkgs.cachix
          pkgs.coreutils
          (pkgs.writeScriptBin "filc-verify-cache" (
            "#!${pkgs.python3}/bin/python3\n"
            + builtins.readFile ../scripts/verify-cache.py
          ))
        ];
        text = builtins.readFile ../scripts/push-baseline.sh;
      };

      devtools = devtoolsFor pkgs;

      push-filcc = pkgs.writeShellScriptBin "push-filcc" ''
        ${pkgs.cachix}/bin/cachix push filc ${filcc}
      '';

      push-pkg = pkgs.writeShellScriptBin "push-pkg" ''
        for pkg in "$@"; do
          ${pkgs.cachix}/bin/cachix push filc $(${pkgs.nix}/bin/nix build .#"$pkg" --print-out-paths --no-link)
        done
      '';

      inherit runfilc;

      inherit (emacs-safe) filc-emacs;
      emacs30 = pkgsFilc.emacs30;
      emacs = emacs-safe.filc-emacs;
      emacs-unsafe = emacs-unsafe.filc-emacs;
    };

  apps = virt.apps // {
    zstd-sarcasm = {
      type = "app";
      program = "${zstd-sarcasm.bin}/bin/zstd";
    };
    baseline = {
      type = "app";
      program = "${baseline.shell}/bin/filc-baseline-shell";
    };
    openssl-sarcasm = {
      type = "app";
      program = "${pkgsFilc.openssl-sarcasm.bin}/bin/openssl";
    };
    filcc = {
      type = "app";
      program = "${filcc}/bin/clang";
    };
    filcc-staging = {
      type = "app";
      program = "${filcc-staging}/bin/clang";
    };

    "filc++" = {
      type = "app";
      program = "${filcc}/bin/clang++";
    };
    "filc++-staging" = {
      type = "app";
      program = "${filcc-staging}/bin/clang++";
    };
  };
}
