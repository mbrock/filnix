{
  description = "Fil-C wrapped as a Nix stdenv";

  inputs = {
    # Modified nixpkgs with Fil-C cross-compilation support
    # filc-26.11-release: the gnufilc0 ABI commits on nixos-26.11 dd3cfcaf.
    nixpkgs.url = "github:lessrest/filnixpkgs/e63b0a23269986c74f22d6833d633a8bd70db9de";
    nixpkgs.flake = false;
    # For the example finix machine and its test (finix/demo.nix). The last
    # revision before finix required finit 5; filnix's Nixpkgs has finit 4.17.
    finix.url = "github:finix-community/finix/9fafdc3f091e963585a0dd4df028d58c2d66d815";
    finix.flake = false;
  };

  outputs =
    {
      self,
      nixpkgs,
      finix,
      ...
    }:
    let
      nixlib = import "${nixpkgs}/lib";
      host = import ./flake/host-tools.nix { inherit nixpkgs; };
      inherit (host) devtoolsFor devShellFor hostTools;

      # System-independent outputs (overlay, NixOS/finix modules and machines)
      # live outside perSystem so no removeAttrs stripping is needed.
      x86Set = import ./flake/pkgs.nix {
        inherit self nixpkgs nixlib;
        system = "x86_64-linux";
      };
      mkPkgsFtlcChecked =
        args:
        import ./flake/fil-ftlc.nix (
          {
            inherit nixpkgs;
            inherit (x86Set) pkgs filcc-staging;
          }
          // args
        );
      systemsOut = import ./flake/systems.nix {
        inherit
          self
          nixpkgs
          finix
          nixlib
          ;
        x86Pkgs = x86Set.pkgs;
      };

      perSystem =
        system:
        let
          set =
            if system == "x86_64-linux" then
              x86Set
            else
              import ./flake/pkgs.nix {
                inherit
                  self
                  nixpkgs
                  nixlib
                  system
                  ;
              };
          inherit (set)
            pkgs
            filcc
            stagingSources
            filcc-staging
            projeny
            mkPkgsFilc
            pkgsFilc
            mkPkgsFilcSystem
            pkgsFilcSystem
            pkgsFilcStaging
            pkgsFilcGnome
            pkgsFilcGnome51
            filc-world-shell
            rubyWithGem
            ;
          pipewireDiag = import ./tests/pipewire.nix { inherit pkgs pkgsFilc filcc; };
          pkgOut = import ./flake/packages.nix {
            inherit
              self
              nixpkgs
              nixlib
              system
              devtoolsFor
              set
              ;
          };
        in
        {
          lib.${system} = {
            queryPackage = import ./scripts/query-package.nix pkgs;
            inherit mkPkgsFilc mkPkgsFilcSystem;
            # The native Nixpkgs that a Fil-C system's exceptions come from.
            nativePackages = pkgs;
            # Fil-C docs, pass and runtime at the pin, for reading
            # (lib/sources.nix): nix build .#lib.x86_64-linux.filc-ref-src
            filc-ref-src = (import ./lib/sources.nix { inherit pkgs; }).filc-ref-src;
            filc-staging-ref-src = stagingSources.filc-ref-src;
            # checks.nanofil with arguments, such as { shard = "2/6"; } or
            # { withTrealla = true; } (.github/workflows/nanofil.yml).
            nanofil-check =
              args:
              import ./nanofil/nix/check.nix (
                {
                  inherit pkgs;
                  filcc = filcc-staging;
                }
                // args
              );
            # checks.nanofil-backend-full in parts, { full = true; part = 2; }
            # (.github/workflows/nanofil-backend.yml).
            nanofil-backend-check =
              args:
              import ./nanofil/nix/backend.nix (
                {
                  inherit pkgs;
                  filcc = filcc-staging;
                }
                // args
              );
            # Unsupported ports and known release gaps stay strict and opt-in,
            # outside the ordinary passing contract of flake check.
            diagnostics = {
              inherit (pipewireDiag) pipewire;
              pipewire-runtime = pipewireDiag.runtime;
              release-fork-known-gaps = import ./tests/fork-regressions.nix {
                inherit pkgsFilc;
                suite = "release-known-gaps";
              };
            };
          };

          checks.${system} = import ./flake/checks.nix {
            inherit
              self
              finix
              nixlib
              system
              set
              ;
          };

          # Export the full cross-compiled package sets.
          legacyPackages.${system} = {
            inherit
              pkgsFilc
              pkgsFilcStaging
              pkgsFilcGnome
              pkgsFilcGnome51
              pkgsFilcSystem
              ;
            # A package set, not a derivation; .#rubyWithGem.<gem> still works.
            inherit rubyWithGem;
            # NixOS VM tests of Fil-C systems; see tests/nixos/default.nix.
            nixosTests = import ./tests/nixos {
              inherit pkgs pkgsFilc;
              filcModule = self.nixosModules.default;
              filnix = self;
            };
          };

          packages.${system} = pkgOut.packages;
          apps.${system} = pkgOut.apps;
          formatter.${system} = pkgs.nixfmt;

          devShells.${system} = {
            default = devShellFor pkgs projeny;

            # Full Fil-C compilation environment (opt-in with 'nix develop .#world').
            world = filc-world-shell;

            # Incremental Fil-C LLVM hacking; see docs/llvm-dev.md.
            filc-llvm = import ./shells/filc-llvm.nix { inherit pkgs; };
            filc-llvm-staging = import ./shells/filc-llvm.nix {
              inherit pkgs;
              sources = stagingSources;
            };
          };
        };
    in
    nixlib.foldl' nixlib.recursiveUpdate { } [
      systemsOut
      {
        lib.x86_64-linux = {
          inherit mkPkgsFtlcChecked;
          mkPkgsFilFtlc = mkPkgsFtlcChecked;
        };
        legacyPackages.x86_64-linux = rec {
          pkgsFtlc = import ./flake/ftlc.nix { inherit nixpkgs; };
          pkgsFtlcChecked = mkPkgsFtlcChecked { };
          pkgsFtlcCheckedSmall = mkPkgsFtlcChecked { collector = "small"; };
          pkgsFilFtlc = pkgsFtlcChecked;
          pkgsFilFtlcSmall = pkgsFtlcCheckedSmall;
        };
      }
      (hostTools "aarch64-darwin")
      (hostTools "x86_64-darwin")
      (perSystem "aarch64-linux")
      (perSystem "x86_64-linux")
    ];
}
