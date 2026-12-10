# This file defines the host-side development tools and shells used on macOS
# and Linux machines that run git hooks and release scripts without building
# Fil-C locally.
{
  nixpkgs,
  nanofilSfiFor ? pkgs: import ../nanofil/nix/sfi.nix { inherit pkgs; },
}:
let
  # What scripts/git-hooks and scripts/ship run, so that they work
  # without nix develop.
  devtoolsFor =
    pkgs:
    pkgs.buildEnv {
      name = "filnix-devtools";
      paths = with pkgs; [
        treefmt
        nixfmt
        actionlint
        shellcheck
        python3
        git
      ];
    };

  devShellFor =
    pkgs: projeny:
    pkgs.mkShell {
      name = "filnix-dev";
      packages = with pkgs; [
        # Nix development tools
        nixfmt
        treefmt
        nixd
        nil

        projeny
        python3

        # General development tools
        git
        direnv
        nix-direnv
      ];

      shellHook = ''
        git config core.hooksPath scripts/git-hooks
      '';
    };

  # Fil-C is Linux-only, but Macs still run the git hooks and scripts/ship
  # (which builds through a Linux builder or the publisher host), so they
  # get the host tools those need and the default dev shell.
  hostTools =
    system:
    let
      pkgs = import nixpkgs { inherit system; };
      projeny = pkgs.callPackage ../packages/projeny.nix { };
    in
    {
      packages.${system} = {
        inherit projeny;
        devtools = devtoolsFor pkgs;
        nanofil-sfi = nanofilSfiFor pkgs;
      };
      formatter.${system} = pkgs.nixfmt;
      devShells.${system}.default = devShellFor pkgs projeny;
    };
in
{
  inherit devtoolsFor devShellFor hostTools;
}
