{
  pkgs ? import (builtins.fetchTree (builtins.fromJSON (
    builtins.readFile ../../flake.lock
  )).nodes.nixpkgs.locked) { },
}:
let
  # The campaign's outputs do not reference the compiler at run time.
  filcc = import ../../toolchain.nix { inherit pkgs; };
in
pkgs.symlinkJoin {
  name = "filnix-publish-cache";
  paths = [
    (pkgs.writeShellApplication {
      name = "filnix-publish-cache";
      runtimeInputs = [
        pkgs.python3
        pkgs.cachix
        pkgs.awscli2
      ];
      text = ''
        export PATH=/nix/var/nix/profiles/default/bin:$PATH
        exec python3 ${../../scripts/publish-cache.py} --extra-root ${filcc} "$@"
      '';
    })
    # Hands everything main advertises to the publisher above.
    (pkgs.writeShellApplication {
      name = "filnix-watch-main-cache";
      runtimeInputs = [ pkgs.python3 ];
      text = ''
        export PATH=/nix/var/nix/profiles/default/bin:$PATH
        exec python3 ${../../scripts/watch-main-cache.py} /opt/filnix-cache/bin/filnix-publish-cache "$@"
      '';
    })
  ];
}
