# Checked-FTLC-specific ports applied on top of ftlc-ports. Each directory
# names a target Nixpkgs attribute.
final: prev:
let
  inherit (prev) lib;
  ports = import ../ports {
    inherit lib;
    pkgs = final;
  };
  packages = lib.filterAttrs (_: type: type == "directory") (builtins.readDir ./.);
in
lib.mapAttrs (
  name: _:
  let
    steps = import (./. + "/${name}") { inherit ports final prev; };
  in
  ports.applySpec final prev.${name} (ports.for name steps)
) packages
