# Apply shared fixes before checked fixes so each checked recipe can use
# the result of the shared recipe through prev.
recipe: final: prev:
let
  inherit (prev) lib;
  ports = import ../ports {
    inherit lib;
    pkgs = final;
  };
  packages = lib.filterAttrs (
    name: type:
    type == "directory" && builtins.pathExists (./. + "/${name}/${recipe}")
  ) (builtins.readDir ./.);
in
lib.mapAttrs (
  name: _:
  let
    steps = import (./. + "/${name}/${recipe}") { inherit ports final prev; };
  in
  ports.applySpec final prev.${name} (ports.for name steps)
) packages
