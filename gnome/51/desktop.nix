# See ./default.nix for what this overlay owns.
final: prev: {
  mesa = final.callPackage ./mesa.nix { };
}
