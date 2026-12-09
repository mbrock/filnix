# See ./default.nix for what this overlay owns.
final: prev: {
  # Mesa 24.1.5 from the GNOME 46 set stands in until Mesa 26.3 is ported
  # (gnome-51-mesa); mutter 51 builds against it.
  mesa = final.callPackage ../mesa.nix { };

  mutter = final.callPackage ./mutter.nix { };
}
