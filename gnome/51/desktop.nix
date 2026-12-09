# See ./default.nix for what this overlay owns.
final: prev: {
  mesa = final.callPackage ./mesa.nix { };

  # Mesa's EGL reads a GBM surface's format through this accessor, as
  # Pizlix's Mesa does; see ./mesa.nix.
  libgbm = prev.libgbm.overrideAttrs (old: {
    patches = (old.patches or [ ]) ++ [ ./patches/libgbm-surface-format.patch ];
  });
}
