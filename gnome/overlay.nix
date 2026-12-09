# The GNOME 46 desktop on the staging toolchain, after Filip's Pizlix.
#
# Nixpkgs 26.11 ships GNOME 51, but filnix's GLib, GTK 4 and Pango ports are
# at the GNOME 46 level, and Pizlix runs GNOME 46 under Fil-C. So this
# overlay pins the desktop to Pizlix's versions and applies Pizlix's
# patches, which are extracted from upstream deluge into ./patches. It is
# applied only to legacyPackages.pkgsFilcGnome; the release package set and
# its ports are unaffected.
final: prev: {
  # Pizlix's libdrm patch passes buffer pointers through DRM ioctls by way
  # of a pointer table, since the kernel hands them back as integers.
  libdrm = prev.libdrm.overrideAttrs (old: {
    patches = (old.patches or [ ]) ++ [ ../ports/patch/libdrm-2.4.122.patch ];
  });

  mesa = final.callPackage ./mesa.nix { };
}
