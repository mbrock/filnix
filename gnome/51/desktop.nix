# See ./default.nix for what this overlay owns.
final: prev: {
  mesa = final.callPackage ./mesa.nix { };

  # Mesa's EGL reads a GBM surface's format through this accessor, as
  # Pizlix's Mesa does; see ./mesa.nix.
  libgbm = prev.libgbm.overrideAttrs (old: {
    patches = (old.patches or [ ]) ++ [ ./patches/libgbm-surface-format.patch ];
  });

  mutter = final.callPackage ./mutter.nix { };

  # The symbol maps must also export the pizlonated_ aliases that callers
  # link against. GNOME 51 dropped gnome-rr, whose GType fix Pizlix's 44.5
  # patch also carried, and added gnome-qr, whose map needs the same export.
  gnome-desktop = prev.gnome-desktop.overrideAttrs (old: {
    patches = (old.patches or [ ]) ++ [ ./patches/gnome-desktop-51.0.patch ];
  });

  # Pizlix's gcr 4.3 patch, which exports the pizlonated_ aliases, applies
  # unchanged to 4.4.
  # That patch also hides the private egg helpers, so that each library
  # keeps its own secure-memory pool. gcr 4.4's gck tests call those helpers
  # through the uninstalled test library and so no longer link; they are not
  # built, and a cross build would not run them anyway.
  gcr_4 = prev.gcr_4.overrideAttrs (old: {
    patches = (old.patches or [ ]) ++ [ ../patches/gcr-4.3.0.patch ];
    postPatch = (old.postPatch or "") + ''
      substituteInPlace gck/meson.build \
        --replace-fail "foreach _test : gck_test_names" "foreach _test : []"
    '';
  });

  # GNOME 51's settings daemon has no X11 or GTK 3 code left to port; it
  # needs only options. A VM has no modem, Wi-Fi or printers, so
  # NetworkManager, ModemManager and CUPS are left out, and there is no
  # Xwayland.
  gnome-settings-daemon = prev.gnome-settings-daemon.overrideAttrs (old: {
    buildInputs = builtins.filter (
      d:
      !(builtins.elem (d.pname or "") [
        "modemmanager"
        "networkmanager"
        "cups"
        "libx11"
        "libxfixes"
      ])
    ) old.buildInputs;
    mesonFlags = old.mesonFlags ++ [
      (final.lib.mesonBool "network_manager" false)
      (final.lib.mesonBool "wwan" false)
      (final.lib.mesonBool "cups" false)
      (final.lib.mesonBool "xwayland" false)
    ];
  });
}
