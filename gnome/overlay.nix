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

  # mutter needs xkbcommon-x11; the release port turns X11 off.
  # Its Xvfb tests list themselves with __start_/__stop_ section symbols,
  # which Fil-C does not provide, so they are not built.
  libxkbcommon = prev.libxkbcommon.overrideAttrs (old: {
    mesonFlags = map (
      f: if f == "-Denable-x11=false" then "-Denable-x11=true" else f
    ) old.mesonFlags;
    postPatch = (old.postPatch or "") + ''
      substituteInPlace meson.build \
        --replace-fail "# TODO: version range?" "x11_xvfb_test_dep = disabler()"
    '';
  });

  mesa = final.callPackage ./mesa.nix { };

  # mutter and the shell 46 read GNOME 46's settings keys.
  gsettings-desktop-schemas = prev.gsettings-desktop-schemas.overrideAttrs {
    version = "46.1";
    src = final.fetchurl {
      url = "mirror://gnome/sources/gsettings-desktop-schemas/46/gsettings-desktop-schemas-46.1.tar.xz";
      hash = "sha256-m4gQFDemlY6+a72BLkm78dCcxmcBHkFVWdhH6HBGimE=";
    };
  };

  mutter = final.callPackage ./mutter.nix { };

  gnome-shell = final.callPackage ./gnome-shell.nix { };

  # GNOME Shell needs libgnome-desktop-4 and gcr 4; Pizlix's patches add
  # their symbol maps' pizlonated names.
  gnome-desktop = prev.gnome-desktop.overrideAttrs (old: {
    version = "44.5";
    src = final.fetchurl {
      url = "mirror://gnome/sources/gnome-desktop/44/gnome-desktop-44.5.tar.xz";
      hash = "sha256-IOCZWm46A+jBAmxaJ7w/Reaf/MOSrXQ9yrYQelQdIy8=";
    };
    patches = (old.patches or [ ]) ++ [ ./patches/gnome-desktop-44.5.patch ];
  });

  gcr_4 = prev.gcr_4.overrideAttrs (old: {
    version = "4.3.0";
    src = final.fetchurl {
      url = "mirror://gnome/sources/gcr/4.3/gcr-4.3.0.tar.xz";
      hash = "sha256-w+6HKOQ2SwOX9DX6IPkvkBqxOdKyZPTgWdZ7PA9DzTY=";
    };
    patches = (old.patches or [ ]) ++ [ ./patches/gcr-4.3.0.patch ];
  });

  # libsecret's tests run the build machine's gjs and Python against the
  # Fil-C library's typelib, which does not work in a cross build.
  libsecret = prev.libsecret.overrideAttrs { doCheck = false; };

  # Only libei's tests need protobuf, whose version script the Fil-C
  # driver cannot parse. Pizlix builds libei without tests too.
  libei = prev.libei.overrideAttrs (old: {
    buildInputs = builtins.filter (
      d:
      !(builtins.elem (d.pname or "") [
        "protobuf"
        "protobuf-c"
      ])
    ) old.buildInputs;
    mesonFlags = (old.mesonFlags or [ ]) ++ [ "-Dtests=disabled" ];
  });

  # mutter needs colord. Its scanner support pulls in v4l-utils, whose
  # <linux/videodev2.h> union the staging compiler refuses; GNOME in a VM
  # has no scanners.
  colord = prev.colord.overrideAttrs (old: {
    mesonFlags = map (
      f: if f == "-Dsane=true" then "-Dsane=false" else f
    ) old.mesonFlags;
    buildInputs = builtins.filter (
      d: (d.pname or "") != "sane-backends"
    ) old.buildInputs;
  });

  # librsvg is Rust, and this toolchain has no Fil-C Rust yet. GTK apps'
  # wrapGAppsHook3/4 propagate the target set's librsvg as an SVG loader, so
  # every graphical package would build rustc. Until the Rust port lands,
  # librsvg is an empty package: SVG icons do not load, and a package that
  # really links librsvg fails to find it rather than building Rust.
  librsvg = final.runCommand "librsvg-unavailable" {
    outputs = [
      "out"
      "dev"
    ];
  } "mkdir -p $out $dev";

  # geoclue's modem sources pull in ModemManager and libqmi; a VM has no
  # modem, and Nixpkgs already turns these sources off on Darwin.
  geoclue2 = prev.geoclue2.overrideAttrs (old: {
    buildInputs = builtins.filter (
      d: (d.pname or "") != "modemmanager"
    ) old.buildInputs;
    mesonFlags = old.mesonFlags ++ [
      "-D3g-source=false"
      "-Dcdma-source=false"
      "-Dmodem-gps-source=false"
    ];
  });

  # upower's tests and installed tests use python-dbusmock, which reaches
  # bluez, whose <linux/uhid.h> union the staging compiler refuses.
  upower = prev.upower.overrideAttrs (old: {
    doCheck = false;
    buildInputs = builtins.filter (
      d: !(final.lib.hasPrefix "python3" (d.name or ""))
    ) old.buildInputs;
  });

  # Nixpkgs' NixOS patch adds bare "return;" to D-Bus handlers that return
  # gboolean since 26.27, which clang rejects; TRUE means "handled", as the
  # error reply already went out. The symbol map must also export the
  # pizlonated_ aliases that the daemon and g-ir-scanner link against.
  accountsservice = prev.accountsservice.overrideAttrs (old: {
    postPatch = (old.postPatch or "") + ''
      sed -i '/without users.mutableUsers");/{n;s/return;/return TRUE;/}' \
        src/daemon.c src/user.c
      substituteInPlace src/libaccountsservice/symbol.map \
        --replace-fail 'act_*;' 'act_*; pizlonated*;'
    '';
  });

  # GNOME Shell needs only the IBus library and typelib. Pizlix also builds
  # ibus without its UI, tools and dictionaries. GType is a pointer under
  # Fil-C, so a signal flag cannot be ORed into it directly. Its Vala
  # bindings, simple engine and command-line tools cannot find the new ibus
  # GIR in a cross build, and the shell uses none of them.
  ibus = (prev.ibus.override { libOnly = true; }).overrideAttrs (old: {
    configureFlags = old.configureFlags ++ [
      "--disable-vala"
      "--disable-engine"
    ];
    # The version check runs the ibus tool, which is not built.
    doInstallCheck = false;
    postPatch = (old.postPatch or "") + ''
      sed -i '/^\ttools \\$/d' Makefile.am
      substituteInPlace src/ibusconfig.c --replace-fail \
        'G_TYPE_VARIANT | G_SIGNAL_TYPE_STATIC_SCOPE' \
        '(GType) ((uintptr_t) G_TYPE_VARIANT | (uintptr_t) G_SIGNAL_TYPE_STATIC_SCOPE)'
      substituteInPlace bus/inputcontext.c --replace-fail \
        'G_TYPE_STRING | G_SIGNAL_TYPE_STATIC_SCOPE' \
        '(GType) ((uintptr_t) G_TYPE_STRING | (uintptr_t) G_SIGNAL_TYPE_STATIC_SCOPE)'
    '';
  });

  # libgweather's enum template keeps a GType in a gsize; GType is a pointer
  # under Fil-C, so it uses the pointer once-init pair, as the gudev port does.
  libgweather = prev.libgweather.overrideAttrs (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace libgweather/gweather-enum-types.c.tmpl \
        --replace-fail 'static gsize g_define_enum_type' 'static GType g_define_enum_type' \
        --replace-fail 'g_once_init_enter (' 'g_once_init_enter_pointer (' \
        --replace-fail 'g_once_init_leave (' 'g_once_init_leave_pointer ('
    '';
  });

  spidermonkey_115 = final.callPackage ./mozjs.nix { };

  gjs = final.callPackage ./gjs.nix { };
}
