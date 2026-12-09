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

  # mutter hands its GBM surface to eglCreateWindowSurface as an
  # EGLNativeWindowType, which Khronos' header makes an integer on Linux; the
  # pointer reaches Mesa with no capability. Pizlix's Mesa patch makes the
  # native handles pointers, and libglvnd, which dispatches EGL on NixOS,
  # needs the same header.
  libglvnd = prev.libglvnd.overrideAttrs (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace include/EGL/eglplatform.h --replace-fail \
        'typedef khronos_uintptr_t EGLNativePixmapType;
      typedef khronos_uintptr_t EGLNativeWindowType;' \
        'typedef void *EGLNativePixmapType;
      typedef void *EGLNativeWindowType;'
    '';
  });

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

  # GTK 4 draws with GL, which here is Mesa's llvmpipe, and llvmpipe compiles
  # shaders with Fil-C's LLVM JIT. The runtime allows the JIT only in
  # programs linked with -enable-filc-jit. As Pizlix does, the flag goes on
  # each GTK 4 application rather than on GTK, so this is GTK 4 rebuilt for
  # its demo programs (gtk4-widget-factory, gtk4-demo), in their own package.
  gtk4-demos = final.gtk4.overrideAttrs (old: {
    pname = "gtk4-demos";
    env = (old.env or { }) // {
      NIX_CFLAGS_LINK = "-enable-filc-jit";
    };
  });

  gnome-session = final.callPackage ./gnome-session.nix { };

  gdm = final.callPackage ./gdm.nix { };

  # GDM plays its login sounds through libcanberra. Its GStreamer backend
  # pulls in orc, whose documentation tools want a target clang, and its GTK
  # module asks for an X11 GTK 3; neither exists here. Sounds go through
  # PulseAudio and ALSA, and the GTK module uses this set's Wayland GTK 3,
  # which Nixpkgs' patch for non-X11 displays already supports.
  libcanberra =
    (prev.libcanberra.override { gtk3-x11 = final.gtk3; }).overrideAttrs
      (old: {
        buildInputs = builtins.filter (
          p: !(final.lib.hasPrefix "gst" (p.pname or ""))
        ) old.buildInputs;
        configureFlags = old.configureFlags ++ [ "--disable-gstreamer" ];
        # Pizlix's patch takes the GTK 3 module's X11 code out where GDK has
        # no X11 backend.
        patches = old.patches ++ [ ./patches/libcanberra-0.30.patch ];
      });

  # xdg-screensaver talks to D-Bus through Perl's Net::DBus, whose XS code
  # keeps each DBusMessage pointer in a Perl integer and casts it back.
  # The pointer then has no capability, and Fil-C stops the module's own
  # tests at the first message. Nothing in the GNOME session calls
  # xdg-screensaver, so xdg-utils gets a Net::DBus whose tests are skipped
  # until the module is ported.
  xdg-utils = prev.xdg-utils.override {
    perlPackages = prev.perlPackages // {
      NetDBus = prev.perlPackages.NetDBus.overrideAttrs { doCheck = false; };
    };
  };

  # Icon and cursor themes are data, so they come from the build machine's
  # package set, as the fonts do. Adwaita also gives mutter its cursors.
  adwaita-icon-theme = final.buildPackages.adwaita-icon-theme;
  hicolor-icon-theme = final.buildPackages.hicolor-icon-theme;

  # The NixOS GDM module adds the control center to the greeter's data path
  # only for its accessibility icon. The control center is not ported yet.
  gnome-control-center =
    final.runCommand "gnome-control-center-unavailable" { }
      ''
        mkdir -p $out/share
      '';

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

  # librsvg is Rust: Pizlix's 2.58.3, built by a Fil-C rustc (./rust.nix).
  librsvg = final.callPackage ./librsvg.nix { };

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

  # gjs 1.80 imports the GioUnix and GLibUnix namespaces, whose typelibs
  # GLib 2.80 builds itself. Filnix's GLib is built without introspection,
  # so ./gir holds the two GIR files from Nixpkgs 24.05's native GLib 2.80.2,
  # with their library paths replaced, compiled here against this set's GLib.
  glib-unix-typelibs =
    final.runCommand "glib-unix-typelibs-2.80"
      {
        nativeBuildInputs = [ final.buildPackages.gobject-introspection ];
      }
      ''
        mkdir -p $out/lib/girepository-1.0 $out/share/gir-1.0
        for gir in ${./gir}/*.gir; do
          name=$(basename $gir .gir)
          sed 's|@glib@|${final.glib.out}|g' $gir > $out/share/gir-1.0/$name.gir
          g-ir-compiler --includedir=${final.gobject-introspection.dev}/share/gir-1.0 \
            --includedir=$out/share/gir-1.0 \
            $out/share/gir-1.0/$name.gir -o $out/lib/girepository-1.0/$name.typelib
        done
      '';

  # GNOME Shell reads gnome-settings-daemon's settings (touchscreen, power,
  # media keys) and refuses to build its panel without them. The daemon
  # itself pulls in colord, libwacom and CUPS, so until it is ported this
  # installs only its schemas, generated as its data/meson.build does.
  gnome-settings-daemon-schemas =
    let
      version = "46.0";
      name = "gnome-settings-daemon-schemas-${version}";
    in
    final.runCommand name
      {
        src = final.fetchurl {
          url = "mirror://gnome/sources/gnome-settings-daemon/46/gnome-settings-daemon-${version}.tar.xz";
          hash = "sha256-C5oPZPoYqOfgm0yVo/dU+gM8LNvS3DVwHwYYVywcs9c=";
        };
        nativeBuildInputs = [ final.buildPackages.glib.dev ];
      }
      ''
        tar xf $src --strip-components=2 gnome-settings-daemon-${version}/data
        dir=$out/share/gsettings-schemas/${name}/glib-2.0/schemas
        mkdir -p $dir
        for f in *.gschema.xml.in; do
          [ $f = org.gnome.settings-daemon.plugins.wwan.gschema.xml.in ] && continue
          sed 's/@GETTEXT_PACKAGE@/gnome-settings-daemon/g' $f > $dir/''${f%.in}
        done
        glib-mkenums --comments '<!-- @comment@ -->' --fhead '<schemalist>' \
          --vhead '  <@type@ id="org.gnome.settings-daemon.@EnumName@">' \
          --vprod '    <value nick="@valuenick@" value="@valuenum@"/>' \
          --vtail '  </@type@>' --ftail '</schemalist>' gsd-enums.h \
          > $dir/org.gnome.settings-daemon.enums.xml
        glib-compile-schemas --strict $dir
      '';

  spidermonkey_115 = final.callPackage ./mozjs.nix { };

  gjs = final.callPackage ./gjs.nix { };

  # WebKitGTK with the GTK 4 API, for Epiphany. It shapes text with
  # HarfBuzz's ICU backend; Nixpkgs' harfbuzzFull would also pull in its
  # Python test tools as Fil-C packages.
  webkitgtk_6_0 = final.callPackage ./webkitgtk.nix {
    harfbuzz = final.harfbuzz.override { withIcu = true; };
  };

  # libadwaita 1.5 reads release notes in its about dialog through
  # AppStream. AppStream's compose library, which only builds metadata for
  # software centres, pulls in vips and through it Rust image codecs.
  appstream = prev.appstream.overrideAttrs (old: {
    buildInputs = builtins.filter (
      d:
      !(builtins.elem (d.pname or "") [
        "cairo"
        "pango"
        "vips"
      ])
    ) old.buildInputs;
    mesonFlags = map (
      f: if f == "-Dcompose=true" then "-Dcompose=false" else f
    ) old.mesonFlags;
  });

  # AppStream reads YAML through libfyaml, whose BLAKE3 hashing has
  # hand-written SIMD assembly; the portable target uses the C code only.
  libfyaml = prev.libfyaml.overrideAttrs (old: {
    configureFlags = (old.configureFlags or [ ]) ++ [
      "--enable-portable-target"
    ];
  });

  libadwaita = final.callPackage ./libadwaita.nix { };

  # Pizlix's libportal patch keeps once-initialised GTypes and the portal
  # bus name in pointer-typed statics.
  libportal = prev.libportal.overrideAttrs (old: {
    patches = (old.patches or [ ]) ++ [ ./patches/libportal-0.9.1.patch ];
  });

  epiphany = final.callPackage ./epiphany.nix { };
}
