# Fixes to Nixpkgs 26.11 packages that a Fil-C GNOME desktop needs whatever
# GNOME version it runs: the GNOME 46 set (./overlay.nix) and the GNOME 51
# set (./51/overlay.nix) both apply this overlay first. Nothing here pins a
# GNOME version.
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
        # libtool relinks the GTK 3 module against libcanberra-gtk3.so while
        # a parallel install relinks that library in place, so the module
        # can read a half-written file.
        enableParallelInstalling = false;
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

  # Pizlix's libportal patch keeps once-initialised GTypes and the portal
  # bus name in pointer-typed statics.
  libportal = prev.libportal.overrideAttrs (old: {
    patches = (old.patches or [ ]) ++ [ ./patches/libportal-0.9.1.patch ];
  });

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
}
