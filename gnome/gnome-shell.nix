# GNOME Shell 46.9, the desktop's user interface, written in JavaScript on
# gjs and drawn by mutter.
#
# Pizlix's patch makes evolution-data-server, GDM, librsvg and parental
# controls optional imports in the shell's JavaScript, and fixes the GType
# arithmetic and pointer casts in its C library. Nixpkgs 24.05's own patches
# for GNOME Shell 46 add the store paths of tools that the shell runs and
# make its D-Bus services wrappable.
#
# The shell is linked with -enable-filc-jit because it draws through Mesa's
# llvmpipe. NetworkManager, the camera monitor, the extensions app and tool,
# and the documentation are left out; a VM gets its network from QEMU.
{
  lib,
  stdenv,
  fetchurl,
  replaceVars,
  buildPackages,
  pkgsBuildBuild,
  meson,
  ninja,
  pkg-config,
  gettext,
  perl,
  sassc,
  desktop-file-utils,
  libxslt,
  gobject-introspection,
  wrapGAppsHook4,
  glib,
  gjs,
  mutter,
  gtk4,
  gcr_4,
  gnome-desktop,
  gsettings-desktop-schemas,
  polkit,
  at-spi2-core,
  libxml2,
  libX11,
  systemd,
  gdk-pixbuf,
  accountsservice,
  geoclue2,
  libgweather,
  ibus,
  upower,
  json-glib,
  shared-mime-info,
  unzip,
  atk,
  cairo,
  pango,
  harfbuzz,
  pixman,
  graphene,
  libglvnd,
  wayland,
  libXfixes,
  libXi,
  libpulseaudio,
  glib-unix-typelibs,
  libsoup_3,
  gnome-settings-daemon-schemas,
  gst_all_1,
}:
stdenv.mkDerivation (finalAttrs: {
  pname = "gnome-shell";
  version = "46.9";

  src = fetchurl {
    url = "mirror://gnome/sources/gnome-shell/46/gnome-shell-46.9.tar.xz";
    hash = "sha256-EguYX7nNuJqWJgoD1jeZax62l5q4Kt+k6DTnh3+zbRY=";
  };

  patches = [
    ./patches/gnome-shell-46.9.patch
    (replaceVars ./patches/gnome-shell-46-nixpkgs-fix-paths.patch {
      glib_compile_schemas = "${glib.dev}/bin/glib-compile-schemas";
      gsettings = "${glib.bin}/bin/gsettings";
      # GNOME's keyboard layout viewer is not packaged here.
      tecla = "tecla";
      unzip = "${lib.getBin unzip}/bin/unzip";
    })
    ./patches/gnome-shell-46-nixpkgs-shew-gir-path.patch
    ./patches/gnome-shell-46-nixpkgs-wrap-services.patch
    ./patches/gnome-shell-46-nixpkgs-greeter-logo-size.patch
  ];

  # The D-Bus services start with the gjs that runs on the target, not the
  # one meson finds on the build machine.
  postPatch = ''
    patchShebangs --build src/data-to-c.py meson/generate-stylesheets.py meson/check-version.py
    substituteInPlace meson.build \
      --replace-fail "find_program('gjs')" "find_program('${lib.getBin gjs}/bin/gjs')"
    rm data/theme/gnome-shell-{light,dark}.css
  '';

  env.NIX_CFLAGS_LINK = "-enable-filc-jit";

  mesonFlags = [
    (lib.mesonBool "networkmanager" false)
    (lib.mesonBool "camera_monitor" false)
    (lib.mesonBool "extensions_app" false)
    (lib.mesonBool "extensions_tool" false)
    (lib.mesonBool "systemd" true)
    (lib.mesonBool "tests" false)
    (lib.mesonBool "man" false)
    (lib.mesonBool "gtk_doc" false)
  ];

  depsBuildBuild = [
    buildPackages.stdenv.cc
    pkgsBuildBuild.pkg-config
  ];

  nativeBuildInputs = [
    meson
    ninja
    pkg-config
    gettext
    perl
    sassc
    desktop-file-utils
    libxslt.bin
    buildPackages.python3
    gobject-introspection
    glib
    wrapGAppsHook4
  ];

  buildInputs = [
    glib
    gjs
    mutter
    gtk4
    gcr_4
    gnome-desktop
    gsettings-desktop-schemas
    polkit
    at-spi2-core
    libxml2
    libX11
    systemd
    gdk-pixbuf
    json-glib

    # mutter's pkg-config files require these.
    atk
    cairo
    pango
    harfbuzz
    pixman
    graphene
    libglvnd
    wayland
    libXfixes
    libXi

    # The volume control in the top bar.
    libpulseaudio

    # The shell's JavaScript imports these typelibs at run time.
    glib-unix-typelibs
    libsoup_3
    accountsservice
    geoclue2
    libgweather
    ibus
    upower

    # The screencast service imports Gst and looks up pipewiresrc. Without
    # PipeWire (broken under Fil-C) or mutter's remote desktop API, it
    # reports that screencasts are unsupported instead of failing to start.
    gst_all_1.gstreamer
  ];

  preFixup = ''
    gappsWrapperArgs+=(
      # Lets GLib's content-type sniffing load the theme's PNG textures.
      --prefix XDG_DATA_DIRS : "${shared-mime-info}/share"
      # The panel and the power and media-key menus read these settings.
      --prefix XDG_DATA_DIRS : "${gnome-settings-daemon-schemas}/share/gsettings-schemas/${gnome-settings-daemon-schemas.name}"
    )
  '';

  postFixup = ''
    # The D-Bus services need the same typelibs as the shell.
    for svc in org.gnome.ScreenSaver org.gnome.Shell.Notifications org.gnome.Shell.Screencast; do
      wrapGApp $out/share/gnome-shell/$svc
    done
  '';

  passthru.mozillaPlugin = "/lib/mozilla/plugins";

  meta = {
    description = "GNOME 46's user interface, ported to Fil-C by Pizlix";
    homepage = "https://gitlab.gnome.org/GNOME/gnome-shell";
    license = lib.licenses.gpl2Plus;
    platforms = lib.platforms.linux;
  };
})
