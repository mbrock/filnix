# GNOME Shell 51, the desktop's user interface, written in JavaScript on
# gjs 1.90 and drawn by mutter 51.
#
# The patch (./patches/gnome-shell-51.1.patch) carries forward the parts of
# Pizlix's GNOME Shell 46 patch that a NixOS system still needs: an optional
# evolution-data-server, no ELF self-introspection, and the GType hash in
# St. It also makes glycin optional, falling back to GdkPixbuf in process.
# This build has glycin (./glycin.nix), so wallpapers decode in glycin's
# loader processes, which run unsandboxed under Fil-C. Nixpkgs' own patches add the store
# paths of tools that the shell runs and make its D-Bus services wrappable.
#
# The shell is linked with -enable-filc-jit because it draws through Mesa's
# llvmpipe. NetworkManager, the camera monitor (PipeWire), the portal
# helper (WebKitGTK), the extensions tool and the documentation are left
# out; a VM gets its network from QEMU.
{
  lib,
  stdenv,
  fetchurl,
  path,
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
  gnome-settings-daemon,
  gsettings-desktop-schemas,
  polkit,
  at-spi2-core,
  libxml2,
  systemd,
  gdk-pixbuf,
  librsvg,
  accountsservice,
  geoclue2,
  libgweather,
  ibus,
  upower,
  gdm,
  gnome-autoar,
  libglycin,
  glycin-loaders,
  json-glib,
  shared-mime-info,
  atk,
  cairo,
  pango,
  harfbuzz,
  pixman,
  graphene,
  libglvnd,
  libgbm,
  wayland,
  libxkbcommon,
  lcms2,
  libpulseaudio,
  libsoup_3,
  libgudev,
  gst_all_1,
}:
let
  nixpkgsShell = "${path}/pkgs/by-name/gn/gnome-shell";
in
stdenv.mkDerivation (finalAttrs: {
  pname = "gnome-shell";
  version = "51.1";

  src = fetchurl {
    url = "mirror://gnome/sources/gnome-shell/${lib.versions.major finalAttrs.version}/gnome-shell-${finalAttrs.version}.tar.xz";
    hash = "sha256-wesI2WUaVn7V2bJ5E3HxiY5lfPRedeHYit77q4B5d9Y=";
  };

  patches = [
    ./patches/gnome-shell-51.1.patch
    (replaceVars "${nixpkgsShell}/fix-paths.patch" {
      glib_compile_schemas = "${glib.dev}/bin/glib-compile-schemas";
      gsettings = "${glib.bin}/bin/gsettings";
    })
    "${nixpkgsShell}/shew-gir-path.patch"
    "${nixpkgsShell}/wrap-services.patch"
    "${nixpkgsShell}/icon-theme-directory-identity.patch"
    "${nixpkgsShell}/greeter-logo-size.patch"
  ];

  # The D-Bus services start with the gjs that runs on the target, not the
  # one meson finds on the build machine.
  postPatch = ''
    patchShebangs --build src/data-to-c.py build-aux/generate-app-list.py
    substituteInPlace meson.build \
      --replace-fail "gjs = find_program('gjs')" "gjs = find_program('${lib.getBin gjs}/bin/gjs')"
    rm -f man/gnome-shell.1
    rm data/theme/gnome-shell-{light,dark}.css
  '';

  env.NIX_CFLAGS_LINK = "-enable-filc-jit";

  mesonFlags = [
    (lib.mesonBool "networkmanager" false)
    (lib.mesonBool "camera_monitor" false)
    (lib.mesonBool "portal_helper" false)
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
    gnome-settings-daemon
    gsettings-desktop-schemas
    polkit
    at-spi2-core
    libxml2
    systemd
    gdk-pixbuf
    librsvg
    json-glib

    # mutter's pkg-config files require these.
    atk
    cairo
    pango
    harfbuzz
    pixman
    graphene
    libglvnd
    libgbm
    wayland
    libxkbcommon
    lcms2

    # The volume control in the top bar.
    libpulseaudio

    # The shell's JavaScript imports these typelibs at run time.
    libsoup_3
    accountsservice
    geoclue2
    libgweather
    ibus
    upower
    libgudev

    # misc/dependencies.js imports Gdm even outside the login screen.
    gdm
    # ui/init.js imports GnomeAutoar, which extension installs unpack with.
    gnome-autoar
    # ui/background.js decodes wallpapers through glycin's Gly typelib.
    libglycin

    # The screencast service imports Gst.
    gst_all_1.gstreamer
    gst_all_1.gst-plugins-base
  ];

  preInstall = ''
    # gnome-shell carries GSettings schema overrides for mutter.
    schemadir="$out/share/glib-2.0/schemas"
    mkdir -p "$schemadir"
    cp "${glib.getSchemaPath mutter}/org.gnome.mutter.gschema.xml" "$schemadir"
  '';

  preFixup = ''
    gappsWrapperArgs+=(
      # Lets GLib's content-type sniffing load the theme's PNG textures.
      --prefix XDG_DATA_DIRS : "${shared-mime-info}/share"
      # glycin finds its loader programs here.
      --prefix XDG_DATA_DIRS : "${glycin-loaders}/share"
    )
  '';

  postFixup = ''
    # The D-Bus services need the same typelibs as the shell.
    for svc in org.gnome.ScreenSaver org.gnome.Shell.Extensions org.gnome.Shell.Notifications org.gnome.Shell.Screencast; do
      [ -e $out/share/gnome-shell/$svc ] && wrapGApp $out/share/gnome-shell/$svc
    done
  '';

  passthru.mozillaPlugin = "/lib/mozilla/plugins";

  meta = {
    description = "GNOME 51's user interface on Fil-C";
    homepage = "https://gitlab.gnome.org/GNOME/gnome-shell";
    license = lib.licenses.gpl2Plus;
    platforms = lib.platforms.linux;
  };
})
