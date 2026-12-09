# mutter 46.9, the Wayland compositor and window manager under GNOME Shell.
#
# Pizlix's patch (projects/mutter.projeny on deluge) mostly fixes code that
# treats a GType as an integer: signal types ORed with a flag bit, switches
# on a GType, and once-initialised enum types. It also drops cogl's CPU
# feature assembly. mutter draws through Mesa's llvmpipe, which compiles
# shaders with the runtime's LLVM JIT, so its programs are linked with
# -enable-filc-jit.
#
# The build is Wayland only, as in Pizlix: no Xwayland, GLX, remote
# desktop (PipeWire), sound, Wacom tablets or sysprof. Unlike Pizlix it
# keeps systemd, since NixOS starts the session through systemd units.
{
  lib,
  stdenv,
  fetchurl,
  buildPackages,
  pkgsBuildBuild,
  meson,
  ninja,
  pkg-config,
  gettext,
  desktop-file-utils,
  libxcvt,
  wayland-scanner,
  gobject-introspection,
  glib,
  gtk4,
  cairo,
  pango,
  fribidi,
  harfbuzz,
  graphene,
  atk,
  json-glib,
  gsettings-desktop-schemas,
  libdrm,
  mesa,
  libglvnd,
  libei,
  libgudev,
  libinput,
  systemd,
  colord,
  lcms2,
  pixman,
  wayland,
  wayland-protocols,
  libxkbcommon,
  xkeyboard_config,
  libICE,
  libX11,
  libXcomposite,
  libXcursor,
  libXdamage,
  libXext,
  libXfixes,
  libXi,
  libXtst,
  libxkbfile,
  libXrender,
  libxcb,
  libXrandr,
  libXinerama,
  libXau,
}:
stdenv.mkDerivation (finalAttrs: {
  pname = "mutter";
  version = "46.9";

  outputs = [
    "out"
    "dev"
  ];

  src = fetchurl {
    url = "mirror://gnome/sources/mutter/46/mutter-46.9.tar.xz";
    hash = "sha256-tQcf9i/AYNPrOclf1U/xrM1GAHVtcgX3R6JNceDqZCk=";
  };

  patches = [ ./patches/mutter-46.9.patch ];

  # Nixpkgs enables every auto feature; Mesa and GNOME pick their own.
  mesonAutoFeatures = "auto";

  mesonFlags = [
    (lib.mesonBool "xwayland" false)
    (lib.mesonBool "glx" false)
    (lib.mesonBool "egl_device" false)
    (lib.mesonBool "wayland_eglstream" false)
    (lib.mesonBool "remote_desktop" false)
    (lib.mesonBool "profiler" false)
    (lib.mesonEnable "libdisplay_info" false)
    (lib.mesonBool "libgnome_desktop" false)
    (lib.mesonBool "sound_player" false)
    (lib.mesonBool "startup_notification" false)
    (lib.mesonBool "libwacom" false)
    (lib.mesonBool "sm" false)
    (lib.mesonBool "systemd" true)
    (lib.mesonBool "introspection" true)
    (lib.mesonBool "docs" false)
    (lib.mesonBool "tests" false)
    (lib.mesonBool "installed_tests" false)
  ];

  # Every program linked here may load llvmpipe.
  env.NIX_CFLAGS_LINK = "-enable-filc-jit";

  # Install udev rules into our own tree.
  PKG_CONFIG_UDEV_UDEVDIR = "${placeholder "out"}/lib/udev";

  depsBuildBuild = [
    buildPackages.stdenv.cc
    pkgsBuildBuild.pkg-config
  ];

  nativeBuildInputs = [
    meson
    ninja
    pkg-config
    gettext
    desktop-file-utils
    libxcvt
    wayland-scanner
    buildPackages.python3
    gobject-introspection
    glib
  ];

  buildInputs = [
    cairo
    pango
    fribidi
    atk
    harfbuzz
    json-glib
    gsettings-desktop-schemas
    libdrm
    mesa
    libglvnd
    libei
    libgudev
    libinput
    systemd
    colord
    lcms2
    pixman
    wayland
    wayland-protocols
    gtk4
    libICE
    libX11
    libXcomposite
    libXcursor
    libXdamage
    libXext
    libXfixes
    libXi
    libXtst
    libxkbfile
    xkeyboard_config
    libxkbcommon
    libXrender
    libxcb
    libXrandr
    libXinerama
    libXau
  ];

  propagatedBuildInputs = [
    glib
    graphene
  ];

  postPatch = ''
    patchShebangs src/backends/native/gen-default-modes.py
  '';

  postInstall = ''
    ${buildPackages.glib.dev}/bin/glib-compile-schemas "$out/share/glib-2.0/schemas"
  '';

  passthru.libdir = "${finalAttrs.finalPackage}/lib/mutter-14";

  meta = {
    description = "GNOME 46's window manager, ported to Fil-C by Pizlix";
    homepage = "https://gitlab.gnome.org/GNOME/mutter";
    license = lib.licenses.gpl2Plus;
    platforms = lib.platforms.linux;
  };
})
