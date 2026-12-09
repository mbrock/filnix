# mutter 51, the Wayland compositor and window manager under GNOME Shell 51.
#
# The patch is Pizlix's mutter 46.9 patch carried forward: it mostly fixes
# code that treats a GType as an integer (signal types ORed with a flag bit,
# switches on a GType, once-initialised enum types), drops cogl's CPU
# feature assembly, and coalesces queued pointer motion so that a slow
# compositor does not build an unbounded backlog. mutter draws through
# Mesa's llvmpipe, which compiles shaders with the runtime's LLVM JIT, so
# its programs are linked with -enable-filc-jit.
#
# mutter 51 no longer has an X11 session, and this build is Wayland only:
# no Xwayland, remote desktop (PipeWire), sound, Wacom tablets, sysprof or
# development kit. Nixpkgs' recipe enables all of them.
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
  gnome-desktop,
  libdrm,
  libdisplay-info,
  mesa,
  libgbm,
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
}:
stdenv.mkDerivation (finalAttrs: {
  pname = "mutter";
  version = "51.1";

  outputs = [
    "out"
    "dev"
  ];

  src = fetchurl {
    url = "mirror://gnome/sources/mutter/${lib.versions.major finalAttrs.version}/mutter-${finalAttrs.version}.tar.xz";
    hash = "sha256-DTEdh5AdvLlFGPuJME/r4whSzl2KS++p+H6Fxo7O794=";
  };

  patches = [
    ./patches/mutter-51.1.patch
    # Upstream bug: terminate_with_error keeps its GError, but the GIR said
    # transfer none, so gjs handed over the GError its JS wrapper still
    # owned, and the wrapper freed it again when collected.
    ./patches/mutter-terminate-with-error-transfer-full.patch
  ];

  mesonAutoFeatures = "auto";

  mesonFlags = [
    (lib.mesonBool "xwayland" false)
    (lib.mesonBool "remote_desktop" false)
    (lib.mesonBool "profiler" false)
    (lib.mesonBool "libgnome_desktop" true)
    (lib.mesonBool "sound_player" false)
    (lib.mesonBool "startup_notification" false)
    (lib.mesonBool "libwacom" false)
    (lib.mesonBool "introspection" true)
    (lib.mesonBool "docs" false)
    (lib.mesonBool "bash_completion" false)
    (lib.mesonEnable "devkit" false)
    (lib.mesonEnable "tests" false)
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
    # rst2man, for the man pages mutter 51 always builds.
    buildPackages.python3Packages.docutils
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
    gnome-desktop
    libdrm
    libdisplay-info
    mesa
    libgbm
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
    xkeyboard_config
    libxkbcommon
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

  passthru.libdir = "${finalAttrs.finalPackage}/lib/mutter-${lib.versions.major finalAttrs.version}";

  meta = {
    description = "GNOME 51's window manager on Fil-C";
    homepage = "https://gitlab.gnome.org/GNOME/mutter";
    license = lib.licenses.gpl2Plus;
    platforms = lib.platforms.linux;
  };
})
