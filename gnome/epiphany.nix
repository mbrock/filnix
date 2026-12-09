# Epiphany 46.5 (GNOME Web), the browser on the Fil-C WebKitGTK.
#
# Pizlix's patch (projects/epiphany.projeny on deluge) computes the
# G_SIGNAL_TYPE_STATIC_SCOPE signal arguments in uintptr_t arithmetic,
# since GType is a pointer under Fil-C, and keeps a once-initialised pointer
# in a pointer-typed static. It also lets the web process extension set its
# "in the web process" flag more than once: both extension modules call the
# same initialiser in one web process, and the second call used to abort the
# process, so WebKit respawned it and pages never loaded. The patch drops
# the help pages, which need itstool.
#
# Epiphany links GStreamer only to print its version in the About dialog.
# With withMedia it also carries the GStreamer plugins, so that its wrapper
# points WebKit's web process at them; without it, where WebKitGTK has no
# media, the About dialog says GStreamer is not built.
#
# GTK 4 draws through Mesa's llvmpipe, so the browser is linked with
# -enable-filc-jit, as in Pizlix.
{
  lib,
  stdenv,
  fetchurl,
  callPackage,
  buildPackages,
  pkgsBuildBuild,
  meson,
  ninja,
  pkg-config,
  gettext,
  desktop-file-utils,
  wrapGAppsHook4,
  glib,
  gtk4,
  cairo,
  gcr_4,
  gdk-pixbuf,
  glib-networking,
  gmp,
  gsettings-desktop-schemas,
  icu,
  isocodes,
  json-glib,
  libadwaita,
  libarchive,
  libportal-gtk4,
  libsecret,
  libsoup_3,
  libxml2,
  nettle,
  p11-kit,
  sqlite,
  webkitgtk_6_0,
  gst_all_1,
  withMedia ? false,
}:
stdenv.mkDerivation (finalAttrs: {
  pname = "epiphany";
  version = "46.5";

  src = fetchurl {
    url = "mirror://gnome/sources/epiphany/46/epiphany-46.5.tar.xz";
    hash = "sha256-ucfa4V0DhRm/GJ9EDqzYwn5av7o5zgXpyVgjqdY5YxE=";
  };

  patches = [ ./patches/epiphany-46.5.patch ];

  postPatch = lib.optionalString (!withMedia) ''
    substituteInPlace meson.build \
      --replace-fail "gstreamer_dep = dependency('gstreamer-1.0')" ""
    substituteInPlace src/meson.build --replace-fail "  gstreamer_dep," ""
    substituteInPlace src/window-commands.c \
      --replace-fail "#include <gst/gst.h>" "" \
      --replace-fail "gst_version_string ()" '"GStreamer: not built"'
  '';

  mesonFlags = [ (lib.mesonEnable "unit_tests" false) ];

  # GTK 4 may load llvmpipe in any of these programs.
  env.NIX_CFLAGS_LINK = "-enable-filc-jit";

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
    wrapGAppsHook4
    glib # glib-mkenums, glib-compile-schemas, glib-compile-resources
    buildPackages.gtk4 # gtk4-update-icon-cache
  ];

  buildInputs = [
    cairo
    gcr_4
    gdk-pixbuf
    glib
    glib-networking
    gmp
    gsettings-desktop-schemas
    gtk4
    icu
    isocodes
    json-glib
    libadwaita
    libarchive
    libportal-gtk4
    libsecret
    libsoup_3
    libxml2
    nettle
    p11-kit
    sqlite
    webkitgtk_6_0
  ]
  ++ lib.optionals withMedia [
    gst_all_1.gstreamer
    gst_all_1.gst-plugins-base
    gst_all_1.gst-plugins-good
  ];

  # Loads a local page and checks what its script wrote (tests/epiphany.nix).
  passthru.tests.smoke = callPackage ./tests/epiphany.nix {
    epiphany = finalAttrs.finalPackage;
  };

  meta = {
    description = "GNOME Web 46, ported to Fil-C by Pizlix";
    homepage = "https://apps.gnome.org/Epiphany/";
    license = lib.licenses.gpl3Plus;
    mainProgram = "epiphany";
    platforms = lib.platforms.linux;
  };
})
