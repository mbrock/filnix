# libadwaita 1.5.8, the GNOME 46 widget library under Epiphany.
#
# Nixpkgs 26.11 ships libadwaita 1.10, whose API is newer than the GNOME 46
# applications expect, so this pins Pizlix's version. Pizlix's patch
# (projects/libadwaita.projeny on deluge) exports the pizlonated_ names
# through the library's version script; without it the renamed functions
# stay local and nothing can link against the library. The build follows
# Nixpkgs 24.05's recipe without documentation, tests, examples or Vala
# bindings.
{
  lib,
  stdenv,
  fetchurl,
  buildPackages,
  pkgsBuildBuild,
  meson,
  ninja,
  pkg-config,
  sassc,
  gobject-introspection,
  appstream,
  fribidi,
  gtk4,
}:
stdenv.mkDerivation {
  pname = "libadwaita";
  version = "1.5.8";

  outputs = [
    "out"
    "dev"
  ];

  src = fetchurl {
    url = "mirror://gnome/sources/libadwaita/1.5/libadwaita-1.5.8.tar.xz";
    hash = "sha256-Lidq4Ol0VdWXTjRQNZhAinojgs81BagPtMVq2cJh2Zo=";
  };

  patches = [ ./patches/libadwaita-1.5.8.patch ];

  mesonFlags = [
    (lib.mesonBool "gtk_doc" false)
    (lib.mesonBool "tests" false)
    (lib.mesonBool "examples" false)
    (lib.mesonBool "vapi" false)
    (lib.mesonEnable "introspection" true)
  ];

  depsBuildBuild = [
    buildPackages.stdenv.cc
    pkgsBuildBuild.pkg-config
  ];

  nativeBuildInputs = [
    meson
    ninja
    pkg-config
    sassc
    gobject-introspection
    buildPackages.python3
  ];

  buildInputs = [
    appstream
    fribidi
  ];

  propagatedBuildInputs = [ gtk4 ];

  meta = {
    description = "GNOME 46's libadwaita, ported to Fil-C by Pizlix";
    homepage = "https://gitlab.gnome.org/GNOME/libadwaita";
    license = lib.licenses.lgpl21Plus;
    platforms = lib.platforms.linux;
  };
}
