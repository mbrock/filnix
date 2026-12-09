# gjs 1.80.2, GNOME 46's JavaScript bindings, which GNOME Shell runs on.
#
# Pizlix's patch (projects/gjs.projeny on deluge) treats GType as a pointer
# in the argument cache and GValue marshalling and fixes libgjs's symbol
# map. Its flags turn off the profiler (no sysprof-capture) and
# -Bsymbolic-functions, which Fil-C's linker does not support.
{
  lib,
  stdenv,
  fetchurl,
  meson,
  ninja,
  pkg-config,
  which,
  libxml2,
  gobject-introspection,
  cairo,
  readline,
  spidermonkey_115,
  glib,
}:
stdenv.mkDerivation {
  pname = "gjs";
  version = "1.80.2";

  outputs = [
    "out"
    "dev"
  ];

  src = fetchurl {
    url = "mirror://gnome/sources/gjs/1.80/gjs-1.80.2.tar.xz";
    hash = "sha256-E145xaxZEJYjPlV8/ld9ZAk/UFRBHUfLLiFLrX1Bmb0=";
  };

  patches = [ ./patches/gjs-1.80.2.patch ];

  nativeBuildInputs = [
    meson
    ninja
    pkg-config
    which
    libxml2
    gobject-introspection
  ];

  buildInputs = [
    cairo
    readline
    spidermonkey_115
  ];

  propagatedBuildInputs = [ glib ];

  # Nixpkgs enables every auto feature; Mesa and GNOME pick their own.
  mesonAutoFeatures = "auto";

  mesonFlags = [
    (lib.mesonBool "installed_tests" false)
    (lib.mesonBool "skip_dbus_tests" true)
    (lib.mesonBool "skip_gtk_tests" true)
    (lib.mesonBool "bsymbolic_functions" false)
    (lib.mesonEnable "profiler" false)
    (lib.mesonEnable "readline" true)
    (lib.mesonEnable "cairo" true)
    (lib.mesonBool "dtrace" false)
    (lib.mesonBool "systemtap" false)
  ];

  strictDeps = true;

  postPatch = ''
    patchShebangs build/choose-tests-locale.sh
  '';

  meta = {
    description = "GNOME 46's JavaScript bindings, ported to Fil-C by Pizlix";
    homepage = "https://gitlab.gnome.org/GNOME/gjs";
    license = lib.licenses.mit;
    platforms = lib.platforms.linux;
  };
}
