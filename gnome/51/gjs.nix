# gjs 1.90.1, GNOME 51's JavaScript bindings, which GNOME Shell runs on.
#
# ./patches/gjs-1.90.1.patch is Pizlix's gjs 1.80 patch (projects/gjs.projeny
# on deluge) forward-ported. Fil-C's GLib makes GType a pointer, so the
# argument cache stores it in v_pointer, signal flags are masked as
# integers, and the switches over GTypes switch over the integer ids in
# gi/gtype-id.h. Vfuncs implemented in JS return pointers as pointers, not
# integers, so the C caller gets their capability. Callback arguments keep
# their ffi closure in the per-call state rather than in the cached
# argument, which nested calls of the same function would share. libgjs
# exports the pizlonated aliases of its API.
#
# The profiler (sysprof) and -Bsymbolic-functions, which Fil-C's linker does
# not support, are off.
{
  lib,
  stdenv,
  fetchurl,
  callPackage,
  meson,
  ninja,
  pkg-config,
  which,
  libxml2,
  gobject-introspection,
  cairo,
  readline,
  spidermonkey_140,
  glib,
}:
stdenv.mkDerivation (finalAttrs: {
  pname = "gjs";
  version = "1.90.1";

  outputs = [
    "out"
    "dev"
  ];

  src = fetchurl {
    url = "mirror://gnome/sources/gjs/${lib.versions.majorMinor finalAttrs.version}/gjs-${finalAttrs.version}.tar.xz";
    hash = "sha256-Bc6qgPSON4LlxEk4Vy+thj4CuMSmxVZXqZqoHbjOnvo=";
  };

  patches = [ ./patches/gjs-1.90.1.patch ];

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
    spidermonkey_140
  ];

  propagatedBuildInputs = [ glib ];

  mesonFlags = [
    (lib.mesonBool "installed_tests" false)
    (lib.mesonBool "skip_dbus_tests" true)
    (lib.mesonBool "skip_gtk_tests" true)
    (lib.mesonBool "bsymbolic_functions" false)
    (lib.mesonEnable "profiler" false)
    (lib.mesonEnable "readline" true)
    (lib.mesonBool "dtrace" false)
    (lib.mesonBool "systemtap" false)
  ];

  strictDeps = true;

  postPatch = ''
    patchShebangs build/choose-tests-locale.sh
  '';

  passthru.tests.run = callPackage ./tests/gjs.nix {
    gjs = finalAttrs.finalPackage;
  };

  meta = {
    description = "GNOME 51's JavaScript bindings, ported to Fil-C after Pizlix's 1.80 port";
    homepage = "https://gitlab.gnome.org/GNOME/gjs";
    license = lib.licenses.mit;
    platforms = lib.platforms.linux;
    mainProgram = "gjs";
  };
})
