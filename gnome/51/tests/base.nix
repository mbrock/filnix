# Checks that run GLib, GObject, GIO and GTK code from the GNOME 51 set in the
# build sandbox. Filnix's release checks take the package set as an
# argument, so they run here unchanged; glib-runtime.c adds what the GNOME
# 51 desktop needs beyond them: the generic marshaller, GDBus, asynchronous
# GIO and GIRepository calls through GLib's own typelibs.
{
  pkgs,
  pkgsFilc,
}:
let
  release =
    file: args:
    import (../../../tests + "/${file}") ({ inherit pkgs pkgsFilc; } // args);
in
{
  glib-runtime = pkgsFilc.stdenv.mkDerivation {
    name = "filc-glib-runtime-check";
    dontUnpack = true;
    nativeBuildInputs = [ pkgs.pkg-config ];
    buildInputs = [ pkgsFilc.glib ];
    buildPhase = ''
      $CC -O2 -Werror ${./glib-runtime.c} \
        $(pkg-config --cflags --libs gio-2.0 girepository-2.0) -o check
      export GI_TYPELIB_PATH=${pkgsFilc.glib.out}/lib/girepository-1.0
      timeout 120 ./check | tee log
      grep -qx 'glib runtime ok' log
    '';
    installPhase = "cp log $out";
  };
  glib-atomic = release "glib-atomic.nix" { };
  glib-gtype = release "glib-gtype.nix" { };
  glib-enums = release "glib-enums.nix" { };
  glib-networking = release "glib-networking.nix" { };
  gtk3-runtime = release "gtk-runtime.nix" { major = 3; };
  gtk4-runtime = release "gtk-runtime.nix" { major = 4; };
}
