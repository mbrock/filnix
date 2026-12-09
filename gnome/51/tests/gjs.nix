# Runs two scripts under gjs. ./gjs-check.js defines a GObject subclass with a
# property and a signal, writes and reads a file through Gio, catches a
# GError, and forces garbage collection so the wrappers' finalizers run.
# ./gjs-gtk.js opens a GTK 4 window on the Broadway backend, which needs no
# display server, subclasses Gtk.Button with a vfunc, and clicks it. Each
# script prints its "ok" line only when every step returned what it should;
# a Fil-C trap kills gjs before that. Also checks that gjs is a Fil-C program.
{
  lib,
  runCommandCC,
  makeFontsConf,
  dejavu_fonts,
  gjs,
  glib,
  gobject-introspection,
  gtk4,
  pango,
  gdk-pixbuf,
  graphene,
  harfbuzz,
}:
runCommandCC "filc-gjs-check"
  {
    env.GI_TYPELIB_PATH = lib.makeSearchPath "lib/girepository-1.0" [
      glib.out
      gobject-introspection.out
      gtk4.out
      pango.out
      gdk-pixbuf.out
      graphene.out
      harfbuzz.out
    ];
    env.FONTCONFIG_FILE = makeFontsConf { fontDirectories = [ dejavu_fonts ]; };
  }
  ''
    readelf -l ${gjs}/bin/gjs-console | grep -q 'interpreter: .*/ld-fil1-'
    ${gjs}/bin/gjs ${./gjs-check.js} | tee $out
    grep -qx 'gjs ok' $out

    export XDG_RUNTIME_DIR="$TMPDIR/runtime" XDG_CACHE_HOME="$TMPDIR/cache"
    export HOME="$TMPDIR"
    mkdir -m 700 "$XDG_RUNTIME_DIR" "$XDG_CACHE_HOME"
    export GDK_BACKEND=broadway BROADWAY_DISPLAY=:5 GTK_A11Y=none \
      NO_AT_BRIDGE=1 GSETTINGS_BACKEND=memory
    ${gtk4.out}/bin/gtk4-broadwayd :5 > broadway.log 2>&1 &
    server_pid=$!
    trap 'kill "$server_pid" 2>/dev/null || true' EXIT
    for attempt in $(seq 1 100); do
      status=0
      timeout 300 ${gjs}/bin/gjs ${./gjs-gtk.js} > gtk.log 2>&1 && break || status=$?
      if [ "$status" != 77 ] || ! kill -0 "$server_pid"; then
        cat gtk.log broadway.log
        exit 1
      fi
      sleep 0.1
    done
    cat gtk.log | tee -a $out
    grep -qx 'gtk ok' gtk.log
  ''
