# Checks WebKitGTK's media playback in the build sandbox. webkitgtk-media.c
# opens video.html from a local directory in a WebKitWebView on GTK's
# broadway display, and the page plays clip.nix's VP9 and Opus WebM through
# GStreamer. The check passes once the page reports two seconds of
# playback; it fails if the video errors or the web process dies, for
# example on a Fil-C safety trap, whose report goes to the log.
{
  lib,
  stdenv,
  callPackage,
  buildPackages,
  pkg-config,
  gtk4,
  mesa,
  gst_all_1,
  webkitgtk_6_0,
}:
let
  fonts = buildPackages.makeFontsConf {
    fontDirectories = [ buildPackages.dejavu_fonts ];
  };
  plugins = lib.makeSearchPath "lib/gstreamer-1.0" [
    gst_all_1.gstreamer.out
    gst_all_1.gst-plugins-base
    gst_all_1.gst-plugins-good
  ];
in
stdenv.mkDerivation {
  name = "filc-webkitgtk-media-check";
  dontUnpack = true;
  nativeBuildInputs = [ pkg-config ];
  buildInputs = [ webkitgtk_6_0 ];
  buildPhase = ''
    $CC -O2 -enable-filc-jit ${./webkitgtk-media.c} \
      $($PKG_CONFIG --cflags --libs webkitgtk-6.0) -o check

    mkdir web
    cp ${./video.html} web/video.html
    cp ${callPackage ./clip.nix { }} web/clip.webm

    export HOME=$PWD/home XDG_RUNTIME_DIR=$PWD/run
    mkdir -p $HOME $XDG_RUNTIME_DIR
    chmod 700 $XDG_RUNTIME_DIR
    export FONTCONFIG_FILE=${fonts}
    export GDK_BACKEND=broadway BROADWAY_DISPLAY=:5
    export GTK_A11Y=none NO_AT_BRIDGE=1
    export WEBKIT_DISABLE_COMPOSITING_MODE=1 WEBKIT_DISABLE_DMABUF_RENDERER=1
    export __EGL_VENDOR_LIBRARY_FILENAMES=${mesa}/share/glvnd/egl_vendor.d/50_mesa.json
    export LIBGL_DRIVERS_PATH=${mesa}/lib/dri GALLIUM_DRIVER=llvmpipe
    export GST_PLUGIN_SYSTEM_PATH_1_0=${plugins}
    export GST_REGISTRY=$PWD/registry.bin GST_DEBUG=2
    # GIO names a local file's type from the MIME database; without it the
    # page loads as text.
    export XDG_DATA_DIRS=${buildPackages.shared-mime-info}/share

    ${gtk4}/bin/gtk4-broadwayd :5 &
    broadway=$!
    for i in $(seq 100); do
      test -S $XDG_RUNTIME_DIR/broadway6.socket && break
      sleep 0.1
    done

    ./check file://$PWD/web/video.html 2>&1 | tee check.log
    kill $broadway
    grep -q '"title":"playing ' check.log
    grep -qx 'webkitgtk media ok' check.log
  '';
  installPhase = "cp check.log $out";
}
