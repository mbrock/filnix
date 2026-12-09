# Checks the GNOME 51 WebKitGTK in the build sandbox. The JavaScriptCore
# shell must print 2 for print(1+1). Then webkitgtk-https-media.c opens a
# page from a local HTTPS server in a WebKitWebView on GTK's broadway
# display, and the page plays the VP9 and Opus WebM from ../../tests/clip.nix
# through GStreamer 1.28. The check passes once the video has played for two
# seconds, the page has reported that back to the server, and a snapshot of
# the view is saved. It fails on a TLS error, a video error, or a web or
# network process that dies, for example on a Fil-C safety trap, whose
# report goes to the log.
#
# The server's certificate is self-signed and made at build time. The
# network session accepts that one certificate for localhost and no other,
# so the TLS handshake in the Fil-C network process (libsoup, glib-networking
# and GnuTLS) is real. The output holds the log and the snapshot.
{
  lib,
  stdenv,
  buildPackages,
  pkg-config,
  gtk4,
  mesa,
  glib-networking,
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
  server = buildPackages.writeText "https-server.py" ''
    import http.server, ssl, sys
    handler = http.server.SimpleHTTPRequestHandler
    httpd = http.server.ThreadingHTTPServer(("127.0.0.1", 8443), handler)
    context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    context.load_cert_chain(sys.argv[1], sys.argv[2])
    httpd.socket = context.wrap_socket(httpd.socket, server_side=True)
    print("serving", flush=True)
    httpd.serve_forever()
  '';
in
stdenv.mkDerivation {
  name = "filc-gnome51-webkitgtk-check";
  dontUnpack = true;
  nativeBuildInputs = [
    pkg-config
    buildPackages.openssl
    buildPackages.python3
  ];
  buildInputs = [ webkitgtk_6_0 ];
  buildPhase = ''
    libexec=${webkitgtk_6_0}/libexec/webkitgtk-6.0
    out_jsc=$($libexec/jsc -e 'print(1+1)')
    echo "jsc -e 'print(1+1)' printed: $out_jsc" | tee check.log
    test "$out_jsc" = 2

    $CC -O2 -enable-filc-jit ${./webkitgtk-https-media.c} \
      $($PKG_CONFIG --cflags --libs webkitgtk-6.0) -o check

    openssl req -x509 -newkey rsa:2048 -nodes -days 2 -subj /CN=localhost \
      -addext subjectAltName=DNS:localhost \
      -keyout key.pem -out cert.pem 2>/dev/null

    mkdir web
    cp ${../../tests/video.html} web/video.html
    cp ${buildPackages.callPackage ../../tests/clip.nix { }} web/clip.webm
    (cd web && exec python3 ${server} ../cert.pem ../key.pem) > server.log 2>&1 &
    server=$!

    export HOME=$PWD/home XDG_RUNTIME_DIR=$PWD/run
    mkdir -p $HOME $XDG_RUNTIME_DIR
    chmod 700 $XDG_RUNTIME_DIR
    export FONTCONFIG_FILE=${fonts}
    export GDK_BACKEND=broadway BROADWAY_DISPLAY=:5
    export GTK_A11Y=none NO_AT_BRIDGE=1
    export WEBKIT_DISABLE_COMPOSITING_MODE=1 WEBKIT_DISABLE_DMABUF_RENDERER=1
    export __EGL_VENDOR_LIBRARY_FILENAMES=${mesa}/share/glvnd/egl_vendor.d/50_mesa.json
    export LIBGL_DRIVERS_PATH=${mesa}/lib/dri GALLIUM_DRIVER=llvmpipe
    export GIO_EXTRA_MODULES=${glib-networking}/lib/gio/modules
    export GST_PLUGIN_SYSTEM_PATH_1_0=${plugins}
    export GST_REGISTRY=$PWD/registry.bin GST_DEBUG=2
    export XDG_DATA_DIRS=${buildPackages.shared-mime-info}/share

    ${gtk4}/bin/gtk4-broadwayd :5 &
    broadway=$!
    for i in $(seq 100); do
      test -S $XDG_RUNTIME_DIR/broadway6.socket && grep -q serving server.log && break
      sleep 0.1
    done

    ./check https://localhost:8443/video.html cert.pem snapshot.png 2>&1 \
      | tee -a check.log
    kill $broadway $server
    cat server.log >> check.log
    grep -q '"url":"https://localhost:8443/video.html"' check.log
    grep -q '"title":"playing ' check.log
    grep -q 'GET /report?state=playing' server.log
    grep -qx 'webkitgtk https media ok' check.log
  '';
  installPhase = ''
    mkdir $out
    cp check.log snapshot.png $out/
  '';
}
