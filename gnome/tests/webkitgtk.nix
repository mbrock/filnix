# Checks the Fil-C WebKitGTK in the build sandbox. The JavaScriptCore shell
# must print 2 for print(1+1), and webkitgtk.c must load a page in a
# WebKitWebView on GTK's broadway display and read back what its script
# wrote, which takes a running web process. The program is linked with
# -enable-filc-jit, as every program that may load llvmpipe must be.
{
  stdenv,
  buildPackages,
  pkg-config,
  gtk4,
  mesa,
  webkitgtk_6_0,
}:
let
  fonts = buildPackages.makeFontsConf {
    fontDirectories = [ buildPackages.dejavu_fonts ];
  };
in
stdenv.mkDerivation {
  name = "filc-webkitgtk-check";
  dontUnpack = true;
  nativeBuildInputs = [ pkg-config ];
  buildInputs = [ webkitgtk_6_0 ];
  buildPhase = ''
    libexec=${webkitgtk_6_0}/libexec/webkitgtk-6.0
    ls -la $libexec | tee check.log
    out_jsc=$($libexec/jsc -e 'print(1+1)')
    echo "jsc -e 'print(1+1)' printed: $out_jsc" | tee -a check.log
    test "$out_jsc" = 2

    $CC -O2 -enable-filc-jit ${./webkitgtk.c} \
      $($PKG_CONFIG --cflags --libs webkitgtk-6.0) -o check

    export HOME=$PWD/home XDG_RUNTIME_DIR=$PWD/run
    mkdir -p $HOME $XDG_RUNTIME_DIR
    chmod 700 $XDG_RUNTIME_DIR
    export FONTCONFIG_FILE=${fonts}
    export GDK_BACKEND=broadway BROADWAY_DISPLAY=:5
    export GTK_A11Y=none NO_AT_BRIDGE=1
    export WEBKIT_DISABLE_COMPOSITING_MODE=1 WEBKIT_DISABLE_DMABUF_RENDERER=1
    export __EGL_VENDOR_LIBRARY_FILENAMES=${mesa}/share/glvnd/egl_vendor.d/50_mesa.json
    export LIBGL_DRIVERS_PATH=${mesa}/lib/dri GALLIUM_DRIVER=llvmpipe

    ${gtk4}/bin/gtk4-broadwayd :5 &
    broadway=$!
    for i in $(seq 100); do
      test -S $XDG_RUNTIME_DIR/broadway6.socket && break
      sleep 0.1
    done
    ls $XDG_RUNTIME_DIR

    ./check 2>&1 | tee -a check.log
    kill $broadway
    grep -qx 'page says: filc 42' check.log
    grep -qx 'webkitgtk ok' check.log
  '';
  installPhase = "cp check.log $out";
}
