# Checks the Fil-C Epiphany in the build sandbox. It must print its
# version, and then, in a GTK 4 window on GTK's broadway display, load a
# local file: page whose script sets the page title and downloads a data:
# URL holding that title. Epiphany saves downloads to ~/Downloads without
# asking, and records each tab's title in its session file, so both appear
# only if the browser started, its web process ran the page's script, and
# the network process and download manager wrote the result.
{
  stdenv,
  buildPackages,
  gtk4,
  mesa,
  epiphany,
}:
let
  fonts = buildPackages.makeFontsConf {
    fontDirectories = [ buildPackages.dejavu_fonts ];
  };
in
stdenv.mkDerivation {
  name = "filc-epiphany-check";
  dontUnpack = true;
  nativeBuildInputs = [ buildPackages.dbus ];
  buildPhase = ''
    export HOME=$PWD/home XDG_RUNTIME_DIR=$PWD/run
    mkdir -p $HOME $XDG_RUNTIME_DIR
    chmod 700 $XDG_RUNTIME_DIR

    ${epiphany}/bin/epiphany --version | tee check.log

    cat > page.html <<'EOF'
    <html><head><title>loading</title></head><body><p id='n'></p><script>
    document.getElementById('n').textContent = String(6 * 7);
    document.title = 'filc ' + document.getElementById('n').textContent;
    const a = document.createElement('a');
    a.href = 'data:text/plain,' + encodeURIComponent(document.title);
    a.download = 'filc-result.txt';
    document.body.appendChild(a);
    a.click();
    </script></body></html>
    EOF

    # WebKit types local files with the shared MIME database, which a NixOS
    # system provides and the sandbox does not.
    export XDG_DATA_DIRS=${buildPackages.shared-mime-info}/share
    export FONTCONFIG_FILE=${fonts}
    export GDK_BACKEND=broadway BROADWAY_DISPLAY=:5
    export GTK_A11Y=none NO_AT_BRIDGE=1 ADW_DISABLE_PORTAL=1
    export GSK_RENDERER=cairo
    export WEBKIT_DISABLE_COMPOSITING_MODE=1 WEBKIT_DISABLE_DMABUF_RENDERER=1
    export __EGL_VENDOR_LIBRARY_FILENAMES=${mesa}/share/glvnd/egl_vendor.d/50_mesa.json
    export LIBGL_DRIVERS_PATH=${mesa}/lib/dri GALLIUM_DRIVER=llvmpipe
    # Epiphany holds every page load until its ad blocker has fetched its
    # filter list from the network, which the sandbox does not have.
    mkdir -p $HOME/.config/glib-2.0/settings
    printf '[org/gnome/epiphany/web]\nenable-adblock=false\n' \
      > $HOME/.config/glib-2.0/settings/keyfile
    export GSETTINGS_BACKEND=keyfile

    ${gtk4}/bin/gtk4-broadwayd :5 &
    broadway=$!
    for i in $(seq 100); do
      test -S $XDG_RUNTIME_DIR/broadway6.socket && break
      sleep 0.1
    done

    dbus-run-session --config-file=${buildPackages.dbus}/share/dbus-1/session.conf -- \
      timeout 600 ${epiphany}/bin/epiphany --profile=$PWD/profile file://$PWD/page.html \
      > epiphany.log 2>&1 &
    ephy=$!
    result=$HOME/Downloads/filc-result.txt
    for i in $(seq 300); do
      test -s $result && grep -q 'title="filc 42"' profile/session_state.xml 2>/dev/null && break
      kill -0 $ephy 2>/dev/null || break
      sleep 1
    done
    echo "after $i s" | tee -a check.log
    kill $ephy $broadway || true
    cat epiphany.log | tee -a check.log
    grep -o '<embed url="[^"]*" title="[^"]*"' profile/session_state.xml | tee -a check.log
    echo "downloaded $result: $(cat $result)" | tee -a check.log
    grep -q 'title="filc 42"' profile/session_state.xml
    test "$(cat $result)" = 'filc 42'
    echo 'epiphany ok' | tee -a check.log
  '';
  installPhase = "cp check.log $out";
}
