# Checks that run the GNOME 51 GTK 4 application libraries in the build
# sandbox, on GTK's Broadway backend, which needs no display server or GL.
{
  pkgs,
  pkgsFilc,
}:
let
  broadway =
    {
      name,
      source,
      module,
      buildInputs,
      expect,
      args ? "",
    }:
    pkgsFilc.stdenv.mkDerivation {
      name = "filc-${name}-check";
      dontUnpack = true;
      nativeBuildInputs = [ pkgs.pkg-config ];
      inherit buildInputs;
      FONTCONFIG_FILE = pkgs.makeFontsConf {
        fontDirectories = [ pkgs.dejavu_fonts ];
      };
      buildPhase = ''
        $CC -O2 -Werror ${source} $(pkg-config --cflags --libs ${module}) \
          -o check
        export XDG_RUNTIME_DIR="$TMPDIR/runtime" XDG_CACHE_HOME="$TMPDIR/cache"
        export HOME="$TMPDIR"
        mkdir -m 700 "$XDG_RUNTIME_DIR" "$XDG_CACHE_HOME"
        export GDK_BACKEND=broadway BROADWAY_DISPLAY=:5 GTK_A11Y=none \
          NO_AT_BRIDGE=1 ADW_DISABLE_PORTAL=1 GSETTINGS_BACKEND=memory
        ${pkgsFilc.gtk4.out}/bin/gtk4-broadwayd :5 > broadway.log 2>&1 &
        server_pid=$!
        trap 'kill "$server_pid" 2>/dev/null || true' EXIT
        for attempt in $(seq 1 100); do
          status=0
          timeout 120 ./check ${args} > log 2>&1 && break || status=$?
          if [ "$status" != 77 ] || ! kill -0 "$server_pid"; then
            cat log broadway.log
            exit 1
          fi
          sleep 0.1
        done
        cat log
        test "$status" = 0
        grep -qx '${expect}' log
      '';
      installPhase = "cp log $out";
    };
  # Starts an installed application on Broadway, inside a D-Bus session as
  # GApplications expect, and waits until `ready` succeeds. The application
  # must still be running then, so a crash after start-up fails the check.
  application =
    {
      name,
      start,
      ready,
    }:
    pkgsFilc.stdenv.mkDerivation {
      name = "filc-${name}-check";
      dontUnpack = true;
      FONTCONFIG_FILE = pkgs.makeFontsConf {
        fontDirectories = [ pkgs.dejavu_fonts ];
      };
      buildPhase = ''
        export XDG_RUNTIME_DIR="$TMPDIR/runtime" XDG_CACHE_HOME="$TMPDIR/cache"
        export HOME="$TMPDIR/home"
        mkdir -m 700 "$XDG_RUNTIME_DIR" "$XDG_CACHE_HOME" "$HOME"
        export GDK_BACKEND=broadway BROADWAY_DISPLAY=:5 GTK_A11Y=none \
          NO_AT_BRIDGE=1 ADW_DISABLE_PORTAL=1 GSETTINGS_BACKEND=memory \
          GIO_USE_VFS=local
        ${pkgsFilc.gtk4.out}/bin/gtk4-broadwayd :5 > broadway.log 2>&1 &
        trap 'kill $(jobs -p) 2>/dev/null || true' EXIT
        sleep 1
        cat > session.sh <<'EOF'
        ${start} > app.log 2>&1 &
        app=$!
        for i in $(seq 1 240); do
          if ${ready}; then
            kill -0 "$app" || break
            kill "$app"
            exit 0
          fi
          kill -0 "$app" || break
          sleep 0.5
        done
        exit 1
        EOF
        if ! ${pkgs.dbus}/bin/dbus-run-session \
          --dbus-daemon=${pkgs.dbus}/bin/dbus-daemon \
          --config-file=${pkgs.dbus}/share/dbus-1/session.conf \
          -- ${pkgs.bash}/bin/bash session.sh; then
          cat app.log broadway.log
          exit 1
        fi
        cat app.log
      '';
      installPhase = "cp app.log $out";
    };
in
{
  libadwaita = broadway {
    name = "libadwaita";
    source = ./adw-runtime.c;
    module = "libadwaita-1";
    buildInputs = [ pkgsFilc.libadwaita ];
    expect = "libadwaita ok";
  };
  vte = broadway {
    name = "vte";
    source = ./vte-runtime.c;
    module = "vte-2.91-gtk4";
    buildInputs = [ pkgsFilc.vte-gtk4 ];
    expect = "vte ok";
    # The shell VTE runs is a Fil-C bash, so the child side is checked too.
    args = "${pkgsFilc.bash}/bin/bash";
  };
  # Nautilus logs each file it adds to a view when G_MESSAGES_DEBUG is set,
  # so the check sees all three files reach the folder view.
  nautilus = application {
    name = "nautilus";
    start = ''
      mkdir -p "$TMPDIR/folder"
      touch "$TMPDIR/folder/alpha.txt" "$TMPDIR/folder/beta.c" "$TMPDIR/folder/gamma"
      G_MESSAGES_DEBUG=all ${pkgsFilc.nautilus}/bin/nautilus --new-window "$TMPDIR/folder"'';
    ready = toString [
      "grep -q \"folder/alpha.txt$\" app.log &&"
      "grep -q \"folder/beta.c$\" app.log &&"
      "grep -q \"folder/gamma$\" app.log"
    ];
  };
  # GNOME Console runs a Fil-C bash in a new window; the shell's arithmetic
  # lands in a file only if the command ran inside the console's terminal.
  gnome-console = application {
    name = "gnome-console";
    start = ''
      ${pkgsFilc.gnome-console}/bin/kgx -- ${pkgsFilc.bash}/bin/bash -c \
        "echo kgx says \$((6 * 7)) > $TMPDIR/kgx.out; sleep 600"'';
    ready = "grep -qx \"kgx says 42\" \"$TMPDIR/kgx.out\" 2>/dev/null";
  };
  # GNOME Text Editor moves the cursor to a position given on its command
  # line only after the file has loaded into the source view, and logs it.
  gnome-text-editor = application {
    name = "gnome-text-editor";
    start = ''
      printf 'int\nmain (void)\n{\n  return 0;\n}\n' > "$TMPDIR/check.c"
      G_MESSAGES_DEBUG=all ${pkgsFilc.gnome-text-editor}/bin/gnome-text-editor \
        --standalone "$TMPDIR/check.c" +2:3'';
    ready = "grep -q \"Moving cursor to requested position 2:3\" app.log";
  };
  # The GNOME portal backend answers a Settings portal read over D-Bus with
  # the desktop's color scheme, which it reads from GSettings.
  xdg-desktop-portal-gnome = application {
    name = "xdg-desktop-portal-gnome";
    start = "G_MESSAGES_DEBUG=all ${pkgsFilc.xdg-desktop-portal-gnome}/libexec/xdg-desktop-portal-gnome";
    ready = toString [
      "${pkgs.dbus}/bin/dbus-send --session --print-reply"
      "--dest=org.freedesktop.impl.portal.desktop.gnome"
      "/org/freedesktop/portal/desktop"
      "org.freedesktop.impl.portal.Settings.Read"
      "string:org.freedesktop.appearance string:color-scheme"
      "2>/dev/null | grep -q uint32"
    ];
  };
  # libglycin-2 decodes a PNG and a JPEG through the Fil-C image-rs loader,
  # once with the sandbox off and once with glycin's automatic choice, which
  # applications use, and its pixels match GdkPixbuf's decode. The automatic
  # choice must fall back to no sandbox, since the Fil-C bubblewrap panics.
  glycin = pkgsFilc.stdenv.mkDerivation {
    name = "filc-glycin-check";
    dontUnpack = true;
    nativeBuildInputs = [ pkgs.pkg-config ];
    buildInputs = [
      pkgsFilc.libglycin
      pkgsFilc.gdk-pixbuf
    ];
    buildPhase = ''
      $CC -O2 -Werror ${./glycin-runtime.c} \
        $(pkg-config --cflags --libs glycin-2 gdk-pixbuf-2.0) -o check
      export HOME="$TMPDIR"
      export XDG_DATA_DIRS=${pkgsFilc.glycin-loaders}/share:${pkgs.shared-mime-info}/share
      for sandbox in none auto; do
        ./check $sandbox > $sandbox.log 2>&1 || { cat $sandbox.log; exit 1; }
        cat $sandbox.log
        grep -qx 'glycin ok' $sandbox.log
      done
      grep -q 'without sandbox' auto.log
    '';
    installPhase = "cat none.log auto.log > $out";
  };
  # gnome-keyring creates and unlocks a login keyring from a password on
  # standard input, then stores a secret that libsecret's secret-tool reads
  # back over D-Bus, all in Fil-C.
  gnome-keyring = pkgsFilc.stdenv.mkDerivation {
    name = "filc-gnome-keyring-check";
    dontUnpack = true;
    buildPhase = ''
      export HOME="$TMPDIR/home" XDG_RUNTIME_DIR="$TMPDIR/runtime"
      mkdir -p "$HOME"
      mkdir -m 700 "$XDG_RUNTIME_DIR"
      cat > session.sh <<'EOF'
      set -eu
      printf password | ${pkgsFilc.gnome-keyring}/bin/gnome-keyring-daemon \
        --unlock --daemonize --components=secrets > daemon.log
      printf 'forty-two' | ${pkgsFilc.libsecret}/bin/secret-tool store \
        --label=check service filnix
      ${pkgsFilc.libsecret}/bin/secret-tool lookup service filnix > secret
      EOF
      ${pkgs.dbus}/bin/dbus-run-session \
        --dbus-daemon=${pkgs.dbus}/bin/dbus-daemon \
        --config-file=${pkgs.dbus}/share/dbus-1/session.conf \
        -- ${pkgs.bash}/bin/bash session.sh
      test "$(cat secret)" = forty-two
      ls "$HOME/.local/share/keyrings"
    '';
    installPhase = "cp secret $out";
  };
  # Settings logs how long a panel took to open once it is in the window.
  # GNOME 51 titles the Background panel Appearance; it draws wallpapers
  # through the GdkPixbuf loaders that Settings' wrapper names. Settings
  # runs only on GNOME, and finds its
  # panels by their desktop files, which GLib accepts only when their Exec
  # program is on PATH; a NixOS profile provides both.
  gnome-control-center = application {
    name = "gnome-control-center";
    start = toString [
      "XDG_CURRENT_DESKTOP=GNOME G_MESSAGES_DEBUG=all"
      "XDG_DATA_DIRS=${pkgsFilc.gnome-control-center}/share:$XDG_DATA_DIRS"
      "PATH=${pkgsFilc.gnome-control-center}/bin:$PATH"
      "${pkgsFilc.gnome-control-center}/bin/gnome-control-center background"
    ];
    ready = "grep -q \"Time to open panel 'Appearance'\" app.log";
  };
}
