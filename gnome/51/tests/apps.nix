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
}
