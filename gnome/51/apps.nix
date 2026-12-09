# The GTK 4 applications of the GNOME 51 desktop and the libraries they share:
# libadwaita, libportal, VTE and the GNOME Console terminal. GTK 4 draws with
# Mesa's llvmpipe, which compiles shaders with Fil-C's LLVM JIT, so each
# application is linked with -enable-filc-jit, as GTK 4's demos are.
final: prev: {
  # Pizlix's libadwaita patch exports the pizlonated_ names through the
  # library's version script. Without it the renamed functions stay local
  # and nothing can link against libadwaita. libportal and AppStream keep
  # the fixes the GNOME 46 set gives them in ../common.nix.
  #
  # Its test suite runs on GTK's Broadway backend rather than Xvfb, which
  # gives the cross build no display.
  libadwaita = prev.libadwaita.overrideAttrs (old: {
    patches = (old.patches or [ ]) ++ [ ../patches/libadwaita-1.5.8.patch ];
    nativeCheckInputs = [ final.pkgsBuildBuild.glibcLocalesUtf8 ];
    checkPhase = ''
      runHook preCheck
      export XDG_RUNTIME_DIR="$TMPDIR/runtime" HOME="$TMPDIR"
      mkdir -m 700 "$XDG_RUNTIME_DIR"
      ${final.gtk4.out}/bin/gtk4-broadwayd :5 > broadway.log 2>&1 &
      broadway_pid=$!
      sleep 1
      ADW_DISABLE_PORTAL=1 GDK_BACKEND=broadway BROADWAY_DISPLAY=:5 \
        XDG_DATA_DIRS="$XDG_DATA_DIRS:${final.glib.getSchemaDataDirPath final.gsettings-desktop-schemas}" \
        meson test --timeout-multiplier 10 --print-errorlogs
      kill "$broadway_pid"
      runHook postCheck
    '';
  });

  # VTE converts text with simdutf, which picks an x86 SIMD kernel at run
  # time. Fil-C has no AVX or SSE intrinsics, so only the portable kernel is
  # compiled.
  simdutf = prev.simdutf.overrideAttrs (old: {
    env = (old.env or { }) // {
      NIX_CFLAGS_COMPILE = toString [
        "-DSIMDUTF_IMPLEMENTATION_ICELAKE=0"
        "-DSIMDUTF_IMPLEMENTATION_HASWELL=0"
        "-DSIMDUTF_IMPLEMENTATION_WESTMERE=0"
      ];
    };
  });

  # VTE's enum template keeps a GType in a gsize; GType is a pointer under
  # Fil-C, so it uses the pointer once-init pair. The template is C++, which
  # GLib's pointer-safe g_once_init_enter does not cover. Two signals OR
  # G_SIGNAL_TYPE_STATIC_SCOPE into a parameter GType, which a pointer
  # cannot take; without the flag GLib copies the argument, which is only
  # slower.
  vte = prev.vte.overrideAttrs (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace src/vtegtk.cc \
        --replace-fail 'GDK_TYPE_RECTANGLE | G_SIGNAL_TYPE_STATIC_SCOPE' 'GDK_TYPE_RECTANGLE' \
        --replace-fail 'G_TYPE_STRING | G_SIGNAL_TYPE_STATIC_SCOPE' 'G_TYPE_STRING'
      substituteInPlace src/vtetypebuiltins.cc.template \
        --replace-fail 'static gsize g_define_type_id' 'static GType g_define_type_id' \
        --replace-fail 'g_once_init_enter (' 'g_once_init_enter_pointer (' \
        --replace-fail 'g_once_init_leave (' 'g_once_init_leave_pointer ('
    '';
  });

  gnome-console = prev.gnome-console.overrideAttrs (old: {
    env = (old.env or { }) // {
      NIX_CFLAGS_LINK = "-enable-filc-jit";
    };
  });

  gnome51-apps-tests = import ./tests/apps.nix {
    pkgs = final.pkgsBuildBuild;
    pkgsFilc = final;
  };
}
