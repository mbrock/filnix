# The GTK 4 applications of the GNOME 51 desktop and the libraries they share:
# libadwaita, libportal, VTE and the GNOME Console terminal. GTK 4 draws with
# Mesa's llvmpipe, which compiles shaders with Fil-C's LLVM JIT, so each
# application is linked with -enable-filc-jit, as GTK 4's demos are.
final: prev:
let
  # The GdkPixbuf loaders Nixpkgs gives Settings and the portal for desktop
  # backgrounds, without JPEG XL's, whose library needs gperftools and
  # libunwind.
  backgroundLoaders = ''
    export GDK_PIXBUF_MODULE_FILE="${
      final.gnome._gdkPixbufCacheBuilder_DO_NOT_USE {
        extraLoaders = [
          final.librsvg
          final.webp-pixbuf-loader
        ];
      }
    }"
  '';

  # blueprint-compiler propagates the ordinary native gobject-introspection,
  # whose target-target propagation puts the native GLib among the host
  # libraries, where pkg-config then finds it before the Fil-C one. This
  # replaces it with a wrapper that propagates nothing and gives its
  # PyGObject the native GLib typelibs.
  wrapBlueprintCompiler =
    d:
    if (d.pname or "") != "blueprint-compiler" then
      d
    else
      final.buildPackages.runCommand "blueprint-compiler-${d.version}"
        { nativeBuildInputs = [ final.buildPackages.makeWrapper ]; }
        ''
          makeWrapper ${final.buildPackages.blueprint-compiler}/bin/blueprint-compiler $out/bin/blueprint-compiler \
            --prefix GI_TYPELIB_PATH : ${final.pkgsBuildBuild.glib.out}/lib/girepository-1.0
        '';
in
{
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

  # gnome-console generates D-Bus code with GLib's gdbus-codegen but lists no
  # build GLib, so Meson would take the ordinary one AppStream propagates,
  # whose code switches on GType. The native twin's setup hook puts its
  # patched generators first. Four signal parameters drop
  # G_SIGNAL_TYPE_STATIC_SCOPE, as VTE's do.
  gnome-console = prev.gnome-console.overrideAttrs (old: {
    nativeBuildInputs = old.nativeBuildInputs ++ [ final.buildPackages.glib ];
    postPatch = (old.postPatch or "") + ''
      substituteInPlace src/kgx-spad-source.c \
        --replace-fail 'G_TYPE_STRING | G_SIGNAL_TYPE_STATIC_SCOPE' 'G_TYPE_STRING' \
        --replace-fail 'G_TYPE_VARIANT | G_SIGNAL_TYPE_STATIC_SCOPE' 'G_TYPE_VARIANT'
      substituteInPlace src/kgx-train.c \
        --replace-fail 'KGX_TYPE_PROCESS | G_SIGNAL_TYPE_STATIC_SCOPE' 'KGX_TYPE_PROCESS'
    '';
    env = (old.env or { }) // {
      NIX_CFLAGS_LINK = "-enable-filc-jit";
    };
  });

  # Nautilus's SPARQL and image metadata libraries. Their test suites load
  # them into the build platform's Python through PyGObject, which cannot
  # load Fil-C libraries. tinysparql's patch casts a GType switch, keeps a
  # once-initialised GType in a pointer, and drops G_SIGNAL_TYPE_STATIC_SCOPE
  # from one signal.
  tinysparql = prev.tinysparql.overrideAttrs (old: {
    patches = (old.patches or [ ]) ++ [ ./patches/tinysparql-3.12.0.patch ];
    mesonFlags = old.mesonFlags ++ [ "-Dtests=false" ];
    doCheck = false;
  });
  gexiv2_0_16 = prev.gexiv2_0_16.overrideAttrs { doCheck = false; };

  # Nautilus loads icons and the image properties page through glycin, from
  # ./glycin.nix. gnome-user-share, which shares folders, is left out.
  # localsearch, the file indexer, is too, so search walks the open folder
  # instead of querying an index; tinysparql stays, as Nautilus links it.
  # The patch lets Nautilus start without localsearch's settings, and also
  # makes glycin optional. Its blueprint-compiler is wrapped, as described
  # above.
  nautilus = prev.nautilus.overrideAttrs (old: {
    patches = old.patches ++ [ ./patches/nautilus-51.1.patch ];
    nativeBuildInputs = map wrapBlueprintCompiler old.nativeBuildInputs;
    buildInputs = builtins.filter (
      d:
      !(builtins.elem (d.pname or "") [
        "gnome-user-share"
        "localsearch"
      ])
    ) old.buildInputs;
    mesonFlags = old.mesonFlags ++ [ "-Dglycin=enabled" ];
    # The thumbnailers Nixpkgs adds, without libjxl's: libjxl pulls in
    # gperftools and through it libunwind, which have no Fil-C build.
    preFixup = ''
      gappsWrapperArgs+=(
        --prefix XDG_DATA_DIRS : "${final.gdk-pixbuf}/share"
        --prefix XDG_DATA_DIRS : "${final.librsvg}/share"
        --prefix XDG_DATA_DIRS : "${final.webp-pixbuf-loader}/share"
        --prefix XDG_DATA_DIRS : "${final.shared-mime-info}/share"
      )
    '';
    env = (old.env or { }) // {
      NIX_CFLAGS_LINK = "-enable-filc-jit";
    };
  });

  # gnome-keyring 51, which Nixpkgs still has at 50, with Pizlix's 46.2
  # patch carried over (see ./patches/gnome-keyring-51.1.patch).
  gnome-keyring = prev.gnome-keyring.overrideAttrs (old: {
    version = "51.1";
    src = final.fetchurl {
      url = "mirror://gnome/sources/gnome-keyring/51/gnome-keyring-51.1.tar.xz";
      hash = "sha256-3+etxYdu8GcOfropB3mb27iHXOWLtCCOGlIWm9FqR8o=";
    };
    patches = (old.patches or [ ]) ++ [ ./patches/gnome-keyring-51.1.patch ];
  });

  # gcr 3, the GTK 3 gcr that gnome-keyring uses, with Pizlix's gcr 4.3
  # patch carried over (see ./patches/gcr-3.41.2.patch). As in gcr 4.4, the
  # gck tests call the private egg helpers that patch hides, so they are not
  # built; a cross build would not run them.
  gcr_3 = prev.gcr_3.overrideAttrs (old: {
    patches = (old.patches or [ ]) ++ [ ./patches/gcr-3.41.2.patch ];
    postPatch = (old.postPatch or "") + ''
      substituteInPlace gck/meson.build \
        --replace-fail "foreach _test : gck_test_names" "foreach _test : []"
    '';
  });

  # udisks, which Settings uses for disk sizes, reaches libblockdev, whose
  # lvm-cache-stats tool calls thin-provisioning-tools' Rust programs.
  # Those have no Fil-C build, so that tool's PATH gets an empty stand-in.
  libblockdev = prev.libblockdev.override {
    thin-provisioning-tools = final.emptyDirectory;
  };

  # libiscsi, for udisks' iSCSI module, builds with -Werror. Its SCSI
  # parsers read 16-bit fields through casts of byte pointers, which clang
  # warns about for alignment; Fil-C checks those reads' bounds either way.
  libiscsi = prev.libiscsi.overrideAttrs (old: {
    env = (old.env or { }) // {
      NIX_CFLAGS_COMPILE = "-Wno-error=cast-align";
    };
  });

  # libbytesize, which libblockdev uses for sizes, without its Python
  # binding or the bs_calc tool written on it. The cross build's configure
  # finds the build machine's Python, so the binding lands where Nixpkgs'
  # postInstall does not look for it.
  libbytesize = prev.libbytesize.overrideAttrs (old: {
    configureFlags = (old.configureFlags or [ ]) ++ [
      "--without-python3"
      "--without-tools"
    ];
    # The man output held only bs_calc's page.
    postInstall = ''
      mkdir -p "$man"
    '';
    dontUsePythonImportsCheck = true;
  });

  # NSS, which udisks reaches through volume_key, runs the QA suites its
  # port chooses. The crafted-key4.db test edits the database with the
  # sqlite3 command, which the suites do not get otherwise, and the CRMF
  # suite runs crmftest, which NSS 3.125.1's gyp build no longer builds.
  nss = prev.nss.overrideAttrs (old: {
    nativeCheckInputs = (old.nativeCheckInputs or [ ]) ++ [
      final.pkgsBuildBuild.sqlite
    ];
    checkPhase =
      builtins.replaceStrings [ " sdr crmf smime" ] [ " sdr smime" ]
        old.checkPhase;
  });

  # udisks, which Settings uses for disk sizes. Its enum-type template keeps
  # each GType in a gsize guard, which turns the pointer GType into an
  # integer; the guard becomes a GType with the pointer once-init calls.
  # One test expects a segfault where Fil-C traps.
  udisks = prev.udisks.overrideAttrs (old: {
    postPatch = (old.postPatch or "") + ''
      sed -i \
        -e 's/static volatile gsize g_define_type_id__volatile/static GType g_define_type_id__volatile/' \
        -e 's/g_once_init_enter (&g_define_type_id__volatile)/g_once_init_enter_pointer (\&g_define_type_id__volatile)/' \
        -e 's/g_once_init_leave (&g_define_type_id__volatile,/g_once_init_leave_pointer (\&g_define_type_id__volatile,/' \
        udisks/udisksenumtypes.c.template
      grep -q g_once_init_leave_pointer udisks/udisksenumtypes.c.template
      # This test's helper writes through a null pointer on purpose and
      # expects the job to report a segfault. Fil-C stops the write with a
      # safety trap (SIGTRAP), so the message differs.
      sed -i '/spawned_job\/abnormal_termination/d' src/tests/test.c
    '';
  });

  # volume_key, libblockdev's key escrow library, without its Python
  # binding. Its SWIG wrapper falls back to Python 2 calls against the cross
  # build's headers, which GCC lets through as implicit declarations and
  # integer-to-pointer conversions, and which Fil-C rightly rejects.
  # libblockdev uses only the C library.
  volume_key = prev.volume_key.overrideAttrs (old: {
    postPatch = (old.postPatch or "") + ''
      sed -i -e '/^pyexec_PYTHON =/d' -e '/^pyexec_LTLIBRARIES =/d' Makefile.am
    '';
    postInstall = (old.postInstall or "") + ''
      mkdir -p "$py"
    '';
  });

  # libtraceevent, which udisks reaches through libblockdev's NVDIMM plugin,
  # has one test that parses the build machine's kernel BTF. libtraceevent
  # 1.9.1 cannot read a 7.2 kernel's BTF, natively or under Fil-C.
  libtraceevent = prev.libtraceevent.overrideAttrs { doCheck = false; };

  # gvfs, which GNOME Online Accounts uses for its file backends, without
  # Samba, which needs libunwind and has no Fil-C build. gvfs then leaves
  # its SMB backends out. Its D-Bus code comes from the build platform's
  # twin of the Fil-C GLib, whose gdbus-codegen emits code for pointer
  # GTypes, and ./patches/gvfs-1.62.0.patch fixes two once-inits that kept
  # pointers in integers.
  gvfs = (prev.gvfs.override { samba = null; }).overrideAttrs (old: {
    patches = (old.patches or [ ]) ++ [ ./patches/gvfs-1.62.0.patch ];
    nativeBuildInputs = old.nativeBuildInputs ++ [ final.buildPackages.glib ];
  });

  # libnvme's ioctl tests preload a mock ioctl that turns the command's
  # integer addr field back into a pointer, which has no capability in
  # Fil-C, and its Python tests load the Fil-C extension into the build
  # machine's Python. Neither exercises the library as udisks uses it.
  libnvme = prev.libnvme.overrideAttrs { doCheck = false; };

  # PipeWire, which xdg-desktop-portal requires for its screencast and camera
  # portals. The release port marks it broken because one test cancels a
  # thread with pthread_cancel, which aborts under Fil-C. This set builds it
  # without tests and without pthread_cancel: a patch stops data loops by
  # message even when they ask to be cancelled, and the JACK library, whose
  # jack_client_kill_thread cancels threads, is off with the JACK bridge.
  # JACK 2 itself does not compile here, because the staging compiler
  # rejects the pointer in its packed shared-memory records. Cameras reach
  # PipeWire through its V4L2 plugin; the libcamera plugin is off, because
  # Nixpkgs builds libcamera with LTTng tracing, which has no Fil-C build.
  pipewire = prev.pipewire.overrideAttrs (old: {
    # The release port's pointer-string patch, carried to PipeWire 1.6.11.
    patches =
      map (
        p:
        if final.lib.hasSuffix "pipewire-pointer-properties.patch" (toString p) then
          ./patches/pipewire-1.6.11-pointer-properties.patch
        else
          p
      ) old.patches
      ++ [ ./patches/pipewire-1.6.11-data-loop-stop.patch ];
    buildInputs = builtins.filter (
      d: d != final.libjack2 && d != final.libcamera
    ) old.buildInputs;
    mesonFlags =
      builtins.filter (f: f != "-Dlibcamera=enabled") old.mesonFlags
      ++ [
        "-Djack=disabled"
        "-Dpipewire-jack=disabled"
        "-Dlibcamera=disabled"
      ];
    # The jack output stays, empty, for consumers that name it.
    postInstall = (old.postInstall or "") + ''
      mkdir -p "$jack"
    '';
    doCheck = false;
    meta = builtins.removeAttrs old.meta [ "filcBrokenReason" ] // {
      broken = false;
      badPlatforms = [ ];
    };
  });

  # PortAudio and mpg123, which FFmpeg's libopenmpt plays and decodes
  # through, without their JACK backends.
  portaudio = prev.portaudio.overrideAttrs (old: {
    buildInputs = builtins.filter (d: d != final.libjack2) old.buildInputs;
  });
  mpg123 = prev.mpg123.override { withJack = false; };

  # GNOME Settings without the panels whose services this system does not
  # build. Its patch adds options for the Network (with Wi-Fi and Mobile
  # Network), Bluetooth, Printers and Color panels, which are off here. The
  # GNOME 46 set replaces gnome-control-center with an empty stand-in in
  # ../common.nix, so this calls Nixpkgs' recipe directly. Paths that
  # Nixpkgs' patch fills in for the removed panels point at the system
  # profile, where nothing answers.
  gnome-control-center =
    (final.callPackage
      (prev.path + "/pkgs/by-name/gn/gnome-control-center/package.nix")
      {
        cups = "/run/current-system/sw";
        networkmanagerapplet = "/run/current-system/sw";
        gnome-color-manager = "/run/current-system/sw";
        colord = null;
        colord-gtk4 = null;
        gnome-bluetooth = null;
        networkmanager = null;
        libnma-gtk4 = null;
        modemmanager = null;
        localsearch = null;
        gnome-user-share = null;
        gnome-remote-desktop = null;
        samba = null;
        libjxl = null;
      }
    ).overrideAttrs
      (old: {
        patches = old.patches ++ [ ./patches/gnome-control-center-51.1.patch ];
        # The build platform's twin of the Fil-C GLib generates its D-Bus
        # code for pointer GTypes.
        nativeBuildInputs = map wrapBlueprintCompiler old.nativeBuildInputs ++ [
          final.buildPackages.glib
        ];
        # The System panel's remote-login certificates use GnuTLS, which
        # reached Nixpkgs' build through the inputs left out here.
        buildInputs =
          builtins.filter (d: d != null && !builtins.isString d) old.buildInputs
          ++ [ final.gnutls ];
        mesonFlags = (old.mesonFlags or [ ]) ++ [
          "-Dnetwork=false"
          "-Dbluetooth=false"
          "-Dprinters=false"
          "-Dcolor=false"
          "-Dtests=false"
        ];
        doCheck = false;
        postInstall = backgroundLoaders;
        env = (old.env or { }) // {
          NIX_CFLAGS_LINK = "-enable-filc-jit";
        };
      });

  # GNOME Text Editor's source view. Fifteen signal parameters drop
  # G_SIGNAL_TYPE_STATIC_SCOPE, which a pointer GType cannot take; GLib then
  # copies those arguments, which is only slower. Its tests run on
  # Broadway, as libadwaita's do.
  gtksourceview5 = prev.gtksourceview5.overrideAttrs (old: {
    postPatch = (old.postPatch or "") + ''
      grep -rl G_SIGNAL_TYPE_STATIC_SCOPE gtksourceview \
        | xargs sed -i 's/ *| *G_SIGNAL_TYPE_STATIC_SCOPE//g'
    '';
    nativeCheckInputs = [
      final.pkgsBuildBuild.dbus
      final.pkgsBuildBuild.glibcLocalesUtf8
    ];
    checkPhase = ''
      runHook preCheck
      export XDG_RUNTIME_DIR="$TMPDIR/runtime" HOME="$TMPDIR"
      mkdir -m 700 "$XDG_RUNTIME_DIR"
      ${final.gtk4.out}/bin/gtk4-broadwayd :5 > broadway.log 2>&1 &
      broadway_pid=$!
      sleep 1
      XDG_DATA_DIRS="$XDG_DATA_DIRS:${final.shared-mime-info}/share" \
        GTK_A11Y=none GDK_BACKEND=broadway BROADWAY_DISPLAY=:5 \
        dbus-run-session \
        --config-file=${final.pkgsBuildBuild.dbus}/share/dbus-1/session.conf \
        meson test --no-rebuild --print-errorlogs --timeout-multiplier 10
      kill "$broadway_pid"
      runHook postCheck
    '';
  });

  # The portal frontend without Flatpak, which it uses only for Flatpak's
  # D-Bus interface descriptions and its tests, and which brings in OSTree,
  # GJS and SpiderMonkey. Its tests are off, as Python cannot load the
  # Fil-C libraries they mock.
  xdg-desktop-portal = prev.xdg-desktop-portal.overrideAttrs (old: {
    buildInputs = builtins.filter (d: d != final.flatpak) old.buildInputs;
    mesonFlags = old.mesonFlags ++ [ "-Dflatpak-interfaces=disabled" ];
    doCheck = false;
  });

  # The GNOME portal backend, whose recipe gets the same background loaders
  # as Settings. Its D-Bus code comes from the build platform's twin of the
  # Fil-C GLib, whose gdbus-codegen emits code for pointer GTypes.
  xdg-desktop-portal-gnome = prev.xdg-desktop-portal-gnome.overrideAttrs (old: {
    nativeBuildInputs = old.nativeBuildInputs ++ [ final.buildPackages.glib ];
    postInstall = backgroundLoaders;
  });

  # GNOME Text Editor, with upstream Fil-C's 46.3 animation fix carried over
  # (see ./patches/gnome-text-editor-51.0.patch).
  gnome-text-editor = prev.gnome-text-editor.overrideAttrs (old: {
    patches = (old.patches or [ ]) ++ [
      ./patches/gnome-text-editor-51.0.patch
    ];
    env = (old.env or { }) // {
      NIX_CFLAGS_LINK = "-enable-filc-jit";
    };
  });

  gnome51-apps-tests = import ./tests/apps.nix {
    pkgs = final.pkgsBuildBuild;
    pkgsFilc = final;
  };
}
# libglycin, libglycin-gtk4 and the glycin loaders.
// import ./glycin.nix final prev
