# Overlay for Fil-C ported packages
# Converts the port list from ../ports.nix into a nixpkgs overlay

pkgs: final: prev:
let
  portDSL = import ./default.nix { inherit (pkgs) lib pkgs; };
  portList = import ../ports.nix { inherit pkgs prev final; };

  # A program from the Fil-C sysroot's glibc.
  libcTool =
    name:
    final.runCommand name { meta.mainProgram = name; } ''
      mkdir -p $out/bin
      ln -s ${final.stdenv.cc.libc}/bin/${name} $out/bin/${name}
    '';
in
portDSL.makeOverlay portList final prev
// pkgs.lib.optionalAttrs prev.stdenv.hostPlatform.isFilc {
  ftlc = (final.callPackage ../packages/ftlc.nix { legacy = true; }).overrideAttrs {
    # The slab and arena allocators reconstruct pointers from integer addresses.
    NIX_CFLAGS_COMPILE = "-DFTLC_SYSTEM_MALLOC -DFTLC_ASAN_ARENA";
    patches = [ ./patch/ftlc.patch ];
  };

  # libunwind's unwinder is hand-written assembly without SaRCAsm
  # annotations, and cannot follow Fil-C frames anyway. Packages that check
  # availability (GStreamer, strace, ...) then build without it.
  libunwind = prev.libunwind.overrideAttrs (old: {
    meta = old.meta // {
      badPlatforms = (old.meta.badPlatforms or [ ]) ++ [
        prev.stdenv.hostPlatform.system
      ];
    };
  });

  # Boost 1.87 is the ported release (Context uses ucontext); Nixpkgs'
  # default 1.89 builds its assembly fcontext and fails.
  boost = final.boost187;

  # mount(8) stopped in libmount's NULL-argument probes. Only the full
  # util-linux has mount(8); util-linuxMinimal (libuuid and libblkid for
  # nearly everything) is made from this one, so leave its pname alone.
  util-linux = prev.util-linux.overrideAttrs (
    old:
    pkgs.lib.optionalAttrs (old.pname == "util-linux") {
      patches = (old.patches or [ ]) ++ [
        ../patches/util-linux-libmount-probe-null.patch
      ];
    }
  );

  # Nixpkgs' `openssh` is `opensshPackages.openssh` with /etc/ssh, and its
  # tests build variants with `opensshPackages.openssh.override`. Port that
  # one, so the variants keep the port, and derive `openssh` from it as
  # Nixpkgs does (`prev.openssh` reads this set, and would be ported twice).
  openssh = final.opensshPackages.openssh.override { etcDir = "/etc/ssh"; };
  opensshPackages = prev.opensshPackages // {
    openssh =
      portDSL.applySpec final prev.opensshPackages.openssh
        (portDSL.normalizePortList portList).openssh;
  };

  # The ODBC driver builds its bundled Connector/C submodule, whose export
  # map needs the same fix as mariadb-connector-c (see ports.nix).
  unixodbcDrivers = prev.unixodbcDrivers // {
    mariadb = prev.unixodbcDrivers.mariadb.overrideAttrs (old: {
      postPatch = (old.postPatch or "") + ''
        patch -p1 -d libmariadb < ${../patches/mariadb-connector-c-version-script.patch}
      '';
    });
  };

  # Node.js (V8) is out of scope. Small pure-JS CLIs run on QuickJS through
  # the qnode shim instead; see docs/quickjs-for-node.md.
  qnode = final.callPackage ../packages/qnode { };
  bibtex-tidy = final.callPackage ../packages/qnode/npm-cli.nix { } {
    package = final.buildPackages.bibtex-tidy;
    bins.bibtex-tidy = "bibtex-tidy/bin/bibtex-tidy";
  };
  aasvg = final.callPackage ../packages/qnode/npm-cli.nix { } {
    package = final.buildPackages.aasvg;
    bins.aasvg = "aasvg/main.js";
  };

  # YouTube needs a JavaScript runtime; yt-dlp's default, Deno, is V8.
  # QuickJS is one of its supported runtimes. curl-cffi (curl-impersonate
  # needs Go) and secretstorage (cryptography needs Rust) are optional.
  # pycryptodomex is optional too (yt-dlp has a pure-Python AES), and the
  # build's native Python would dlopen its Fil-C ctypes library and fail.
  yt-dlp =
    (prev.yt-dlp.override {
      # The top-level python3Packages argument splices to the build
      # platform's default Python (3.13), whose hatchling the Fil-C
      # Python 3.12 build cannot import. Use the ported set directly.
      python3Packages = final.python3Packages;
      jsRuntime = final.quickjs;
      withSecretStorage = false;
    }).overridePythonAttrs
      (old: {
        dependencies = builtins.filter (
          d:
          !builtins.elem (d.pname or "") [
            "curl-cffi"
            "pycryptodomex"
          ]
        ) old.dependencies;
      });

  # The pnpm dependency fetcher's output is platform-independent, but it
  # overrides pnpm-fixup-state-db with pnpm's own Node.js, which loses
  # splicing and pulls in the host (Fil-C) Node.js. Run it natively.
  fetchPnpmDeps = prev.lib.makeOverridable (
    args:
    final.buildPackages.fetchPnpmDeps (
      args
      // prev.lib.optionalAttrs (args ? pnpm) {
        pnpm = args.pnpm.__spliced.buildHost or args.pnpm;
      }
    )
  );

  # overrideScope, so that the plugins build against this GStreamer.
  gst_all_1 = prev.gst_all_1.overrideScope (
    gfinal: gprev: {
      # Only the optional PTP clock helper uses Rust. The multimedia core is C.
      gstreamer =
        (gprev.gstreamer.override {
          withRust = false;
          # Native stack unwinding does not understand Fil-C frames.
          withLibunwind = false;
        }).overrideAttrs
          (
            old:
            (import ../toolchain/meson-check-cores.nix { inherit pkgs; }) old
            // {
              patches = (old.patches or [ ]) ++ [
                ./patch/gstreamer-1.24.7.patch
                ../patches/gstreamer-execinfo.patch
              ];
              doCheck = true;
              env = (old.env or { }) // {
                CK_TIMEOUT_MULTIPLIER = "5";
              };
            }
          );
      # GType is a pointer in Fil-C's GLib; upstream Fil-C's 1.24.7 patch,
      # rebased onto 1.26.
      gst-plugins-base = gprev.gst-plugins-base.overrideAttrs (old: {
        patches = (old.patches or [ ]) ++ [
          ./patch/gst-plugins-base-1.26.11.patch
        ];
      });
      gst-plugins-good = gprev.gst-plugins-good.overrideAttrs (old: {
        # Pointer GTypes: pointer once-inits, switches on uintptr_t, and
        # signal parameters without G_SIGNAL_TYPE_STATIC_SCOPE bits.
        patches = (old.patches or [ ]) ++ [
          ../patches/gst-plugins-good-gtype.patch
        ];
        # The deinterlacer's x86 assembly.
        mesonFlags = old.mesonFlags ++ [ "-Dasm=disabled" ];
      });
    }
  );

  linphonePackages = prev.linphonePackages.overrideScope (
    lfinal: lprev: {
      # Python generates sources at build time. As a build input it was
      # the Fil-C Python, which CMake's FindPython3 does not accept as the
      # build machine's interpreter.
      bc-decaf = lprev.bc-decaf.overrideAttrs (old: {
        patches = (old.patches or [ ]) ++ [
          ../patches/bc-decaf-filc-x86-asm.patch
        ];
        nativeBuildInputs = old.nativeBuildInputs ++ [ pkgs.python3 ];
        buildInputs = [ ];
        doCheck = true;
      });
    }
  );

  # See ports/qt5.nix.
  qt5 = prev.qt5.overrideScope (import ./qt5.nix { inherit pkgs final; });

  qt6 = prev.qt6.overrideScope (import ./qt6.nix { inherit pkgs final; });

  # Boehm GC's API on Fil-C's own collector (docs/boehm-on-fugc.md).
  boehmgc = final.callPackage ./boehmgc { inherit (prev) boehmgc; };

  # unixtools takes glibc's getent and getconf only when libc is "glibc", and
  # NetBSD's otherwise, which do not evaluate here. The Fil-C sysroot has
  # glibc's.
  getent = libcTool "getent";
  getconf = libcTool "getconf";
  unixtools = prev.unixtools // {
    inherit (final) getent getconf;
  };

  # The Emacs port (the 30.1 fork, ports.nix) has no GUI; the -nox variants
  # come from Nixpkgs' Emacs scope and would miss the port (and bring native
  # compilation along). emacs30 was its name before Nixpkgs 26.11.
  emacs30 = final.emacs;
  emacs-nox = final.emacs;
  emacs30-nox = final.emacs;

  # Nixpkgs 26.11 moved the abseil-cpp alias to LTS 202608, which has no
  # Fil-C port; without the port protobuf crashes FilPizlonator. Keep the
  # ported 202601 branch until 202608 is ported.
  abseil-cpp = final.abseil-cpp_202601;

  tree-sitter = final.callPackage ./tree-sitter.nix {
    inherit (prev) tree-sitter;
  };

  # jemalloc's API on Fil-C's own allocator (docs/jemalloc-on-fugc.md).
  jemalloc = final.callPackage ./jemalloc { inherit (prev) jemalloc; };
}
// pkgs.lib.optionalAttrs prev.stdenv.hostPlatform.isFilc (
  import ./php.nix { inherit final prev; }
  // import ./nix.nix { inherit pkgs final prev; }
)
