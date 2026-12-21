# This file collects the per-system flake checks for Fil-C toolchains, ports,
# GNOME, NixOS/finix images, and nanofil.
{
  self,
  finix,
  nixlib,
  system,
  set,
}:
let
  inherit (set)
    pkgs
    filcc
    filcc-staging
    pkgsFilc
    php84_25
    pkgsFilcStaging
    pkgsFilcGnome
    pkgsFilcGnome51
    sarcasm-prolog
    zstd-sarcasm
    projeny
    baseline
    nixosImage
    nanofil-sfi
    ;

  glibmmChecks = import ../tests/glibmm.nix { inherit pkgs pkgsFilc; };

  nanofilChecks = import ./nanofil-checks.nix {
    inherit
      pkgs
      filcc-staging
      pkgsFilcStaging
      nanofil-sfi
      ;
  };
in
{
  # Bare ports that land on another attribute than the one written.
  port-names = import ../tests/port-names.nix { inherit pkgs pkgsFilc; };
  port-version-refresh = import ../tests/port-version-refresh.nix {
    inherit pkgs pkgsFilc;
  };
  staging-fork-regressions = import ../tests/fork-regressions.nix {
    pkgsFilc = pkgsFilcStaging;
  };
  staging-llvm-jit = import ../tests/llvm-jit.nix {
    pkgsFilc = pkgsFilcStaging;
    sharedCache = true;
  };
  llvm-jit = import ../tests/llvm-jit.nix { inherit pkgsFilc; };
  # GLES2 on Mesa's llvmpipe, whose shaders the runtime's JIT compiles.
  gnome-llvmpipe = pkgsFilcGnome.callPackage ../gnome/tests/llvmpipe.nix { };
  # WebM and Ogg clips through GStreamer 1.24 to fake sinks.
  gnome-gstreamer = pkgsFilcGnome.callPackage ../gnome/tests/gstreamer.nix { };
  # The same clips through GStreamer 1.28 in the GNOME 51 set.
  gnome51-gstreamer =
    pkgsFilcGnome51.callPackage ../gnome/tests/gstreamer.nix
      { };
}
# GNOME 51's base libraries and Mesa (gnome/51), checked in the
# sandbox. glib-enums is left out: it builds a Fil-C Meson, which
# pulls in a Fil-C LLVM.
// nixlib.mapAttrs' (n: v: nixlib.nameValuePair "gnome51-${n}" v) (
  removeAttrs pkgsFilcGnome51.gnome51-base-tests [ "glib-enums" ]
  // {
    inherit (pkgsFilcGnome51.mesa.tests) llvmpipe shaders;
    apps-libadwaita = pkgsFilcGnome51.gnome51-apps-tests.libadwaita;
    apps-vte = pkgsFilcGnome51.gnome51-apps-tests.vte;
  }
)
// nanofilChecks
// nixlib.optionalAttrs (system == "x86_64-linux") {
  fil-rust-statx = pkgsFilc.filRustPlatform.rustc.tests.statx;
  fil-rust = import ../tests/fil-rust.nix {
    inherit pkgs;
    systemPkgs = set.pkgsFilcSystem.nixos;
  };
  # Boots the exact nixos-image file and checks its userland.
  nixos-image-boot = nixosImage.check;
}
// {
  staging-sealed-closures = import ../tests/sealed-closures.nix {
    pkgsFilc = pkgsFilcStaging;
  };
  staging-cxx-coroutines = import ../tests/cxx-coroutines.nix {
    pkgsFilc = pkgsFilcStaging;
  };
  staging-fenv = import ../tests/fenv.nix {
    pkgsFilc = pkgsFilcStaging;
  };
  staging-gc-local-arrays = import ../tests/gc-local-arrays.nix {
    pkgsFilc = pkgsFilcStaging;
  };
  staging-link-hygiene = import ../tests/link-hygiene.nix {
    pkgsFilc = pkgsFilcStaging;
  };
  staging-wrapper-roles = import ../tests/wrapper-roles.nix {
    pkgsFilc = pkgsFilcStaging;
  };
  staging-zmark-shared = import ../tests/zmark-shared.nix {
    inherit pkgs;
    pkgsFilc = pkgsFilcStaging;
  };
  staging-sarcasm = import ../tests/sarcasm.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  staging-sarcasm-fixes = import ../tests/sarcasm-fixes.nix {
    inherit pkgs;
    filcc = filcc-staging;
  };
  unsafe-call-boundary = import ../tests/unsafe-call-boundary.nix {
    inherit pkgs filcc;
  };
  sarcasm-prolog = import ../tests/sarcasm-prolog.nix {
    inherit pkgs filcc sarcasm-prolog;
    trealla = pkgsFilc.trealla;
  };
  trealla = import ../tests/trealla.nix {
    inherit pkgs filcc;
    trealla = pkgsFilc.trealla;
  };
  zstd-sarcasm = import ../tests/zstd-sarcasm.nix {
    inherit pkgs filcc;
    zstd = zstd-sarcasm;
  };
  baseline = baseline.baseline;
  openssl-sarcasm = import ../tests/openssl-sarcasm.nix {
    inherit pkgs filcc;
    openssl = pkgsFilc.openssl-sarcasm;
  };
  sarcasm = import ../tests/sarcasm.nix { inherit pkgs filcc; };
  sarcasm-fixes = import ../tests/sarcasm-fixes.nix {
    inherit pkgs filcc;
  };
  libtool-symbols = import ../tests/libtool-symbols.nix {
    inherit pkgs filcc;
  };
  inherit projeny;
  libffi = import ../tests/libffi.nix {
    inherit pkgs filcc;
    inherit (pkgsFilc) libffi;
  };
  gtk2-runtime = import ../tests/gtk2-runtime.nix {
    inherit pkgs pkgsFilc;
  };
  gtk3-runtime = import ../tests/gtk-runtime.nix {
    inherit pkgs pkgsFilc;
    major = 3;
  };
  gnutls-tls = import ../tests/gnutls-tls.nix {
    inherit pkgs pkgsFilc;
  };
  # The StealMyBitcoin exploit works end to end on the unstripped
  # Nixpkgs PHP 8.4.25 and is thwarted by pkgsFilc.php84_25, the
  # same vulnerable release under Fil-C (docs/php.md).
  php-stealmybitcoin = import ../tests/php-stealmybitcoin.nix {
    inherit pkgs;
    native =
      (
        (pkgs.php84.override {
          version = "8.4.25";
          hash = "sha256-lSzMF4Uma5WPSh3PxYDgjqu7efRCItHv8ZK82Y2R9uM=";
        }).overrideAttrs
          (old: {
            dontStrip = true;
            separateDebugInfo = false;
          })
      ).withExtensions
        (
          { enabled, ... }:
          map (
            ext:
            if ext.extensionName == "pcntl" then
              ext.overrideAttrs (old: {
                # Nix sandboxes may exclude CPU 0. Exercise affinity on
                # allowed CPUs rather than assuming CPUs 0 and 1 exist.
                postPatch = (old.postPatch or "") + ''
                  substituteInPlace ext/pcntl/tests/pcntl_cpuaffinity.phpt \
                    --replace-fail '$mask = [0, 1];' \
                      '$mask = array_slice(pcntl_getcpuaffinity(), 0, 2);' \
                    --replace-fail '["0", "1"]' 'array_map("strval", $mask)'
                '';
              })
            else
              ext
          ) enabled
        );
    filc = php84_25;
  };
  utf8-locale = import ../tests/locale.nix { inherit pkgsFilc; };
  pthread-pi = import ../tests/pthread-pi.nix { inherit pkgsFilc; };
  pthread-spin = import ../tests/pthread-spin.nix { inherit pkgsFilc; };
  fenv = import ../tests/fenv.nix { inherit pkgsFilc; };
  glibc-dirwalk = import ../tests/glibc-dirwalk.nix { inherit pkgsFilc; };
  glibc-settimezone = import ../tests/glibc-settimezone.nix {
    inherit pkgsFilc;
  };
  glibc-syscall-fallbacks = import ../tests/glibc-syscall-fallbacks.nix {
    inherit pkgsFilc;
  };
  runtime-prctl-caps = import ../tests/runtime-prctl-caps.nix {
    inherit pkgsFilc;
  };
  native-exceptions-table = import ../tests/native-exceptions-table.nix {
    inherit pkgs;
  };
  # Boots finixConfigurations.filc-demo; see finix/test.nix.
  finix-filc-demo = import ../finix/test.nix {
    inherit pkgs finix;
    filnix = self;
  };
  wrapper-roles = import ../tests/wrapper-roles.nix { inherit pkgsFilc; };
  gc-local-arrays = import ../tests/gc-local-arrays.nix { inherit pkgsFilc; };
  pch-union = import ../tests/pch-union.nix { inherit pkgsFilc; };
  nix-eval = import ../tests/nix-eval.nix { inherit pkgsFilc; };
  perl-xs-pointers = import ../tests/perl-xs-pointers.nix { inherit pkgsFilc; };
  python-decimal = import ../tests/python-decimal.nix { inherit pkgsFilc; };
  python-protobuf = import ../tests/python-protobuf.nix {
    inherit pkgs pkgsFilc;
  };
  cxx-coroutines = import ../tests/cxx-coroutines.nix { inherit pkgsFilc; };
  pointer-tagging = import ../tests/pointer-tagging.nix { inherit pkgsFilc; };
  link-hygiene = import ../tests/link-hygiene.nix { inherit pkgsFilc; };
  fork-regressions = import ../tests/fork-regressions.nix {
    inherit pkgsFilc;
    suite = "release";
  };
  icu = import ../tests/icu.nix {
    inherit pkgs pkgsFilc;
  };
  boost-context = import ../tests/boost-context.nix { inherit pkgsFilc; };
  qnode = import ../tests/qnode.nix { inherit pkgs pkgsFilc; };
  protobuf = import ../tests/protobuf.nix { inherit pkgs pkgsFilc; };
  protobuf_33 = import ../tests/protobuf.nix {
    inherit pkgs pkgsFilc;
    protobuf = pkgsFilc.protobuf_33;
  };
  protobuf_21 = import ../tests/protobuf.nix {
    inherit pkgs pkgsFilc;
    protobuf = pkgsFilc.protobuf_21;
  };
  re2 = import ../tests/re2.nix { inherit pkgs pkgsFilc; };
  emacs-treesit = import ../tests/emacs-treesit.nix {
    inherit pkgs pkgsFilc;
  };
  libsoup3-runtime = import ../tests/libsoup.nix {
    inherit pkgs pkgsFilc;
  };
  gi-link-environment = import ../tests/gi-link-environment.nix {
    inherit pkgs pkgsFilc;
  };
  generator-precedence = import ../tests/generator-precedence.nix {
    inherit pkgs pkgsFilc;
  };
  media-foundations = import ../tests/media-foundations.nix {
    inherit pkgs pkgsFilc;
  };
  graphite2-runtime = import ../tests/graphite2.nix {
    inherit pkgs pkgsFilc;
  };
  glib-atomic = import ../tests/glib-atomic.nix { inherit pkgs pkgsFilc; };
  glib-gtype = import ../tests/glib-gtype.nix { inherit pkgs pkgsFilc; };
  glib-enums = import ../tests/glib-enums.nix { inherit pkgs pkgsFilc; };
  dbus-glib = import ../tests/dbus-glib.nix { inherit pkgs pkgsFilc; };
  inherit (glibmmChecks) glibmm glibmm_2_68;
  gtkmm3-runtime = import ../tests/gtkmm.nix {
    inherit pkgs pkgsFilc;
    major = 3;
  };
  gtkmm4-runtime = import ../tests/gtkmm.nix {
    inherit pkgs pkgsFilc;
    major = 4;
  };
  glib-networking = import ../tests/glib-networking.nix {
    inherit pkgs pkgsFilc;
  };
  pygobject = import ../tests/pygobject.nix {
    inherit pkgs pkgsFilc;
  };
  gtk4-runtime = import ../tests/gtk-runtime.nix {
    inherit pkgs pkgsFilc;
    major = 4;
  };
}
