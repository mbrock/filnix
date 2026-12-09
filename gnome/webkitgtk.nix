# WebKitGTK 2.44.3 with the webkitgtk-6.0 API on GTK 4, the engine under
# Epiphany.
#
# The patch is Pizlix's (projects/webkitgtk-2.44.3 on deluge). JavaScriptCore
# runs on its portable C interpreter (CLoop): there is no JIT, no
# WebAssembly and no sampling profiler, since Fil-C cannot run generated
# machine code. bmalloc and libpas give way to the system allocator, which
# under Fil-C is the garbage-collected heap. Most of the patch replaces
# pointer tricks that a capability cannot survive: tagged and compacted
# pointers (CompactPtr, Packed, StructureID), heap lookups from a cell's
# address, and switches on a GType, which is a pointer under Fil-C.
#
# The configuration follows Pizlix's build script, which uses
# DEVELOPER_MODE so that the library has no version script: its symbol
# patterns do not match pizlonated names. At run time DEVELOPER_MODE adds
# environment overrides (WEBKIT_EXEC_PATH, WEBKIT_INJECTED_BUNDLE_PATH) in
# front of the installed helper paths, and the patch turns off the test
# suites and the performance tests it would otherwise build.
#
# With withMedia, <video>, <audio> and Web Audio play through GStreamer, as
# in Pizlix (gnome/media.nix pins the GStreamer they need). Without it they
# are off. WebRTC, MediaStream, MediaRecorder and WebCodecs are off either
# way: they need a camera, libwebrtc or encoders. The web process runs
# without the bubblewrap sandbox, as in Pizlix, and without GObject
# introspection. The library draws through Mesa's llvmpipe when it
# composites, so its programs are linked with -enable-filc-jit.
{
  lib,
  stdenv,
  fetchurl,
  callPackage,
  buildPackages,
  pkgsBuildBuild,
  cmake,
  ninja,
  pkg-config,
  perl,
  python3,
  ruby,
  gperf,
  bison,
  flex,
  gettext,
  unifdef,
  glib,
  gtk4,
  libsoup_3,
  at-spi2-core,
  cairo,
  enchant_2,
  fontconfig,
  freetype,
  harfbuzz,
  icu,
  lcms2,
  libdrm,
  libepoxy,
  libgcrypt,
  libgpg-error,
  libglvnd,
  libjpeg,
  libpng,
  libsecret,
  libtasn1,
  libwebp,
  libxkbcommon,
  libxml2,
  libxslt,
  mesa,
  sqlite,
  wayland,
  wayland-protocols,
  zlib,
  gst_all_1,
  withMedia ? false,
}:
stdenv.mkDerivation (finalAttrs: {
  pname = "webkitgtk";
  version = "2.44.3";
  name = "webkitgtk-${finalAttrs.version}+abi=6.0";

  outputs = [
    "out"
    "dev"
  ];

  src = fetchurl {
    url = "https://webkitgtk.org/releases/webkitgtk-${finalAttrs.version}.tar.xz";
    hash = "sha256-3ILQQuysqYGkhSNXwG5SNXQzGc8QqUzTatQbl4g6C1Q=";
  };

  patches = [ ./patches/webkitgtk-2.44.3.patch ];

  # CMake 4 rejects the framework check when a framework is linked into
  # nothing, since the empty variable leaves STREQUAL and IN_LIST without
  # an operand; quoting keeps the operand.
  postPatch = ''
    patchShebangs .
    substituteInPlace Source/cmake/WebKitMacros.cmake --replace-fail \
      '(''${framework} STREQUAL ''${_linked_into}) OR (NOT ''${_linked_into} IN_LIST' \
      '("''${framework}" STREQUAL "''${_linked_into}") OR (NOT "''${_linked_into}" IN_LIST'
  '';

  # Keep cmake's find_program from picking the target gettext out of
  # CMAKE_PREFIX_PATH, as Nixpkgs does for cross builds.
  preConfigure = ''
    cmakeFlags+=" -DCMAKE_IGNORE_PATH=${lib.getBin gettext}/bin"
  '';

  cmakeFlags = [
    "-DPORT=GTK"
    "-DUSE_GTK4=ON"
    "-DUSE_SOUP2=OFF"
    "-DENABLE_JIT=OFF"
    "-DENABLE_C_LOOP=ON"
    "-DENABLE_SAMPLING_PROFILER=OFF"
    "-DENABLE_WEBASSEMBLY=OFF"
    "-DUSE_SYSTEM_MALLOC=ON"
    "-DDEVELOPER_MODE=ON"
    "-DDEVELOPER_MODE_FATAL_WARNINGS=OFF"
    "-DENABLE_MINIBROWSER=ON"
    "-DENABLE_DOCUMENTATION=OFF"
    "-DENABLE_INTROSPECTION=OFF"
    "-DENABLE_WEBDRIVER=OFF"
    "-DENABLE_GAMEPAD=OFF"
    "-DENABLE_JOURNALD_LOG=OFF"
    "-DENABLE_BUBBLEWRAP_SANDBOX=OFF"
    "-DENABLE_X11_TARGET=OFF"
    "-DENABLE_XSLT=ON"
    "-DENABLE_SPELLCHECK=ON"
    "-DUSE_LIBSECRET=ON"
    "-DUSE_LIBBACKTRACE=OFF"
    "-DUSE_LIBHYPHEN=OFF"
    "-DUSE_WOFF2=OFF"
    "-DUSE_JPEGXL=OFF"
    "-DUSE_AVIF=OFF"
    "-DENABLE_VIDEO=${if withMedia then "ON" else "OFF"}"
    "-DENABLE_WEB_AUDIO=${if withMedia then "ON" else "OFF"}"
    "-DENABLE_MEDIA_STREAM=OFF"
    "-DENABLE_MEDIA_RECORDER=OFF"
    "-DENABLE_WEB_RTC=OFF"
    "-DENABLE_WEB_CODECS=OFF"
    "-DWAYLAND_SCANNER=${lib.getBin buildPackages.wayland-scanner}/bin/wayland-scanner"
  ]
  ++ lib.optionals withMedia [
    # GStreamer's GL library passes EGL contexts around as integers
    # (guintptr), so the context WebKit hands its GL video sink reaches Mesa
    # without a capability and Fil-C stops the web process. The sink
    # without GL uploads frames itself, which llvmpipe would do anyway.
    "-DUSE_GSTREAMER_GL=OFF"
  ];

  # Every program linked here may load llvmpipe.
  env.NIX_CFLAGS_LINK = "-enable-filc-jit";

  depsBuildBuild = [
    buildPackages.stdenv.cc
    pkgsBuildBuild.pkg-config
  ];

  nativeBuildInputs = [
    cmake
    ninja
    pkg-config
    perl
    perl.pkgs.FileCopyRecursive # copy-user-interface-resources.pl
    python3
    ruby
    gperf
    bison
    flex
    gettext
    unifdef
    glib # glib-compile-resources, gdbus-codegen
  ];

  buildInputs = [
    at-spi2-core
    cairo
    enchant_2
    fontconfig
    freetype
    harfbuzz
    icu
    lcms2
    libdrm
    libepoxy
    libgcrypt
    libgpg-error
    libglvnd
    libjpeg
    libpng
    libsecret
    libtasn1
    libwebp
    libxkbcommon
    libxml2
    libxslt
    mesa # gbm
    sqlite
    wayland
    wayland-protocols
    zlib
  ]
  ++ lib.optionals withMedia [
    gst_all_1.gstreamer
    gst_all_1.gst-plugins-base
    gst_all_1.gst-plugins-bad
  ];

  propagatedBuildInputs = [
    gtk4
    libsoup_3
  ];

  enableParallelBuilding = true;
  requiredSystemFeatures = [ "big-parallel" ];

  # jsc and a page load in a WebKitWebView (tests/webkitgtk.nix).
  passthru.tests = {
    smoke = callPackage ./tests/webkitgtk.nix {
      webkitgtk_6_0 = finalAttrs.finalPackage;
    };
  }
  // lib.optionalAttrs withMedia {
    # A <video> plays for two seconds (tests/webkitgtk-media.nix).
    media = callPackage ./tests/webkitgtk-media.nix {
      webkitgtk_6_0 = finalAttrs.finalPackage;
    };
  };

  meta = {
    description = "WebKitGTK 2.44 (GTK 4), ported to Fil-C by Pizlix";
    homepage = "https://webkitgtk.org/";
    license = lib.licenses.bsd2;
    platforms = lib.platforms.linux;
  };
})
