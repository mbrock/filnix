# SpiderMonkey 140, the JavaScript engine gjs 1.90 (and so GNOME Shell 51)
# needs, on the staging toolchain.
#
# ./patches/firefox-140.17.0.patch is Pizlix's SpiderMonkey 115 port
# (projects/mozjs.projeny on deluge), forward-ported to 140 together with
# the GNOME 46 set's fix to the public headers (../mozjs-filc-public-pointers
# in ../patches). JS values carry their cell pointer beside the NaN-boxed
# bits, the GC keeps capabilities when it derives chunk and arena pointers,
# the nursery and compaction are off so cells never move, and the JIT is
# off, so scripts run in the interpreter.
#
# Unlike 115, SpiderMonkey 140 cannot drop its Rust: Intl's segmenter,
# calendars and bidi go through ICU4X, so the build compiles the jsrust
# crate (encoding_rs, ICU4X, wast) with the Fil-C rustc from ../rust.nix.
# Cargo runs through that compiler's dispatch wrapper, so the crates
# linked into libmozjs are Fil-C code and only build scripts and
# proc-macros are native. The recipe otherwise follows Nixpkgs'.
{
  lib,
  stdenv,
  fetchurl,
  buildPackages,
  m4,
  perl,
  pkg-config,
  python313,
  rust-cbindgen,
  which,
  zip,
  icu,
  readline,
  zlib,
  # Nixpkgs' spidermonkey_140 patches: pkg-config for ICU, and XP_UNIX in
  # mozjs-140.pc.
  nixpkgsPatches,
}:
let
  rust = buildPackages.callPackage ../rust.nix {
    filcc = stdenv.cc;
    filc0 = stdenv.cc.components.filc0;
  };
in
stdenv.mkDerivation (finalAttrs: {
  pname = "spidermonkey";
  version = "140.17.0";

  outputs = [
    "out"
    "dev"
  ];

  src = fetchurl {
    url = "mirror://mozilla/firefox/releases/${finalAttrs.version}esr/source/firefox-${finalAttrs.version}esr.source.tar.xz";
    hash = "sha512-xWn08ey63sTCSrYK9sj/A/bBKS57JEbtynzG9Vdb2NmOPunvuYd+upi9sVNUpMQmBRX4xv2aqdGYsmci9grl9A==";
  };

  patches = nixpkgsPatches ++ [ ./patches/firefox-140.17.0.patch ];

  setOutputFlags = false; # configure only understands --includedir

  depsBuildBuild = [ buildPackages.stdenv.cc ];

  nativeBuildInputs = [
    m4
    perl
    pkg-config
    python313
    rust-cbindgen
    which
    zip
    buildPackages.llvmPackages.llvm # llvm-objdump
  ];

  buildInputs = [
    icu
    readline
    zlib
  ];

  configureFlags = [
    "--with-intl-api"
    "--with-system-icu"
    "--with-system-zlib"
    "--enable-optimize"
    "--enable-readline"
    "--enable-release"
    "--enable-shared-js"
    "--disable-jit"
    "--disable-debug"
    "--disable-jemalloc"
    "--disable-strip"
    "--disable-tests"
    "--includedir=${placeholder "dev"}/include"
    # SpiderMonkey's host is the build machine. Mozbuild does not know the
    # gnufilc0 environment, and a Fil-C binary is a GNU/Linux one to it.
    "--host=${stdenv.buildPlatform.config}"
    "--target=x86_64-pc-linux-gnu"
  ];
  configurePlatforms = [ ];

  env = {
    RUSTC = "${rust.rustc}/bin/rustc";
    CARGO = "${rust.cargo}/bin/cargo";
    # Units built with --target go to the Fil-C rustc, the rest (build
    # scripts, proc-macros) to the native release; see ../rust.nix.
    RUSTC_WRAPPER = "${rust.rustcDispatch}";
    CARGO_NET_OFFLINE = "true";
  };

  enableParallelBuilding = true;

  # On Linux, Mozilla compiles everything under #pragma GCC visibility
  # push(hidden) and wraps the system headers it lists to put default
  # visibility back. libc++'s C++ headers are not on that list, so libmozjs
  # referred to std::string members as hidden symbols and could not link
  # against libc++.so. Use -fvisibility=hidden instead, as Mozilla does on
  # macOS: it hides SpiderMonkey's own definitions but not references to
  # other libraries.
  postPatch = ''
    sed -i '/^def visibility_flags/,/^$/ s/if target.kernel in ("Darwin", "FreeBSD", "OpenBSD"):/if True:/' \
      build/moz.configure/toolchain.configure
    grep -A3 '^def visibility_flags' build/moz.configure/toolchain.configure | grep -q 'if True:'

    # Mozilla links the jsrust staticlib with -Clto. With the Fil-C rustc,
    # LTO internalizes the #[no_mangle] C API of the dependency crates
    # (encoding_c, ICU4X's capi): it keeps the plain names exported, but
    # the definitions are pizlonated_<name>, so libmozjs fails to link.
    # Without LTO each crate keeps its own exports.
    substituteInPlace config/makefiles/rust.mk \
      --replace-fail 'cargo_rustc_flags += -Clto$(if $(filter full,$(MOZ_LTO_RUST_CROSS)),=fat)' ""
  '';

  preConfigure = ''
    export MOZBUILD_STATE_PATH=$TMPDIR/mozbuild
    export HOME=$TMPDIR
    export LIBXUL_DIST=$out
    export PYTHON="${buildPackages.python313.interpreter}"
    export M4=m4
    export AWK=awk
    export AS=$CC
    export AC_MACRODIR=$PWD/build/autoconf/
    patchShebangs build/cargo-linker
    mkdir obj
    cd obj
    configureScript=../js/src/configure
  '';

  preFixup = ''
    moveToOutput bin/js140-config "$dev"
    rm -f $out/lib/libjs_static.ajs
  '';

  passthru = {
    inherit rust;
    tests.run = buildPackages.callPackage ./tests/spidermonkey.nix {
      spidermonkey_140 = finalAttrs.finalPackage;
    };
  };

  meta = {
    description = "Mozilla's JavaScript engine, 140 ESR, ported to Fil-C after Pizlix's 115 port";
    homepage = "https://spidermonkey.dev/";
    license = lib.licenses.mpl20;
    platforms = lib.platforms.linux;
    mainProgram = "js140";
  };
})
