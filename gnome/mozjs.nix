# SpiderMonkey 115, the JavaScript engine gjs 1.80 (and so GNOME Shell 46)
# needs. Nixpkgs 26.11 only has 140.
#
# Pizlix's patch (projects/mozjs.projeny on deluge) is the substantive port:
# JS values and ids box pointers instead of NaN-boxing them, the GC's heap
# layout and barriers keep capabilities, and the JIT is off, so scripts run
# in the interpreter. It also removes the Rust parts, so this builds without
# a Rust compiler. The build follows Nixpkgs 24.05's spidermonkey recipe.
{
  lib,
  stdenv,
  fetchurl,
  buildPackages,
  m4,
  perl,
  pkg-config,
  python312,
  which,
  zip,
  icu,
  readline,
  zlib,
}:
stdenv.mkDerivation {
  pname = "spidermonkey";
  version = "115.10.0";

  src = fetchurl {
    url = "http://archive.ubuntu.com/ubuntu/pool/main/m/mozjs115/mozjs115_115.10.0.orig.tar.xz";
    hash = "sha256-n1mnNM1dVESxr8L4PBx8gJj8eBwEv4VlUPZPJA5kQhk=";
  };

  patches = [
    # Nixpkgs': find ICU through pkg-config when cross compiling.
    ./patches/mozjs-always-check-for-pkg-config.patch
    ./patches/mozjs-allow-system-icu-on-bootstrapped-sysroot.patch
    ./patches/firefox-115.10.0.patch
    # Ours: the public headers' inline zone, chunk and slot lookups rebuild
    # pointers from integers, which drops their capability in an embedder
    # such as gjs built without optimization. They now derive the pointer
    # from the cell pointer, as Pizlix's internal GC code does.
    ./patches/mozjs-filc-public-pointers.patch
  ];

  outputs = [
    "out"
    "dev"
  ];
  setOutputFlags = false; # configure only understands --includedir

  depsBuildBuild = [ buildPackages.stdenv.cc ];

  nativeBuildInputs = [
    m4
    perl
    pkg-config
    # Mozbuild 115 uses ast.Str, which Python 3.14 removed.
    python312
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
    # SpiderMonkey's host is the build machine. Mozbuild does not know the
    # gnufilc0 environment, and a Fil-C binary is a GNU/Linux one to it.
    "--host=${stdenv.buildPlatform.config}"
    "--target=x86_64-pc-linux-gnu"
  ];
  configurePlatforms = [ ];

  enableParallelBuilding = true;

  # On Linux, Mozilla compiles everything under #pragma GCC visibility
  # push(hidden) and wraps the system headers it lists to put default
  # visibility back. libc++'s C++ headers, such as <string>, are not on
  # that list (libstdc++ declares its own visibility), so libmozjs referred
  # to std::string members as hidden symbols and could not link against
  # libc++.so. Use -fvisibility=hidden instead, as Mozilla does on macOS:
  # it hides SpiderMonkey's own definitions but not references to other
  # libraries.
  postPatch = ''
    sed -i '/^def visibility_flags/,/^$/ s/if target.kernel == "Darwin":/if True:/' \
      build/moz.configure/toolchain.configure
    grep -A3 '^def visibility_flags' build/moz.configure/toolchain.configure | grep -q 'if True:'
  '';

  preConfigure = ''
    export LIBXUL_DIST=$out
    export PYTHON="${buildPackages.python312.interpreter}"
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
    moveToOutput bin/js115-config "$dev"
    rm -f $out/lib/libjs_static.ajs
  '';

  meta = {
    description = "Mozilla's JavaScript engine, 115 ESR, ported to Fil-C by Pizlix";
    homepage = "https://spidermonkey.dev/";
    license = lib.licenses.mpl20;
    platforms = lib.platforms.linux;
  };
}
