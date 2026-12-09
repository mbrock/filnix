# A Fil-C Rust compiler on the staging toolchain, after upstream deluge's
# build_rustc_impl.sh and Pizlix's rustc-dispatch.
#
# The compiler is Rust 1.90.0 with the patch from projects/rust.projeny
# (./patches/rust-1.90.0.patch). The patch makes the target
# x86_64-unknown-linux-gnu a Fil-C target: rustc runs the Fil-C pass
# pipeline on everything it compiles, links with filcc, and std unwinds on
# the Fil-C runtime's unwinder. rustc itself is a native program, built
# like upstream's: x.py builds stage 1 with the 1.90.0 release as stage 0,
# against the staging Fil-C LLVM (filc0's static libraries) instead of an
# LLVM of its own. The stage 1 std is therefore Fil-C code.
#
# Because the Fil-C target has the build machine's triple, cargo cannot
# tell host units from target units by triple. `rustcDispatch` is the
# RUSTC_WRAPPER that Pizlix uses: units compiled with --target go to the
# Fil-C rustc, and build scripts and proc-macros go to the native 1.90.0
# release, whose proc-macro libraries the Fil-C rustc loads (the patch
# accepts their version string).
{
  lib,
  stdenv,
  fetchurl,
  runCommand,
  writeShellScript,
  autoPatchelfHook,
  zlib,
  python3,
  # The Fil-C C compiler (the staging cc wrapper) and its filc0 LLVM.
  filcc,
  filc0,
}:
let
  version = "1.90.0";

  # The 1.90.0 release: stage 0 for x.py, and the host compiler for cargo.
  dist = stdenv.mkDerivation {
    pname = "rust-dist-bootstrap";
    inherit version;
    src = fetchurl {
      url = "https://static.rust-lang.org/dist/rust-${version}-x86_64-unknown-linux-gnu.tar.xz";
      sha256 = "0rqas7pbjiazmsyjbff2sabkdpdvclzm6swjmkkc1riy5m7rgy5z";
    };
    nativeBuildInputs = [ autoPatchelfHook ];
    buildInputs = [
      stdenv.cc.cc.lib
      zlib
    ];
    postPatch = "patchShebangs .";
    installPhase = ''
      ./install.sh --prefix=$out --disable-ldconfig \
        --components=rustc,cargo,rust-std-x86_64-unknown-linux-gnu
    '';
    dontStrip = true;
  };

  # filc0 installs llvm-config in `out` and the static libraries and
  # headers in `dev`. llvm-config finds them relative to its own real path,
  # so the binary is copied, not linked, next to them.
  llvm = runCommand "filc-llvm-for-rustc" { } ''
    mkdir -p $out/bin $out/lib
    cp ${filc0}/bin/llvm-config $out/bin/
    ln -s ${filc0.dev}/include $out/include
    for f in ${filc0.dev}/lib/*.a; do ln -s $f $out/lib/; done
    $out/bin/llvm-config --link-static --libs x86 ipo lto > /dev/null
  '';

  # The target spec names the linker `filcc`; the patched rustc looks for
  # it in FILC_LINKER_DIR first.
  linkerDir = runCommand "filcc-for-rustc" { } ''
    mkdir -p $out/bin
    ln -s ${filcc}/bin/cc $out/bin/filcc
  '';

  rustc = stdenv.mkDerivation {
    pname = "filc-rustc";
    inherit version;

    src = fetchurl {
      url = "https://static.rust-lang.org/dist/rustc-${version}-src.tar.xz";
      sha256 = "1b6sf0a04viin7sbly8mf264np4jxnzr5c4j6h32znpzj3fsvzkb";
    };

    patches = [ ./patches/rust-1.90.0.patch ];

    nativeBuildInputs = [ python3 ];

    env = {
      FILC_LINKER_DIR = "${linkerDir}/bin";
      FILC_VERSION = "Fil-C staging ${filc0.version or "git"}";
    };

    # x.py writes into the source tree; its configuration is upstream's
    # (build_rustc_impl.sh), minus its libgcc_s redirect, which a Nix gcc
    # does not need. libstdc++ is linked statically, as upstream does, since
    # the rustc driver otherwise finds no libstdc++.so.6 at run time.
    configurePhase = ''
      runHook preConfigure
      cat > config.toml <<EOF
      change-id = 144675
      [build]
      build = "x86_64-unknown-linux-gnu"
      host = ["x86_64-unknown-linux-gnu"]
      target = ["x86_64-unknown-linux-gnu"]
      rustc = "${dist}/bin/rustc"
      cargo = "${dist}/bin/cargo"
      vendor = true
      locked-deps = true
      submodules = false
      docs = false
      extended = false
      tools = []
      optimized-compiler-builtins = false
      [llvm]
      download-ci-llvm = false
      assertions = true
      static-libstdcpp = true
      [rust]
      channel = "stable"
      llvm-libunwind = "no"
      lld = false
      jemalloc = false
      optimize = true
      debug = false
      lto = "off"
      std-features = ["panic-unwind", "std_detect_file_io"]
      codegen-tests = false
      llvm-tools = false
      [target.x86_64-unknown-linux-gnu]
      llvm-config = "${llvm}/bin/llvm-config"
      llvm-has-rust-patches = true
      EOF
      runHook postConfigure
    '';

    buildPhase = ''
      runHook preBuild
      python3 x.py build --stage 1 --config config.toml -j $NIX_BUILD_CORES
      runHook postBuild
    '';

    installPhase = ''
      runHook preInstall
      stage1=build/x86_64-unknown-linux-gnu/stage1
      mkdir -p $out/lib/rustlib
      cp -rL $stage1/bin $out/
      cp -L $stage1/lib/*.so $out/lib/
      cp -rL $stage1/lib/rustlib/x86_64-unknown-linux-gnu $out/lib/rustlib/
      runHook postInstall
    '';

    # The vendored crates are checksummed.
    dontUpdateAutotoolsGnuConfigScripts = true;

    # The sysroot holds Fil-C rlibs and libstd.so; leave them as built.
    dontStrip = true;
    dontPatchELF = true;
    requiredSystemFeatures = [ "big-parallel" ];
  };

  # cargo's RUSTC_WRAPPER: cargo calls it as `wrapper rustc args...`.
  # Host units get the native release and the native cc.
  rustcDispatch = writeShellScript "rustc-dispatch" ''
    shift
    for a in "$@"; do
      case "$a" in
        --target | --target=*) exec ${rustc}/bin/rustc "$@" ;;
      esac
    done
    exec ${dist}/bin/rustc "$@" -C linker=${stdenv.cc}/bin/cc
  '';
in
{
  inherit
    dist
    llvm
    rustc
    rustcDispatch
    ;
  cargo = dist;
}
