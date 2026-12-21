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
# accepts their version string). A consumer must therefore always pass
# --target x86_64-unknown-linux-gnu to cargo (CARGO_BUILD_TARGET does it);
# without it the wrapper sends the package's own code to the native rustc.
#
# `rustc.tests.filrustc` runs upstream's Fil-Rust regression suite
# (filrustc/run-tests at the staging pin) against this compiler.
{
  lib,
  stdenv,
  fetchurl,
  runCommand,
  writeShellScript,
  fetchgit,
  ruby,
  coreutils,
  autoPatchelfHook,
  zlib,
  python3,
  rustPlatform,
  # The Fil-C C compiler (the staging cc wrapper) and its filc0 LLVM.
  filcc,
  filc0,
}:
let
  version = "1.90.0";

  # The fil-c revision the staging toolchain is built from.
  pin = lib.importJSON ../lib/filc-staging.json;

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

  rustc = stdenv.mkDerivation (finalAttrs: {
    pname = "filc-rustc";
    inherit version;

    src = fetchurl {
      url = "https://static.rust-lang.org/dist/rustc-${version}-src.tar.xz";
      sha256 = "1b6sf0a04viin7sbly8mf264np4jxnzr5c4j6h32znpzj3fsvzkb";
    };

    patches = [
      ./patches/rust-1.90.0.patch
      # The x86-64 C ABI passes an aggregate's pointer eightbytes as `ptr`,
      # as Fil-C clang does, so they keep their capabilities (tests.c-abi).
      ./patches/rust-1.90.0-filc-c-abi-pointers.patch
      ./patches/rust-1.90.0-statx.patch
    ];

    # std's vendored libc gets the epoll_event layout of Fil-C's glibc too.
    # std itself makes no epoll calls, so this matters only to code that
    # reaches this libc through rustc_private. The native compiler shares the
    # crate and makes no epoll calls either.
    postPatch = ''
      python3 -I ${./rust-crates.py} in-place libc vendor/libc-0.2.174
    '';

    nativeBuildInputs = [ python3 ];

    env = {
      FILC_LINKER_DIR = "${linkerDir}/bin";
      FILC_VERSION = "Fil-C staging ${pin.url} ${pin.coreRev}";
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

    passthru.tests = {
      filrustc = filrustcTests finalAttrs.finalPackage;
      c-abi = cAbiTests finalAttrs.finalPackage;
      epoll = epollTests;
      statx = runCommand "filc-rustc-statx" { } ''
        ${finalAttrs.finalPackage}/bin/rustc --crate-name probe ${./tests/rust-statx.rs} -o probe
        printf hello > file
        ln -s file link
        # Each process must hit an error before std caches statx support.
        FILC_EXIT_ON_PANIC=1 ./probe missing 2
        FILC_EXIT_ON_PANIC=1 ./probe file/child 20
        touch $out
      '';
    };
  });

  # Small aggregates that hold pointers, crossing the x86-64 C ABI between
  # filcc and Fil-C Rust in both directions (./tests/rust-c-abi).
  # They travel in registers, and each pointer must keep its capability,
  # which needs rustc to type a pointer eightbyte as `ptr`, as clang does.
  # A dropped capability traps on the first read, and FILC_EXIT_ON_PANIC
  # turns that into exit code 42.
  cAbiTests =
    rustc:
    runCommand "filc-rustc-c-abi-tests" { } ''
      expected='rust returns pair 1
      rust returns union 2
      rust returns result 3
      rust returns slice 15
      rust returns float ptr 8
      c passes slice 6
      c passes pair 40
      c passes union 50
      c passes two 601
      rust returns hidden 9
      c passes hidden 400
      c passes on stack 27
      rust calls c 70'
      for opt in 0 2; do
        ${rustc}/bin/rustc --edition 2021 --crate-type staticlib -C opt-level=$opt \
          -C panic=abort ${./tests/rust-c-abi/abi.rs} -o libabi$opt.a
        ${filcc}/bin/cc -O$opt ${./tests/rust-c-abi/main.c} libabi$opt.a \
          -o abi$opt -lpthread -ldl -lm
        FILC_EXIT_ON_PANIC=1 ./abi$opt > out$opt
        diff -u <(echo "$expected" | sed 's/^ *//') out$opt
      done
      cp out2 $out
    '';

  # A program that registers a pipe with epoll under a key, through the libc
  # crate and through rustix 1.1 and 0.38, and reads the key back from
  # epoll_wait (./tests/rust-epoll). cargo builds it as any program is
  # built, through rustcDispatch, so it checks the crates' rewritten
  # epoll_event and rustix's libc backend; with the kernel's packed layout
  # the key comes back from the wrong bytes.
  epollVendor = rustPlatform.fetchCargoVendor {
    name = "filc-epoll-check";
    src = ./tests/rust-epoll;
    hash = "sha256-AunRmHCCSbU34CftgBx0LHc4MWnx025acFz1vWocZTw=";
  };
  epollTests = stdenv.mkDerivation {
    name = "filc-rustc-epoll-tests";
    src = ./tests/rust-epoll;
    env = {
      RUSTC = "${rustc}/bin/rustc";
      RUSTC_WRAPPER = "${rustcDispatch}";
      CARGO_BUILD_TARGET = "x86_64-unknown-linux-gnu";
      CARGO_NET_OFFLINE = "true";
    };
    buildPhase = ''
      export HOME=$TMPDIR
      mkdir -p .cargo
      cat > .cargo/config.toml <<EOF
      [source.crates-io]
      replace-with = "vendored-sources"
      [source.vendored-sources]
      directory = "${epollVendor}/source-registry-0"
      EOF
      ${dist}/bin/cargo build --release --frozen
      FILC_EXIT_ON_PANIC=1 target/x86_64-unknown-linux-gnu/release/filc-epoll-check > log
      cat log
    '';
    installPhase = "cp log $out";
  };

  # Upstream's Fil-Rust suite, laid out as run-tests expects a fil-c
  # checkout: rust-build/filrustc is the compiler, build/bin/filcc its
  # linker, and build/bin/clang compiles the .ll tests. Here clang is the
  # staging cc wrapper around filc0's clang, since a bare filc0 clang has no
  # Fil-C sysroot to link against.
  filrustcTests =
    rustc:
    stdenv.mkDerivation {
      name = "filrustc-tests";
      src = fetchgit {
        name = "filrustc-src";
        inherit (pin) url;
        # The tests come from a child of the staging pin whose only change
        # is filrustc's sroa_misaligned_ptr_piece_unescaped, rewritten to
        # witness the fork's SROA fix (ec13d95fe021). Moving the compiler pin
        # for a test-only commit would rebuild the whole toolchain.
        rev = "4ebec96acfbb361a4b6177def3bd25adaf93aec6";
        nonConeMode = true;
        sparseCheckout = [ "/filrustc/" ];
        hash = "sha256-y5if1xqyjOejI1b/XYX/59XrG8Z2F4gqR9An0sOBp0A=";
      };
      nativeBuildInputs = [ ruby ];
      dontConfigure = true;
      buildPhase = ''
        mkdir -p rust-build build/bin
        ln -s ${rustc}/bin/rustc rust-build/filrustc
        ln -s ${filcc}/bin/cc build/bin/filcc
        ln -s ${filcc}/bin/clang build/bin/clang
        patchShebangs filrustc/run-tests

        # The sandbox has /bin/sh but no other /bin programs, and its
        # TMPDIR, /build, does not contain the "tmp" that env_ops expects.
        sed -i -E 's#"/bin/(cat|echo|false|true)"#"${coreutils}/bin/\1"#' \
          filrustc/tests/process_ops.rs filrustc/tests/process_ops-opt.rs
        mkdir tmp
        export TMPDIR=$PWD/tmp

        ./filrustc/run-tests 2>&1 | tee tests.log
      '';
      installPhase = "cp tests.log $out";
    };

  # cargo's RUSTC_WRAPPER: cargo calls it as `wrapper rustc args...`.
  # Host units get the native release and the native cc.
  #
  # Target units also get two fixes that every Fil-C Rust program needs,
  # whatever versions of the crates it locks. rustix uses its libc backend
  # (`--cfg rustix_use_libc`, which cargo's `--print cfg` query passes on to
  # rustix's build script), since its linux_raw backend makes system calls
  # with Intel-syntax inline assembly, which traps under Fil-C. And the libc
  # crate and rustix compile from a copy that ./rust-crates.py rewrites so
  # that struct epoll_event is laid out as Fil-C's glibc declares it; the
  # copy goes next to the unit's outputs, and --remap-path-prefix keeps the
  # original paths in the binary.
  rustcDispatch = writeShellScript "rustc-dispatch" ''
    shift
    target=
    for a in "$@"; do
      case "$a" in
        --target | --target=*) target=1 ;;
      esac
    done
    [ -n "$target" ] || exec ${dist}/bin/rustc "$@" -C linker=${stdenv.cc}/bin/cc
    # The SIMD backends probe CPU features with llvm.x86.xgetbv, which
    # Fil-C cannot lower. Select only the affected crates' portable code.
    case "''${CARGO_PKG_NAME-}:''${CARGO_PKG_VERSION-}" in
      chacha20:0.10.*) set -- "$@" --cfg 'chacha20_backend="soft"' ;;
      sha2:0.10.*) set -- "$@" --cfg 'feature="force-soft"' ;;
    esac
    case "''${CARGO_PKG_NAME-}" in
      libc | rustix) ;;
      *) exec ${rustc}/bin/rustc "$@" --cfg rustix_use_libc ;;
    esac
    src=$(${coreutils}/bin/realpath -m "$CARGO_MANIFEST_DIR") out=''${TMPDIR:-/tmp} prev=
    for a in "$@"; do
      [ "$prev" = --out-dir ] && out=$a
      prev=$a
    done
    copy=$out/filc-crates/$CARGO_PKG_NAME-$CARGO_PKG_VERSION-$(printf %s "$src ${builtins.hashFile "sha256" ./rust-crates.py}" | ${coreutils}/bin/sha256sum | ${coreutils}/bin/cut -c1-16)
    args=() rewritten=
    for a in "$@"; do
      case "$a" in
        *.rs)
          abs=$(${coreutils}/bin/realpath -m "$a")
          case "$abs" in "$src"/*) a=$copy''${abs#"$src"} rewritten=1 ;; esac
          ;;
      esac
      args+=("$a")
    done
    # rustix's build script probes the compiler with programs on stdin.
    if [ -z "$rewritten" ]; then
      for a in "$@"; do
        [ "$a" = - ] && exec ${rustc}/bin/rustc "$@" --cfg rustix_use_libc
      done
      echo "rustc-dispatch: no source of $CARGO_PKG_NAME under $src in: $*" >&2
      exit 1
    fi
    ${python3}/bin/python3 -I ${./rust-crates.py} copy "$CARGO_PKG_NAME" "$src" "$copy" || exit
    exec ${rustc}/bin/rustc "''${args[@]}" --cfg rustix_use_libc --remap-path-prefix "$copy=$src"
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
