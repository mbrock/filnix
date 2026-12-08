# Build compiler-rt for CRT files and builtins
#
# This builds LLVM's compiler-rt to produce:
#   - crtbegin.o / crtend.o (C runtime begin/end)
#   - libyolort.a (builtins library, renamed from libclang_rt.builtins)
#
# These are used by the yolo runtime and replace GCC's crt files.
{
  pkgs,
  sources ? import ../lib/sources.nix { inherit pkgs; },
}:

let
  lib = import ../lib { inherit pkgs; };
  inherit (lib) setupCcache;

  # CMake flags following upstream build_compiler_rt.sh
  cmakeFlags = [
    "-G Ninja"
    "-DCMAKE_BUILD_TYPE=Release"
    "-DCOMPILER_RT_BUILD_BUILTINS=ON"
    "-DCOMPILER_RT_BUILD_CRT=ON"
    "-DCOMPILER_RT_CRT_USE_EH_FRAME_REGISTRY=ON"
    "-DCOMPILER_RT_BUILD_SANITIZERS=OFF"
    "-DCOMPILER_RT_BUILD_XRAY=OFF"
    "-DCOMPILER_RT_BUILD_LIBFUZZER=OFF"
    "-DCOMPILER_RT_BUILD_PROFILE=OFF"
    "-DCOMPILER_RT_DEFAULT_TARGET_TRIPLE=${lib.filcArch}-linux-gnu"
  ];

in
{
  compiler-rt = pkgs.stdenv.mkDerivation {
    pname = "filc-compiler-rt";
    version = "git";
    src = sources.compiler-rt-src;

    nativeBuildInputs = with pkgs; [
      cmake
      ninja
      python3
      ccache
    ];

    # Nixpkgs 26.11's Linux headers (7.3) lack linux/scc.h; LLVM 22 dropped its
    # use, and Nixpkgs applies the same commit to its older compiler-rt.
    # Staging's deluge base already has it (eb3b239ec2ae).
    postPatch = pkgs.lib.optionalString (sources.variant == "release") ''
      patch -p1 -d compiler-rt < ${
        pkgs.fetchpatch {
          url = "https://github.com/llvm/llvm-project/commit/3dc4fd6dd41100f051a63642f449b16324389c96.patch?full_index=1";
          hash = "sha256-Av6CN95XjdUagIKh3AAjD0UK8r01fDz0cD0BLjZ70dg=";
          relative = "compiler-rt";
        }
      }
    '';

    preConfigure = ''
      ${setupCcache}
      cd compiler-rt
      mkdir -p build
    '';

    configurePhase = ''
      runHook preConfigure
      cd build
      cmake ${pkgs.lib.concatStringsSep " " cmakeFlags} ..
      runHook postConfigure
    '';

    buildPhase = ''
      runHook preBuild
      ninja -j$NIX_BUILD_CORES
      runHook postBuild
    '';

    installPhase = ''
      runHook preInstall
      mkdir -p $out/lib

      # Copy and rename outputs following upstream's naming convention
      cp lib/linux/clang_rt.crtbegin-${lib.filcArch}.o $out/lib/crtbegin.o
      cp lib/linux/clang_rt.crtend-${lib.filcArch}.o $out/lib/crtend.o
      cp lib/linux/libclang_rt.builtins-${lib.filcArch}.a $out/lib/libyolort.a

      runHook postInstall
    '';

    enableParallelBuilding = true;
    meta.description = "Fil-C compiler-rt (CRT files and builtins)";
  };
}
