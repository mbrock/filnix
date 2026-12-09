# Mesa 26.3.1, the version Nixpkgs 26.11 ships, with llvmpipe on the Fil-C
# LLVM JIT, for the GNOME 51 set.
#
# The design is the GNOME 46 recipe's (../mesa.nix). llvmpipe compiles
# shaders with the LLVM-C subset that the staging runtime exports, and the
# runtime runs FilPizlonator on every module it compiles. Pizlix's fake
# llvm-config (../filc-llvm-config) points Mesa's build at those headers,
# and programs that load llvmpipe must be linked with -enable-filc-jit.
#
# The patch forwards Pizlix's Mesa 24.1.5 patch to 26.3.1 by intent.
# gallivm's MCJIT glue becomes glue for the Fil-C JIT, modelled on Mesa 26's
# ORC backend: the JIT takes each module over, functions are looked up by
# name, and host functions that shaders call are external declarations
# mapped by name. The runtime returns a new handle object from every LLVM-C
# call, so gallivm compares LLVM types by shape where it compared handles.
# Pointers kept in integers (NIR sources, sparse array nodes, slab owners,
# EGL device handles, query results and llvmpipe's sampler function
# caches) become real pointers, the
# assembly goes, and the shader disk cache is off, since the JIT keeps no
# object code. Mesa 26 already fixes what the rest of Pizlix's patch did:
# GLSL type names, EGL's software device and DRI driver loading.
#
# Pizlix's two fixes for EGL on GBM over QEMU's bochs-drm, which has no
# render node, stay. EGL falls back to the display device and to the
# software EGLDevice instead of failing eglInitialize, and it reads a GBM
# surface's format through gbm_surface_get_format. No sandbox check reaches
# this path; the GNOME VM tests do.
#
# As in Nixpkgs, GBM itself is the set's libgbm package; Mesa installs only
# its backend. ./desktop.nix adds the accessor to it.
{
  lib,
  stdenv,
  fetchurl,
  buildPackages,
  pkgsBuildBuild,
  callPackage,
  meson,
  ninja,
  pkg-config,
  bison,
  flex,
  wayland-scanner,
  libdrm,
  libgbm,
  expat,
  zlib,
  zstd,
  wayland,
  wayland-protocols,
  libglvnd,
}:
let
  llvmConfig = buildPackages.runCommand "filc-llvm-config" { } ''
    mkdir -p $out/bin
    cp -r ${../filc-llvm-config/include} $out/include
    substitute ${../filc-llvm-config/llvm-config} $out/bin/llvm-config \
      --replace-fail /usr/lib/filc-llvm-include $out/include
    chmod +x $out/bin/llvm-config
    patchShebangs $out/bin/llvm-config
  '';
  # Meson finds llvm-config through the cross file.
  llvmCrossFile = buildPackages.writeText "llvm-cross.ini" ''
    [binaries]
    llvm-config = '${llvmConfig}/bin/llvm-config'
  '';
in
stdenv.mkDerivation (finalAttrs: {
  pname = "mesa";
  version = "26.3.1";

  src = fetchurl {
    url = "https://archive.mesa3d.org/mesa-${finalAttrs.version}.tar.xz";
    hash = "sha256-Tk5Djqx7hAqTg5iMu3wI2tgEHaVEuTGfwm0xn6c0iWE=";
  };

  patches = [ ./patches/mesa-26.3.1.patch ];

  outputs = [
    "out"
    "dev"
  ];

  # Nixpkgs enables every auto feature; Mesa and GNOME pick their own.
  mesonAutoFeatures = "auto";

  mesonFlags = [
    "--sysconfdir=/etc"
    "--cross-file=${llvmCrossFile}"
    # Keep assertions on, as Pizlix does. Without them ralloc's gc block
    # header is 4 bytes, so the freelist pointer memcpy'd after it is not
    # word aligned, loses its capability, and the next reuse of a freed
    # block traps.
    (lib.mesonBool "b_ndebug" false)
    (lib.mesonOption "platforms" "wayland")
    (lib.mesonOption "gallium-drivers" "llvmpipe,softpipe")
    (lib.mesonOption "vulkan-drivers" "")
    (lib.mesonOption "vulkan-layers" "")
    (lib.mesonEnable "llvm" true)
    (lib.mesonEnable "shared-llvm" true)
    (lib.mesonEnable "glvnd" true)
    (lib.mesonEnable "glx" false)
    (lib.mesonEnable "gbm" true)
    (lib.mesonBool "libgbm-external" true)
    (lib.mesonEnable "egl" true)
    (lib.mesonEnable "gles1" false)
    (lib.mesonEnable "gles2" true)
    (lib.mesonEnable "valgrind" false)
    (lib.mesonEnable "libunwind" false)
    (lib.mesonEnable "lmsensors" false)
    (lib.mesonEnable "zstd" true)
    (lib.mesonBool "cpp_rtti" false)
  ];

  depsBuildBuild = [
    buildPackages.stdenv.cc
    pkgsBuildBuild.pkg-config
  ];

  nativeBuildInputs = [
    meson
    ninja
    pkg-config
    bison
    flex
    (buildPackages.python3.withPackages (p: [
      p.mako
      p.pyyaml
      p.packaging
    ]))
    wayland-scanner
  ];

  buildInputs = [
    libdrm
    libgbm
    expat
    zlib
    zstd
    wayland
    wayland-protocols
    libglvnd
  ];

  enableParallelBuilding = true;

  # glvnd loads the vendor library by the name in this file.
  postInstall = ''
    substituteInPlace $out/share/glvnd/egl_vendor.d/50_mesa.json \
      --replace-fail '"libEGL_mesa.so.0"' "\"$out/lib/libEGL_mesa.so.0\""
  '';

  passthru = {
    inherit llvmConfig;
    inherit (libglvnd) driverLink;
    tests = {
      # A GLES2 triangle, the GNOME 46 set's check.
      llvmpipe = callPackage ../tests/llvmpipe.nix {
        mesa = finalAttrs.finalPackage;
      };
      # Textures, a loop with a dynamic break, blending and discard.
      shaders = callPackage ./tests/llvmpipe-shaders.nix {
        mesa = finalAttrs.finalPackage;
      };
    };
  };

  meta = {
    description = "Mesa 26.3.1 with llvmpipe on the Fil-C LLVM JIT";
    homepage = "https://www.mesa3d.org/";
    license = lib.licenses.mit;
    platforms = lib.platforms.linux;
  };
})
