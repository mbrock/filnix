# Mesa 24.1.5 with llvmpipe, the software renderer GNOME draws with in a VM.
#
# llvmpipe compiles shaders with LLVM at run time. Under Fil-C there is no
# LLVM library to link against: the staging runtime exports the LLVM-C
# subset llvmpipe uses (filc_llvm_jit.h) and runs FilPizlonator on every
# module it compiles, so shader code is checked like compiled C. Pizlix's
# fake llvm-config (filc-llvm-config/) tells Mesa's build to use those
# headers and that runtime. Programs that load llvmpipe must be linked with
# -enable-filc-jit, or the runtime refuses the JIT API.
#
# The patch is Pizlix's (projects/mesa.projeny on deluge): EGL handles and
# NIR sources as real pointers instead of tagged integers, no hand-written
# assembly, and a driver entry point for QEMU's bochs-drm display.
{
  lib,
  stdenv,
  fetchurl,
  buildPackages,
  pkgsBuildBuild,
  meson,
  ninja,
  pkg-config,
  bison,
  flex,
  wayland-scanner,
  libdrm,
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
    cp -r ${./filc-llvm-config/include} $out/include
    substitute ${./filc-llvm-config/llvm-config} $out/bin/llvm-config \
      --replace-fail /usr/lib/filc-llvm-include $out/include
    chmod +x $out/bin/llvm-config
    patchShebangs $out/bin/llvm-config
  '';
  # A cross build finds llvm-config through the cross file.
  llvmCrossFile = buildPackages.writeText "llvm-cross.ini" ''
    [binaries]
    llvm-config = '${llvmConfig}/bin/llvm-config'
  '';
in
stdenv.mkDerivation {
  pname = "mesa";
  version = "24.1.5";

  src = fetchurl {
    url = "https://archive.mesa3d.org/mesa-24.1.5.tar.xz";
    hash = "sha256-AnYf/ZZd1kuVQh6/yhGR1zckq6APMANACSN1ZPNM+XY=";
  };

  patches = [ ./patches/mesa-24.1.5.patch ];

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
    # block traps (gc_alloc_size in nir_lower_fragcolor).
    (lib.mesonBool "b_ndebug" false)
    (lib.mesonOption "platforms" "wayland")
    (lib.mesonOption "gallium-drivers" "swrast")
    (lib.mesonOption "vulkan-drivers" "")
    (lib.mesonEnable "llvm" true)
    (lib.mesonEnable "shared-llvm" true)
    (lib.mesonEnable "glvnd" true)
    (lib.mesonEnable "glx" false)
    (lib.mesonEnable "gbm" true)
    (lib.mesonEnable "egl" true)
    (lib.mesonEnable "gles1" false)
    (lib.mesonEnable "gles2" true)
    (lib.mesonEnable "valgrind" false)
    (lib.mesonEnable "libunwind" false)
    (lib.mesonEnable "lmsensors" false)
    (lib.mesonEnable "zstd" true)
    (lib.mesonBool "cpp_rtti" false)
    (lib.mesonOption "dri-search-path" "${libglvnd.driverLink}/lib/dri")
    (lib.mesonOption "gbm-backends-path" "${libglvnd.driverLink}/lib/gbm:${placeholder "out"}/lib/gbm")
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
      p.ply
      p.pyyaml
      p.packaging
    ]))
    wayland-scanner
  ];

  buildInputs = [
    libdrm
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
  };

  meta = {
    description = "Mesa 24.1.5 with llvmpipe on the Fil-C LLVM JIT";
    homepage = "https://www.mesa3d.org/";
    license = lib.licenses.mit;
    platforms = lib.platforms.linux;
  };
}
