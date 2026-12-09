# Runs llvmpipe-shaders.c, which samples a texture in a loop, blends and
# discards with Mesa's llvmpipe in the build sandbox, and checks the pixels.
# Like ../../tests/llvmpipe.nix, the program is linked with -enable-filc-jit.
{
  stdenv,
  mesa,
  libglvnd,
}:
stdenv.mkDerivation {
  name = "filc-llvmpipe-shaders-check";
  dontUnpack = true;
  buildInputs = [ libglvnd ];
  buildPhase = ''
    $CC -O2 -enable-filc-jit ${./llvmpipe-shaders.c} -lEGL -lGLESv2 -o llvmpipe-shaders
    __EGL_VENDOR_LIBRARY_FILENAMES=${mesa}/share/glvnd/egl_vendor.d/50_mesa.json \
    GALLIUM_DRIVER=llvmpipe \
      ./llvmpipe-shaders | tee llvmpipe-shaders.log
    grep -q 'renderer: llvmpipe' llvmpipe-shaders.log
    grep -qx 'llvmpipe shaders ok' llvmpipe-shaders.log
  '';
  installPhase = "cp llvmpipe-shaders.log $out";
}
