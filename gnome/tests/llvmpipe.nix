# Renders with Mesa's llvmpipe in the build sandbox and checks the pixels
# (llvmpipe.c). The program is linked with -enable-filc-jit, as every
# program that loads llvmpipe must be.
{
  stdenv,
  mesa,
  libglvnd,
}:
stdenv.mkDerivation {
  name = "filc-llvmpipe-check";
  dontUnpack = true;
  buildInputs = [ libglvnd ];
  buildPhase = ''
    $CC -O2 -enable-filc-jit ${./llvmpipe.c} -lEGL -lGLESv2 -o llvmpipe
    __EGL_VENDOR_LIBRARY_FILENAMES=${mesa}/share/glvnd/egl_vendor.d/50_mesa.json \
    LIBGL_DRIVERS_PATH=${mesa}/lib/dri \
    GALLIUM_DRIVER=llvmpipe \
      ./llvmpipe | tee llvmpipe.log
    grep -q 'renderer: llvmpipe' llvmpipe.log
    grep -qx 'llvmpipe ok' llvmpipe.log
  '';
  installPhase = "cp llvmpipe.log $out";
}
