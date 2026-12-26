# This package gives Fil-C clients the exact library and headers that
# the nanofil-anf-lib check tested.
{ pkgs, nanofil-anf-lib }:
pkgs.runCommand "libnanofil" { } ''
  mkdir -p $out/lib/pkgconfig $out/include
  ln -s ${nanofil-anf-lib}/libnanofil.so $out/lib/
  ln -s ${nanofil-anf-lib}/nanofil{,_fixnum}.h $out/include/

  cat > $out/lib/pkgconfig/libnanofil.pc <<'EOF'
  prefix=${placeholder "out"}
  libdir=''${prefix}/lib
  includedir=''${prefix}/include

  Name: libnanofil
  Description: Nanofil's in-process compiler for Fil-C
  Version: 0-unstable
  Libs: -L''${libdir} -lnanofil
  Cflags: -I''${includedir}
  EOF
''
