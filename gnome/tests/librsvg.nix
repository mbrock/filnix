# Renders an SVG with the Fil-C librsvg and checks the pixels (librsvg.c):
# through the C API, through gdk-pixbuf's SVG loader, and through the PNG
# that the Fil-C rsvg-convert writes. Also checks that the typelib exists and
# that the binaries are Fil-C: rsvg-convert loads with ld-fil1, and the
# library exports the pizlonated C API.
{
  stdenv,
  pkg-config,
  librsvg,
}:
stdenv.mkDerivation {
  name = "filc-librsvg-check";
  dontUnpack = true;
  nativeBuildInputs = [ pkg-config ];
  buildInputs = [ librsvg ];
  buildPhase = ''
    test -f ${librsvg}/lib/girepository-1.0/Rsvg-2.0.typelib
    readelf -l ${librsvg}/bin/rsvg-convert | grep -q 'interpreter: .*/ld-fil1-'
    n=$(nm -D ${librsvg}/lib/librsvg-2.so.2 | grep -c pizlonated_rsvg_)
    echo "pizlonated_rsvg_ exports: $n"
    test "$n" -gt 0
    cat > square.svg <<'EOF'
    <svg xmlns='http://www.w3.org/2000/svg' width='64' height='64'><rect width='64' height='64' fill='#0000ff'/><rect width='32' height='32' fill='#ff0000'/></svg>
    EOF
    ${librsvg}/bin/rsvg-convert -o square.png square.svg
    $CC -O2 ${./librsvg.c} $($PKG_CONFIG --cflags --libs librsvg-2.0) -o check
    export GDK_PIXBUF_MODULE_FILE=${librsvg}/lib/gdk-pixbuf-2.0/2.10.0/loaders.cache
    ./check square.svg square.png | tee check.log
    grep -qx 'librsvg ok' check.log
  '';
  installPhase = "cp check.log $out";
}
