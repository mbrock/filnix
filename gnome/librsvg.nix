# librsvg 2.58.3, the GNOME 46 SVG renderer, built with the Fil-C Rust
# compiler from ./rust.nix, as Pizlix builds it.
#
# librsvg is a Rust workspace inside an autotools build: cargo builds a
# static library and rsvg-convert, and libtool links the static library with
# the C glue into librsvg-2.so. Cargo runs through Pizlix's dispatch wrapper,
# so the library code is compiled by the Fil-C rustc and linked by filcc,
# while build scripts and proc-macros are compiled by the native release.
#
# Pizlix's patch (./patches/librsvg-2.58.3.patch, with its regenerated
# Makefile.in) always passes --target to cargo, exports the pizlonated
# symbol names, and replaces four crates by Fil-C ports: glib-sys, gobject-sys
# and glib treat GType as a pointer, as Fil-C's GLib does, and string_cache
# keeps its atom pointers as pointers. Their patches are Pizlix's, from
# projects/{glib-sys,gobject-sys,glib,string_cache}.projeny on deluge.
{
  lib,
  stdenv,
  fetchurl,
  buildPackages,
  callPackage,
  pkg-config,
  gobject-introspection,
  glib,
  gdk-pixbuf,
  cairo,
  pango,
  freetype,
  libxml2,
  bzip2,
}:
let
  rust = buildPackages.callPackage ./rust.nix {
    filcc = stdenv.cc;
    filc0 = stdenv.cc.components.filc0;
  };

  version = "2.58.3";

  src = fetchurl {
    url = "mirror://gnome/sources/librsvg/2.58/librsvg-${version}.tar.xz";
    sha256 = "0i0927imbxpw2jlwhl0qwjyvaznf5ymrc7ml5jdd3hplj859mwj9";
  };

  # Every crate of the upstream Cargo.lock; the four ported ones are
  # vendored here too but are not used.
  vendor = buildPackages.rustPlatform.fetchCargoVendor {
    inherit src;
    name = "librsvg-${version}";
    hash = "sha256-cO79X3M0B6WN4w0JeBh00EyaIdHcthOkeKhaYdTn2BQ=";
  };

  # The checksums are the ones the upstream Cargo.lock records.
  crate = name: crateVersion: sha256: patch: {
    inherit name patch;
    src = fetchurl {
      name = "${name}-${crateVersion}.tar.gz";
      url = "https://static.crates.io/crates/${name}/${name}-${crateVersion}.crate";
      inherit sha256;
    };
  };
  portedCrates = [
    (crate "glib-sys" "0.19.0"
      "630f097773d7c7a0bb3258df4e8157b47dc98bbfa0e60ad9ab56174813feced4"
      ./patches/glib-sys-0.19.0.patch
    )
    (crate "gobject-sys" "0.19.0"
      "c85e2b1080b9418dd0c58b498da3a5c826030343e0ef07bde6a955d28de54979"
      ./patches/gobject-sys-0.19.0.patch
    )
    (crate "glib" "0.19.0"
      "170ee82b9b44b3b5fd1cf4971d6cf0eadec38303bb84c7bcc4e6b95a18934e71"
      ./patches/glib-rs-0.19.0.patch
    )
    (crate "string_cache" "0.8.7"
      "f91138e76242f575eb1d3b38b4f1362f10d3a43f47d182a5b359af488a02293b"
      ./patches/string_cache-0.8.7.patch
    )
  ];
in
stdenv.mkDerivation {
  pname = "librsvg";
  inherit version src;

  outputs = [
    "out"
    "dev"
  ];

  patches = [
    ./patches/librsvg-2.58.3.patch
    ./patches/librsvg-2.58.3-generated.patch
  ];

  # The workspace's [patch.crates-io] names ../glib-sys and so on.
  postUnpack = lib.concatMapStrings (c: ''
    mkdir $NIX_BUILD_TOP/${c.name}
    tar xzf ${c.src} -C $NIX_BUILD_TOP/${c.name} --strip-components=1
    patch -d $NIX_BUILD_TOP/${c.name} -p1 < ${c.patch}
  '') portedCrates;

  postPatch = ''
    # Makefile.am is patched too; keep automake from regenerating.
    touch Makefile.in
    mkdir -p .cargo
    cat > .cargo/config.toml <<EOF
    [source.crates-io]
    replace-with = "vendored-sources"
    [source.vendored-sources]
    directory = "${vendor}/source-registry-0"
    EOF
  '';

  strictDeps = true;

  depsBuildBuild = [ buildPackages.stdenv.cc ];

  nativeBuildInputs = [
    pkg-config
    gobject-introspection
  ];

  buildInputs = [
    libxml2
    bzip2
    pango
    freetype
  ];

  propagatedBuildInputs = [
    glib
    gdk-pixbuf
    cairo
  ];

  configureFlags = [
    "--enable-introspection=yes"
    "--enable-vala=no"
    "--enable-pixbuf-loader"
    "--disable-gtk-doc"
    "RUST_TARGET=x86_64-unknown-linux-gnu"
  ];

  env = {
    CARGO = "${rust.cargo}/bin/cargo";
    RUSTC = "${rust.rustc}/bin/rustc";
    RUSTC_WRAPPER = "${rust.rustcDispatch}";
    CARGO_NET_OFFLINE = "true";
    # Without --target the dispatch wrapper compiles librsvg natively.
    CARGO_BUILD_TARGET = "x86_64-unknown-linux-gnu";
    GDK_PIXBUF_QUERYLOADERS = "${lib.getDev gdk-pixbuf}/bin/gdk-pixbuf-query-loaders";
    PKG_CONFIG_GDK_PIXBUF_2_0_GDK_PIXBUF_MODULEDIR = "${placeholder "out"}/${gdk-pixbuf.moduleDir}";
    PKG_CONFIG_GDK_PIXBUF_2_0_GDK_PIXBUF_CACHE_FILE = "${placeholder "out"}/${gdk-pixbuf.binaryDir}/loaders.cache";
  };

  preConfigure = ''
    export HOME=$TMPDIR
  '';

  enableParallelBuilding = true;

  # The loader cache lists gdk-pixbuf's own loaders as well as librsvg's.
  # make install skips it in a cross build, but the Fil-C query tool runs
  # on the build machine.
  postInstall = ''
    GDK_PIXBUF=$out/${gdk-pixbuf.binaryDir}
    GDK_PIXBUF_MODULEDIR=$out/${gdk-pixbuf.moduleDir} \
      $GDK_PIXBUF_QUERYLOADERS > svg-loader.cache
    grep -q libpixbufloader-svg.so svg-loader.cache
    cat ${lib.getLib gdk-pixbuf}/${gdk-pixbuf.binaryDir}/loaders.cache \
      svg-loader.cache > $GDK_PIXBUF/loaders.cache
  '';

  passthru = {
    inherit rust vendor;
    # Renders an SVG through the library, the loader and rsvg-convert.
    tests.render = callPackage ./tests/librsvg.nix { };
  };

  meta = {
    description = "Small library to render SVG images to Cairo surfaces";
    homepage = "https://gitlab.gnome.org/GNOME/librsvg";
    license = lib.licenses.lgpl2Plus;
    mainProgram = "rsvg-convert";
  };
}
