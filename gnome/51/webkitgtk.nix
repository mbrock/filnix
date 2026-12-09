# WebKitGTK 2.54.3 with the webkitgtk-6.0 API on GTK 4, the engine under
# Epiphany 51, for legacyPackages.pkgsFilcGnome51.
#
# The patch (patches/webkitgtk-2.54.3.patch) is Pizlix's WebKitGTK 2.44.3
# patch (../patches/webkitgtk-2.44.3.patch) rebased onto 2.54.3. Its design
# is unchanged. JavaScriptCore runs on its portable C interpreter (CLoop),
# with no JIT, no WebAssembly and no sampling profiler, since Fil-C cannot
# run generated machine code. JavaScriptCore's own garbage collector gives
# way to Fil-C's: cells are ordinary garbage-collected allocations, and the
# heap keeps only the bookkeeping the rest of the engine reads. bmalloc and
# libpas give way to the system allocator. Most of the rest replaces pointer
# tricks that a capability cannot survive: tagged and compacted pointers
# (CompactPtr, Packed, StructureID), heap lookups from a cell's address, and
# switches on a GType, which is a pointer under Fil-C.
#
# Since 2.46 WebKitGTK draws with Skia, which it bundles, instead of Cairo.
#
# As in the GNOME 46 recipe (../webkitgtk.nix), the build uses
# DEVELOPER_MODE so that the library has no version script, whose symbol
# patterns do not match pizlonated names. The web process runs without the
# bubblewrap sandbox and without GObject introspection. <video>, <audio>
# and Web Audio play through GStreamer 1.28 (./media.nix), without
# GStreamer's GL library, which passes EGL contexts as integers.
final: prev: {
  webkitgtk_6_0 =
    final.callPackage
      (
        {
          lib,
          stdenv,
          fetchurl,
          callPackage,
          buildPackages,
          pkgsBuildBuild,
          cmake,
          ninja,
          pkg-config,
          perl,
          python3,
          ruby,
          gperf,
          bison,
          flex,
          gettext,
          unifdef,
          glib,
          gtk4,
          libsoup_3,
          at-spi2-core,
          enchant_2,
          fontconfig,
          freetype,
          harfbuzz,
          icu,
          lcms2,
          libdrm,
          libepoxy,
          libgcrypt,
          libgpg-error,
          libglvnd,
          libjpeg,
          libpng,
          libsecret,
          libtasn1,
          libwebp,
          libxkbcommon,
          libxml2,
          libxslt,
          mesa,
          libgbm,
          sqlite,
          wayland,
          wayland-protocols,
          zlib,
          gst_all_1,
          withMedia ? true,
        }:
        stdenv.mkDerivation (finalAttrs: {
          pname = "webkitgtk";
          version = "2.54.3";
          name = "webkitgtk-${finalAttrs.version}+abi=6.0";

          outputs = [
            "out"
            "dev"
          ];

          src = fetchurl {
            url = "https://webkitgtk.org/releases/webkitgtk-${finalAttrs.version}.tar.xz";
            hash = "sha256-J3nBtG+Idi6EAGUCcboURS3E4ws3BZmBVS2LVit9CGI=";
          };

          patches = [ ./patches/webkitgtk-2.54.3.patch ];

          postPatch = ''
            patchShebangs .
          '';

          # Keep cmake's find_program from picking the target gettext out of
          # CMAKE_PREFIX_PATH, as Nixpkgs does for cross builds.
          preConfigure = ''
            cmakeFlags+=" -DCMAKE_IGNORE_PATH=${lib.getBin gettext}/bin"
          '';

          cmakeFlags = [
            "-DPORT=GTK"
            "-DUSE_GTK4=ON"
            "-DENABLE_JIT=OFF"
            "-DENABLE_C_LOOP=ON"
            "-DENABLE_SAMPLING_PROFILER=OFF"
            "-DENABLE_WEBASSEMBLY=OFF"
            "-DUSE_SYSTEM_MALLOC=ON"
            "-DDEVELOPER_MODE=ON"
            "-DDEVELOPER_MODE_FATAL_WARNINGS=OFF"
            # DEVELOPER_MODE would link compile_commands.json into the source
            # tree with a helper the release tarball leaves out.
            "-DCLANGD_AUTO_SETUP=OFF"
            "-DENABLE_MINIBROWSER=ON"
            "-DENABLE_DOCUMENTATION=OFF"
            "-DENABLE_INTROSPECTION=OFF"
            "-DENABLE_WEBDRIVER=OFF"
            "-DENABLE_GAMEPAD=OFF"
            "-DENABLE_JOURNALD_LOG=OFF"
            "-DENABLE_BUBBLEWRAP_SANDBOX=OFF"
            "-DENABLE_SPEECH_SYNTHESIS=OFF"
            "-DENABLE_XSLT=ON"
            "-DENABLE_SPELLCHECK=ON"
            "-DUSE_LIBSECRET=ON"
            "-DUSE_LIBBACKTRACE=OFF"
            "-DUSE_SYSPROF_CAPTURE=OFF"
            "-DUSE_LIBHYPHEN=OFF"
            "-DUSE_WOFF2=OFF"
            "-DUSE_JPEGXL=OFF"
            "-DUSE_AVIF=OFF"
            "-DENABLE_VIDEO=${if withMedia then "ON" else "OFF"}"
            "-DENABLE_WEB_AUDIO=${if withMedia then "ON" else "OFF"}"
            "-DENABLE_MEDIA_STREAM=OFF"
            "-DENABLE_MEDIA_RECORDER=OFF"
            "-DENABLE_WEB_RTC=OFF"
            "-DENABLE_WEB_CODECS=OFF"
            "-DWAYLAND_SCANNER=${lib.getBin buildPackages.wayland-scanner}/bin/wayland-scanner"
          ]
          ++ lib.optionals withMedia [
            # GStreamer's GL library passes EGL contexts around as integers
            # (guintptr), so the context WebKit hands its GL video sink reaches
            # Mesa without a capability and Fil-C stops the web process.
            "-DUSE_GSTREAMER_GL=OFF"
          ];

          # Every program linked here may load llvmpipe.
          env.NIX_CFLAGS_LINK = "-enable-filc-jit";

          depsBuildBuild = [
            buildPackages.stdenv.cc
            pkgsBuildBuild.pkg-config
          ];

          nativeBuildInputs = [
            cmake
            ninja
            pkg-config
            perl
            perl.pkgs.FileCopyRecursive # copy-user-interface-resources.pl
            python3
            ruby
            gperf
            bison
            flex
            gettext
            unifdef
            glib # glib-compile-resources, gdbus-codegen
          ];

          buildInputs = [
            at-spi2-core
            enchant_2
            fontconfig
            freetype
            harfbuzz
            icu
            lcms2
            libdrm
            libepoxy
            libgcrypt
            libgpg-error
            libglvnd
            libjpeg
            libpng
            libsecret
            libtasn1
            libwebp
            libxkbcommon
            libxml2
            libxslt
            mesa
            libgbm
            sqlite
            wayland
            wayland-protocols
            zlib
          ]
          ++ lib.optionals withMedia [
            gst_all_1.gstreamer
            gst_all_1.gst-plugins-base
            gst_all_1.gst-plugins-bad
          ];

          propagatedBuildInputs = [
            gtk4
            libsoup_3
          ];

          enableParallelBuilding = true;
          requiredSystemFeatures = [ "big-parallel" ];

          meta = {
            description = "WebKitGTK 2.54 (GTK 4), ported to Fil-C";
            homepage = "https://webkitgtk.org/";
            license = lib.licenses.bsd2;
            platforms = lib.platforms.linux;
          };
        })
      )
      {
        # HarfBuzz's ICU backend shapes text, as in the GNOME 46 recipe.
        harfbuzz = final.harfbuzz.override { withIcu = true; };
      };
}
