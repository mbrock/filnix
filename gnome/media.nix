# GStreamer media for the GNOME 46 set (legacyPackages.pkgsFilcGnome).
#
# WebKitGTK 2.44 plays <video> and <audio> through GStreamer. Pizlix builds
# GStreamer 1.24.7, the release WebKitGTK 2.44 was built against, and its
# patches (extracted into ports/patch) make GType registrations pointer
# based, since GType is a pointer under Fil-C. This overlay pins the core and
# the base, good and bad plugins to 1.24.7 with those patches.
#
# Every plugin set is built with meson's auto features off, and only the
# plugins a web page needs are on: Ogg, WebM and MP4 containers, Vorbis,
# Opus, VP8 and VP9, playback, conversion, GL upload and PulseAudio output.
# Orc, which compiles its own machine code at run time, is off. So is
# GObject introspection for the plugins, which nothing here reads.
final: prev:
let
  inherit (final) lib;
  version = "1.24.7";

  pin = pname: hash: {
    inherit version;
    src = final.fetchurl {
      url = "https://gstreamer.freedesktop.org/src/${pname}/${pname}-${version}.tar.xz";
      inherit hash;
    };
  };

  # Nixpkgs' flags name 1.28's features, some of which 1.24 lacks. Keep the
  # flags that are not features (the cross file, GL platforms) and enable
  # exactly the listed features. GLib's assertions and argument checks stay
  # on, as upstream and Pizlix have them; the core's tests expect them.
  only =
    features: flags:
    builtins.filter (
      f: builtins.match "-D[a-z0-9_-]+=(enabled|disabled|auto)" f == null
    ) flags
    ++ [ "-Dauto_features=disabled" ]
    ++ map (f: "-D${f}=enabled") features;

  without =
    names: builtins.filter (p: !(builtins.elem (baseNameOf (toString p)) names));
in
{
  gst_all_1 = prev.gst_all_1.overrideScope (
    gfinal: gprev: {
      # ports/overlay.nix already applies Pizlix's 1.24.7 patch and the
      # execinfo patch, and runs the test suite.
      gstreamer = gprev.gstreamer.overrideAttrs (old: {
        inherit
          (pin "gstreamer" "sha256-wOdbEkxSu3oMPc23NLKtJg6nKGqHRc8upinUyEnmqVg=")
          version
          src
          ;
        mesonFlags = map (
          f:
          if f == "-Dglib_debug=disabled" then "-Dgobject-cast-checks=disabled" else f
        ) old.mesonFlags;
      });

      gst-plugins-base = gprev.gst-plugins-base.overrideAttrs (old: {
        inherit
          (pin "gst-plugins-base" "sha256-FSjRdGo5Mpn1rBfr8ToypmAgLx4p0KhSoiUPagWaL9o=")
          version
          src
          ;
        patches = without [ "gst-plugins-base-1.26.11.patch" ] old.patches ++ [
          ../ports/patch/gst-plugins-base-1.24.7.patch
        ];
        # The patch spells gpointer "gointer" twice.
        postPatch = old.postPatch + ''
          sed -i 's/\bgointer\b/gpointer/' ext/opus/gstopusenc.c gst-libs/gst/pbutils/missing-plugins.c
        '';
        mesonFlags =
          builtins.filter (f: !(lib.hasPrefix "-Dgl_" f)) (
            only [
              "app"
              "audioconvert"
              "audiomixer"
              "audiorate"
              "audioresample"
              "audiotestsrc"
              "gio"
              "gio-typefinder"
              "gl"
              "ogg"
              "opus"
              "overlaycomposition"
              "pbtypes"
              "playback"
              "rawparse"
              "subparse"
              "typefind"
              "videoconvertscale"
              "videorate"
              "videotestsrc"
              "volume"
              "vorbis"
            ] old.mesonFlags
          )
          ++ [
            "-Dgl_api=opengl,gles2"
            "-Dgl_platform=egl"
            "-Dgl_winsys=wayland,egl"
          ];
        # The GL library's pkg-config files require egl, glesv2 and
        # wayland-egl.
        propagatedBuildInputs = old.propagatedBuildInputs ++ [
          final.libGL
          final.wayland
        ];
        buildInputs = with final; [
          libogg
          libopus
          libvorbis
          wayland-protocols
        ];
        nativeBuildInputs = old.nativeBuildInputs ++ [
          final.buildPackages.wayland-scanner
        ];
      });

      gst-plugins-good = gprev.gst-plugins-good.overrideAttrs (old: {
        inherit
          (pin "gst-plugins-good" "sha256-dZrLEebeg3P/jLteerjrmjhjG+gc8kIgJnsAHrVVk8E=")
          version
          src
          ;
        # filnix's pointer-GType patch for the good plugins, without its two
        # hunks for code that is newer than 1.24.
        patches = without [ "gst-plugins-good-gtype.patch" ] old.patches ++ [
          ./patches/gst-plugins-good-1.24.7.patch
        ];
        # WebKit's player also asks for scaletempo (audiofx), videobalance
        # (videofilter) and deinterlace.
        mesonFlags = only [
          "audiofx"
          "audioparsers"
          "autodetect"
          "deinterlace"
          "id3demux"
          "isomp4"
          "matroska"
          "pulse"
          "videofilter"
          "vpx"
          "wavparse"
        ] old.mesonFlags;
        buildInputs = with final; [
          gfinal.gst-plugins-base
          libpulseaudio
          libvpx
          zlib
        ];
      });

      # WebKitGTK's video code needs the bad plugins' MPEG-TS library; no bad
      # plugin is built.
      gst-plugins-bad = gprev.gst-plugins-bad.overrideAttrs (old: {
        inherit
          (pin "gst-plugins-bad" "sha256-ddUT/AumNfsfOXhtiQtz+6xfS8iP858qn/YvS49CjyI=")
          version
          src
          ;
        patches = (old.patches or [ ]) ++ [
          ../ports/patch/gst-plugins-bad-1.24.7.patch
        ];
        mesonFlags = only [ ] old.mesonFlags;
        buildInputs = [ gfinal.gst-plugins-base ];
      });
    }
  );

  webkitgtk_6_0 = prev.webkitgtk_6_0.override { withMedia = true; };

  epiphany = prev.epiphany.override { withMedia = true; };
}
