# GStreamer media for the GNOME 51 set (legacyPackages.pkgsFilcGnome51).
#
# GNOME 51 and WebKitGTK play media through Nixpkgs' GStreamer 1.28.9. Its
# patches (../patches/*-1.28.9.patch) are Pizlix's 1.24.7 patches rebased
# onto 1.28.9: GType is a pointer under Fil-C, so every GType or pointer
# that GStreamer registers once and caches must go through GLib's pointer
# once-init API. The integer API passes the value through a gsize, which
# drops its capability without a compiler error, so the rebase also covers
# the code that is new since 1.24.
#
# As in the GNOME 46 set (../media.nix), the plugin sets are built with
# meson's auto features off and only the plugins a web page needs on: Ogg,
# WebM and MP4 containers, Vorbis, Opus, VP8 and VP9, playback, conversion,
# GL upload and PulseAudio output. Orc and the plugins' GObject
# introspection are off.
final: prev:
let
  inherit (final) lib;

  # Keep the flags that are not features (the cross file, GL platforms) and
  # enable exactly the listed features.
  only =
    features: flags:
    builtins.filter (
      f: builtins.match "-D[a-z0-9_-]+=(enabled|disabled|auto)" f == null
    ) flags
    ++ [ "-Dauto_features=disabled" ]
    ++ map (f: "-D${f}=enabled") features;

  # Replace the release ports' patch for an older GStreamer with this set's.
  swap =
    old: new: patches:
    builtins.filter (p: baseNameOf (toString p) != old) patches ++ [ new ];
in
{
  gst_all_1 = prev.gst_all_1.overrideScope (
    gfinal: gprev: {
      # ports/overlay.nix adds the execinfo patch and runs the test suite.
      gstreamer = gprev.gstreamer.overrideAttrs (old: {
        patches =
          swap "gstreamer-1.24.7.patch" ../patches/gstreamer-1.28.9.patch
            old.patches;
      });

      gst-plugins-base = gprev.gst-plugins-base.overrideAttrs (old: {
        patches =
          swap "gst-plugins-base-1.26.11.patch" ../patches/gst-plugins-base-1.28.9.patch
            old.patches;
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
        patches =
          swap "gst-plugins-good-gtype.patch" ../patches/gst-plugins-good-1.28.9.patch
            old.patches;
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
        patches = (old.patches or [ ]) ++ [
          ../patches/gst-plugins-bad-1.28.9.patch
        ];
        mesonFlags = only [ ] old.mesonFlags;
        buildInputs = [ gfinal.gst-plugins-base ];
      });
    }
  );
}
