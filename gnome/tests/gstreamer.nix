# Checks the Fil-C GStreamer in the build sandbox by decoding short clips.
# The clips are made by the build machine's FFmpeg: a WebM with VP8 video
# and Vorbis audio, a WebM with VP9 and Opus, and an Ogg with Opus.
#
# Each WebM goes through an explicit pipeline (matroskademux, vp8dec or
# vp9dec, vorbisdec or opusdec) that writes the decoded frames to a file.
# VP8 and VP9 decoding is exact, so each frame's MD5 must equal the one the
# build machine's FFmpeg computes for the same frame with its own decoder,
# and the audio must come out at least as long as the clip. Then playbin
# plays each clip to fake sinks, picking its elements by itself, as WebKit's
# player does. Every run must exit cleanly; a Fil-C safety trap kills the
# process.
{
  lib,
  stdenvNoCC,
  buildPackages,
  gst_all_1,
}:
let
  plugins = lib.makeSearchPath "lib/gstreamer-1.0" [
    gst_all_1.gstreamer.out
    gst_all_1.gst-plugins-base
    gst_all_1.gst-plugins-good
  ];
in
stdenvNoCC.mkDerivation {
  name = "filc-gstreamer-check";
  dontUnpack = true;
  nativeBuildInputs = [ buildPackages.ffmpeg-headless ];
  buildPhase = ''
    gst=${lib.getBin gst_all_1.gstreamer}/bin
    export GST_PLUGIN_SYSTEM_PATH_1_0=${plugins}
    export GST_REGISTRY=$PWD/registry.bin HOME=$PWD

    # One second of a test pattern at 10 frames a second, with a tone.
    src="-f lavfi -i testsrc2=size=160x120:rate=10:duration=1 -f lavfi -i sine=frequency=440:duration=1"
    ffmpeg -loglevel error $src -c:v libvpx -c:a libvorbis vp8.webm
    ffmpeg -loglevel error $src -c:v libvpx-vp9 -c:a libopus vp9.webm
    ffmpeg -loglevel error -f lavfi -i sine=frequency=440:duration=1 -c:a libopus opus.ogg

    for e in matroskademux vp8dec vp9dec vorbisdec opusdec oggdemux playbin; do
      $gst/gst-inspect-1.0 --exists $e || { echo "missing element $e"; exit 1; }
    done

    play() {
      echo "== $1" | tee -a check.log
      timeout 120 $gst/gst-launch-1.0 $2 > run.log 2>&1 || { cat run.log; exit 1; }
      grep -q "Got EOS" run.log || { cat run.log; exit 1; }
    }

    for clip in vp8:vorbis vp9:opus; do
      v=''${clip%:*} a=''${clip#*:}
      rm -rf frames && mkdir frames
      play "$v.webm, explicit pipeline" \
        "filesrc location=$v.webm ! matroskademux name=d \
         d.video_0 ! queue ! ''${v}dec ! video/x-raw,format=I420 \
           ! filesink location=video.yuv \
         d.audio_0 ! queue ! ''${a}dec ! audioconvert ! audioresample \
           ! audio/x-raw,format=S16LE,channels=1,rate=48000 ! filesink location=audio.raw"
      # An I420 frame of 160x120 is 160 * 120 * 3/2 bytes.
      split -b 28800 -d -a 3 video.yuv frames/
      md5sum frames/* | cut -d' ' -f1 > gst.md5
      ffmpeg -loglevel error -i $v.webm -map 0:v -pix_fmt yuv420p -f framemd5 - \
        | grep -v '^#' | awk -F', *' '{ print $6 }' > ffmpeg.md5
      audio=$(stat -c %s audio.raw)
      echo "$v.webm: $(wc -l < gst.md5) frames, $(wc -l < ffmpeg.md5) from FFmpeg, $audio bytes of audio" \
        | tee -a check.log
      diff ffmpeg.md5 gst.md5
      # One second of mono 16-bit audio at 48 kHz, less a little for the
      # codec's priming samples.
      test "$audio" -gt 90000

      play "$v.webm, playbin" \
        "playbin uri=file://$PWD/$v.webm video-sink=fakesink audio-sink=fakesink"
    done
    play "opus.ogg, playbin" \
      "playbin uri=file://$PWD/opus.ogg video-sink=fakesink audio-sink=fakesink"
    echo "gstreamer ok" | tee -a check.log
  '';
  installPhase = "cp check.log $out";
}
