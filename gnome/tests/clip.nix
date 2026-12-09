# Ten seconds of FFmpeg's moving test pattern, which has a frame counter,
# and a tone: VP9 video and Opus audio in WebM, made on the build machine.
{ buildPackages }:
buildPackages.runCommand "filc-test-clip.webm"
  { nativeBuildInputs = [ buildPackages.ffmpeg-headless ]; }
  ''
    ffmpeg -loglevel error \
      -f lavfi -i testsrc2=size=480x270:rate=25:duration=10 \
      -f lavfi -i sine=frequency=440:duration=10 \
      -c:v libvpx-vp9 -b:v 400k -c:a libopus $out.webm
    mv $out.webm $out
  ''
