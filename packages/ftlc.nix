{
  lib,
  stdenv,
  fetchFromGitHub,
  legacy ? false,
}:
stdenv.mkDerivation (finalAttrs: {
  pname = "ftlc";
  version = if legacy then "0.5.3" else "0.5.5";
  src = fetchFromGitHub {
    owner = "rysana-os";
    repo = "ftlc";
    tag = finalAttrs.version;
    hash =
      if legacy then
        "sha256-Wb6IHKuWHEdCI8Tj7kdayqjJgu5N2xlbz0+0k9mOR6k="
      else
        "sha256-z4NiFxMXBNHmtl1XIjQesxHgIXJ9+4fppMKrlcmYLsA=";
  };

  # Stop before self-hosting so the installed compiler keeps stdenv's instrumentation.
  buildPhase = ''
    runHook preBuild
    mkdir -p build/gen
    flags=(-std=c++23 -Isrc -Ibuild/gen)
    $CXX "''${flags[@]}" -O0 src/tools/mkembed.cpp -o build/mkembed
    build/mkembed src build/gen
    $CXX "''${flags[@]}" -O0 src/tools/mkimage.cpp -o build/mkimage
    build/mkimage build/gen/libimage.bin build/gen/libimage_embed.cpp
    $CXX "''${flags[@]}" src/unity*.cpp -o build/ftlc
    runHook postBuild
  '';

  doCheck = true;
  checkPhase = ''
    runHook preCheck
    echo '#include <stdio.h>' > hello.c
    echo 'int main(void) { printf("%d\n", 6 * 7); }' >> hello.c
    FTLC_NOCACHE=1 build/ftlc hello.c -o hello
    test "$(./hello)" = 42
    runHook postCheck
  '';

  installPhase = ''
    runHook preInstall
    install -Dm755 build/ftlc $out/bin/ftlc
    install -Dm644 -t $out/share/licenses/ftlc LICENSE docs/apache-2.0.txt
    runHook postInstall
  '';

  meta = {
    description = "C23 and C++23 compiler with its own runtime and standard library";
    homepage = "https://rysana.com/ftlc";
    license =
      with lib.licenses;
      AND [
        mit
        (WITH asl20 llvm-exception)
      ];
    mainProgram = "ftlc";
    platforms = [ "x86_64-linux" ];
  };
})
