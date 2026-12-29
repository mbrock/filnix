# FTLC reopens private headers by absolute path when a consumer links
# the installed archive. The build runs in the output directory so those
# paths still work after Nix removes the sandbox.
{
  postUnpack = ''
    mkdir -p "$out/share"
    mv "$sourceRoot" "$out/share/ftlc"
    sourceRoot="$out/share/ftlc"
  '';
  preFixup = ''
    cd "$NIX_BUILD_TOP"
    find "$out/share/ftlc" ! -type d ! -name '*.h' -delete
    find "$out/share/ftlc" -type d -empty -delete
  '';
}
