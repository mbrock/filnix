{ ports, ... }:
with ports;
[
  # Autoconf probes tcgetattr without termios.h, so FTLC misses it and
  # Readline falls back to the obsolete sgtty driver.
  (configure "ac_cv_func_tcgetattr=yes")
  (use {
    inherit (import ../zlib/keep-headers.nix) postUnpack;
    # keymaps.c includes the Emacs and vi tables as headers.
    preFixup = ''
      cd "$NIX_BUILD_TOP"
      find "$out/share/ftlc" ! -type d ! -name '*.h' ! -name '*_keymap.c' -delete
      find "$out/share/ftlc" -type d -empty -delete
    '';
  })
]
