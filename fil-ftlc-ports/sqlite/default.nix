{ ports, ... }:
with ports;
[
  # Fil-C's ports.nix enables interactive = true, which pulls in readline and
  # ncurses. Keep sqlite standalone like pkgsFtlc until those build checked.
  (arg { interactive = false; })
]
