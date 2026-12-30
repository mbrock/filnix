{ ports, ... }:
with ports;
[
  # Autoconf declares zlibVersion as returning char. FTLC checks that
  # declaration against zlib's const char * definition at link time.
  (configure "ac_cv_lib_z_zlibVersion=yes")
]
