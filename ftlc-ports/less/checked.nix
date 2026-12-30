{ ports, ... }:
with ports;
[
  # Autoconf declares initscr as char (void), unlike the checked archive.
  (configure "ac_cv_lib_ncursesw_initscr=yes")
  (configure "ac_cv_func_tcgetattr=yes")
]
