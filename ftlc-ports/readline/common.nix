{ ports, ... }:
with ports;
[
  # Autoconf probes tcgetattr without termios.h, so FTLC misses it and
  # Readline falls back to the obsolete sgtty driver.
  (configure "ac_cv_func_tcgetattr=yes")
]
