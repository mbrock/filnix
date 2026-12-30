{ ports, ... }:
with ports;
[
  # Autoconf calls free without its required pointer argument.
  (configure "ac_cv_func_free=yes")
]
