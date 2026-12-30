{ ports, ... }:
with ports;
[
  # Checked glob cannot call the user database for tilde expansion.
  (configure "ac_cv_header_glob_h=no")
]
