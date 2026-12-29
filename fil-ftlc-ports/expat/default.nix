{ ports, ... }:
with ports;
[
  # xmlwf can read input into a checked buffer instead of mapping the file.
  (configure "ac_cv_func_mmap_fixed_mapped=no")
]
