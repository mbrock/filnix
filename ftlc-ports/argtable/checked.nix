{ ports, ... }:
with ports;
[
  # Checked libc owns the getopt globals. FTLC also warns about structure padding.
  (addCMakeFlag "-DARGTABLE3_REPLACE_GETOPT=OFF")
  (addCFlag "-Wno-padding")
]
