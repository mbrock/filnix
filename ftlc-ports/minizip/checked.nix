{ ports, ... }:
with ports;
[
  # Checked off_t already has 64 bits. Use fseeko and ftello.
  (addCFlag "-DMINIZIP_FOPEN_NO_64")
]
