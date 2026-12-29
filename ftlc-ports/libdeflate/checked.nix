{ ports, ... }:
with ports;
[
  # The CLI already has a buffered reader. The checksum test can use the
  # allocation's bounds instead of unmapping guard pages on each side.
  (patch ./checked-buffers.patch)
]
