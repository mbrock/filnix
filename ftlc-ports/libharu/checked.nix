{ ports, ... }:
with ports;
[
  # Checked libc provides modf but not modff. Keep the digit arithmetic in float.
  (patch ./split-float.patch)
]
