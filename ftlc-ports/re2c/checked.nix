{ ports, ... }:
with ports;
[
  # Keep the input pointer and use the integer address only to test alignment.
  (patch ./hash32.patch)
  (patch ./buffer.patch)
]
