{ ports, ... }:
with ports;
[
  (addCFlag "-Wno-error=padding")
]
