{ ports, ... }:
with ports;
[
  (addCMakeFlag "-DENABLE_SHARED=OFF")
  (addCFlag "-Wno-error=padding")
]
