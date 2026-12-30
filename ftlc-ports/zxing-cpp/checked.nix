{ ports, ... }:
with ports;
[
  (addCMakeFlag "-DZINT_STATIC=ON")
]
