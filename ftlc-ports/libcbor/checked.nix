{ ports, ... }:
with ports;
[
  # CMocka's test-state TLS is not available to checked programs.
  (addCMakeFlag "-DWITH_TESTS=OFF")
]
