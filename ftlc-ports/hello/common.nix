{ ports, ... }:
with ports;
[
  # Only the MinGW console workaround calls fseterr in this gnulib snapshot.
  (patch ./hello.patch)
]
