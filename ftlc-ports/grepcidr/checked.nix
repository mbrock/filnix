{ ports, ... }:
with ports;
[
  # The -i option also enables -v by falling through to its case.
  (addCFlag "-Wno-error=implicit-fallthrough")
]
