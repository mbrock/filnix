{ ports, ... }:
with ports;
[
  # Keep cJSON's public field order despite FTLC's padding warning.
  (addCFlag "-Wno-error=padding")
]
