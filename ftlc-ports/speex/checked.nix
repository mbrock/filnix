{ ports, ... }:
with ports;
[
  (arg { withFft = false; })
]
