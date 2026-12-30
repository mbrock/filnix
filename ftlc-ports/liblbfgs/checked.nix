{ ports, ... }:
with ports;
[
  # The SSE2 path uses intrinsics that checked FTLC cannot lower.
  (removeConfigureFlag "--enable-sse2")
]
