{ ports, ... }:
with ports;
[
  # Munit needs a thread-local jump buffer, which checked FTLC cannot link.
  (arg { enableTests = false; })
]
