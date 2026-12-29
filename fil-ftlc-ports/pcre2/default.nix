{ ports, ... }:
with ports;
[
  # The JIT emits native instructions that bypass FTLC's pointer checks.
  (configure "--disable-jit")
]
