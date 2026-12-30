{ ports, ... }:
with ports;
[
  # Let the timer use libc instead of issuing a raw clock_gettime syscall.
  (addCFlag "-DLZO_CFG_NO_SYSCALL=1")
]
