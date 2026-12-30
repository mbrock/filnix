{ ports, ... }:
with ports;
[
  (addCMakeFlag "-DHAVE_GCC_THREAD_LOCAL_STORAGE=OFF")
]
