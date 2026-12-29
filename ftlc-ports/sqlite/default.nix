{ ports, ... }:
with ports;
[
  # The generators run on the build machine. Keep the target's static
  # linker flags out of the native GCC invocation.
  (use {
    makeFlags = [ "B.cc=env NIX_CFLAGS_LINK= gcc" ];
  })
]
