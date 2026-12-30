{ ports, ... }:
with ports;
[
  # The CMake build and float_cast.h select SSE independently. Let the
  # scalar conversion use lrint because checked FTLC lacks lrintf.
  (addCMakeFlag "-DOPUS_DISABLE_INTRINSICS=ON")
  (addCFlag "-U__SSE__")
  (addCMakeFlag "-DHAVE_LRINTF=OFF")
]
