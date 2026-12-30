{ ports, ... }:
with ports;
[
  # Use poll instead of epoll and let the caller drive the event loop.
  (addCMakeFlag "-DCARES_THREADS=OFF")
  (addCMakeFlag "-DHAVE_EPOLL=OFF")
  (addCMakeFlag "-DHAVE_GETSERVBYPORT_R=OFF")
  (addCMakeFlag "-DHAVE_GETSERVBYNAME_R=OFF")
]
