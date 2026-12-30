{ ports, ... }:
with ports;
[
  # Checked FTLC implements poll and select, but not the Linux event
  # descriptors. The missing calls surface when a consumer links ev.o.
  (addCFlag "-DEV_USE_TIMERFD=0 -DEV_USE_IOURING=0 -DEV_USE_INOTIFY=0 -DEV_USE_SIGNALFD=0 -DEV_USE_EVENTFD=0 -DEV_USE_EPOLL=0")
]
