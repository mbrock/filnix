{ ports, ... }:
with ports;
[
  # The checked optimizer crashes on the pthread build. The serial encoder
  # also runs with the small collector, which has no worker threads.
  (configure "--disable-threads")
]
