{ ports, ... }:
with ports;
[
  # FTLC's libc has no gettext catalog bindings.
  (addMakeFlag "ENABLE_NLS=")
]
