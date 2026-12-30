{ ports, ... }:
with ports;
[
  # AX_NEED_STDINT_H fails its uint8_t probe with FTLC's built-in headers.
  (use (old: {
    postConfigure = (old.postConfigure or "") + ''
      echo '#include <stdint.h>' > libexif/_stdint.h
    '';
  }))
]
