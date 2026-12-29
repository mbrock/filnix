{ ports, ... }:
with ports;
[
  # In interactive mode mawk grows the buffer after every full input chunk,
  # even on later lines. Checked realloc copies the whole buffer each time.
  (patch ./reuse-line-buffer.patch)
]
