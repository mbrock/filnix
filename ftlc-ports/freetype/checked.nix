{ ports, ... }:
with ports;
[
  # HarfBuzz depends on FreeType. The static build cannot load it later
  # with dlopen as FreeType's configure script expects.
  (configure "--without-harfbuzz")
  # Replaying libbz2 alongside FreeType gives conflicting EState types.
  (configure "--without-bzip2")
]
