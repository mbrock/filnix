{ ports, ... }:
with ports;
[
  # Match the integer return types in stdextra.c.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace src/avra.h \
        --replace-fail 'char *nocase_strcmp(' 'int nocase_strcmp(' \
        --replace-fail 'char *nocase_strncmp(' 'int nocase_strncmp('
    '';
  }))
]
