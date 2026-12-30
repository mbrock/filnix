{ ports, ... }:
with ports;
[
  # The iterator crosses translation units through the map vtable.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      sed -i 's/^typedef struct$/typedef struct gl_map_iterator_impl/' lib/gl_map.h
      # The mixed C/C++ prelude lacks the GNU strerror helper used by error.
      substituteInPlace lib/xalloc-die.c \
        --replace-fail '#include <error.h>' '#include <stdio.h>' \
        --replace-fail 'error (exit_failure, 0, "%s", _("memory exhausted"));' \
          'fprintf (stderr, "%s\n", _("memory exhausted")); exit (exit_failure);'
    '';
  }))
]
