{ ports, ... }:
with ports;
[
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace lib/openat-die.c \
        --replace-fail 'error (exit_failure, errnum,' 'error (exit_failure, errnum, "%s",'
      # Use gnulib's shifts instead of FTLC's unimplemented rotate builtins.
      sed -i '/__has_builtin (__builtin_stdc_rotate_/s/if .*/if 0/' lib/stdbit.in.h
    '';
  }))
]
