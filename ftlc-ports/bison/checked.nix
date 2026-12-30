{ ports, ... }:
with ports;
[
  # Give the iterator the same type in the list and its callers.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      sed -i 's/^typedef struct$/typedef struct gl_list_iterator_impl/' lib/gl_list.h
      # FTLC implements count-trailing-zeros but not __builtin_ffsl.
      substituteInPlace lib/ffsl.c \
        --replace-fail '#define GCC_BUILTIN __builtin_ffsl' '#define GCC_BUILTIN(i) ((i) ? __builtin_ctzl (i) + 1 : 0)'
      # FTLC's link-time prelude can supply the terminal flag ECHO. The
      # skeleton scanner needs its own ECHO to copy text into the parser.
      substituteInPlace src/scan-skel.c \
        --replace-fail '#ifndef ECHO' $'#undef ECHO\n#ifndef ECHO'
    '';
  }))
]
