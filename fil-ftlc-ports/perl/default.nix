{ ports, ... }:
with ports;
[
  # FTLC's prelude already defines FILE without defining _STDIO_H. Keep
  # Perl's ban on stdio calls but use the same FILE type as perlio.c.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace nostdio.h --replace-fail '!defined(_STDIO_H)' '!defined(EOF) && !defined(_STDIO_H)'
    '';
  }))
]
