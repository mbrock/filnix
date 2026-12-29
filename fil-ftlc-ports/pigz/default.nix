{ ports, ... }:
with ports;
[
  # Pigz uses setjmp for error handling. Checked FTLC supports it only in
  # single-threaded programs, so leave out the worker library as well.
  (use (old: {
    # The plural target also builds the threaded debug executables.
    checkTarget = "test";
    postPatch = (old.postPatch or "") + ''
      # FTLC predefines PTHREAD_ONCE_INIT even without <pthread.h>.
      substituteInPlace try.h try.c \
        --replace-fail '#ifdef PTHREAD_ONCE_INIT' '#ifndef NOTHREAD'
      substituteInPlace Makefile \
        --replace-fail 'pigz.o yarn.o try.o' 'pigz.o try.o' \
        --replace-fail 'CFLAGS=-O3' 'CFLAGS=-DNOTHREAD -O3'
    '';
  }))
]
