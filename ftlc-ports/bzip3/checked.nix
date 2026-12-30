{ ports, ... }:
with ports;
[
  # The parallel encoder calls pthread_exit, which checked FTLC lacks.
  (configure "--without-pthread")
  # Keep the original allocation's capability when aligning and freeing
  # the suffix array. Only the offset needs integer arithmetic.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace include/libsais.h \
        --replace-fail 'return (void *)((((ptrdiff_t)address) + ((ptrdiff_t)alignment) - 1) & (-((ptrdiff_t)alignment)));' \
          'return (char *)address + (-(size_t)address & (alignment - 1));' \
        --replace-fail '(void *)((ptrdiff_t)address + (ptrdiff_t)(sizeof(short)))' '(char *)address + sizeof(short)' \
        --replace-fail 'free((void *)((ptrdiff_t)aligned_address - ((short *)aligned_address)[-1]));' \
          'free((char *)aligned_address - ((short *)aligned_address)[-1]);'
    '';
  }))
]
