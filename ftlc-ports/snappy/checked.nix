{ ports, ... }:
with ports;
[
  # Use Snappy's portable selects instead of opaque x86 assembly.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace snappy-internal.h --replace-fail '#ifndef __x86_64__' '#if 1'
      substituteInPlace snappy.cc \
        --replace-fail '#if defined(__GCC_ASM_FLAG_OUTPUTS__) && defined(__x86_64__)' '#if 0' \
        --replace-fail 'asm("" ::"r"(tag_copy));' '/* No register constraint. */'
    '';
  }))
]
