{ ports, ... }:
with ports;
[
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      # A full word can cross the end of the pattern allocation.
      sed -i '/^# ifdef __CHERI_PURE_CAPABILITY__/,/^# endif/c\
        const unsigned char *p = s;\
        while (*p != (unsigned char)c_in) ++p;\
        return (void *)p;' lib/rawmemchr.c
      # Drain the pipe with read when checked libc lacks splice.
      substituteInPlace src/grep.c --replace-fail '#ifdef SPLICE_F_MOVE' '#if 0'
      # The optional stack overflow diagnostic requires sigaltstack.
      substituteInPlace src/grep.c --replace-fail 'c_stack_action (nullptr);' ""
      sed -i '/^@GL_COND_OBJ_GETLOCALENAME_L_UNSAFE_LIMITED_.*@am__objects_/d' gnulib-tests/Makefile.in
    '';
  }))
]
