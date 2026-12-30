{ ports, ... }:
with ports;
[
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      # Without uselocale no caller needs the thread-local locale name.
      sed -i '/^@GL_COND_OBJ_GETLOCALENAME_L_UNSAFE_LIMITED_TRUE@am__objects_/d' lib/Makefile.in
      # Give the iterator the same type in the list and its callers.
      sed -i 's/^typedef struct$/typedef struct gl_list_iterator_impl/' lib/gl_list.h
      # Linux normally has sigaltstack. Checked libc needs the ENOTSUP path.
      substituteInPlace lib/c-stack.c \
        --replace-fail '#if HAVE_STACK_OVERFLOW_RECOVERY' '#if HAVE_STACK_OVERFLOW_RECOVERY && HAVE_SIGALTSTACK'
    '';
  }))
]
