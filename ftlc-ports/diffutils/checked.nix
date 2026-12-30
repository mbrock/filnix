{ ports, ... }:
with ports;
[
  # Keep gnulib's readlinkat implementation distinct from FTLC's declaration.
  (configure "gl_cv_onwards_func_readlinkat=future")
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      # Linux normally has sigaltstack. Checked libc needs the ENOTSUP path.
      substituteInPlace lib/c-stack.c \
        --replace-fail '#if HAVE_STACK_OVERFLOW_RECOVERY' '#if HAVE_STACK_OVERFLOW_RECOVERY && HAVE_SIGALTSTACK'
    '';
  }))
]
