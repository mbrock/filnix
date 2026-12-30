{ ports, ... }:
with ports;
[
  (addCFlag ''-DMOUNTED="/proc/mounts" -D_POSIX_OPEN_MAX=20'')
  # Keep gnulib's readlinkat implementation distinct from FTLC's declaration.
  (configure "gl_cv_onwards_func_readlinkat=future")
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      # Keep literal formats visible through gettext with NLS disabled.
      substituteInPlace gl/lib/gettext.h \
        --replace-fail '# if defined __GNUC__ && !defined __clang__ && !defined __cplusplus' '# if 0' \
        --replace-fail '# elif defined __clang__' '# elif 1' \
        --replace-fail 'define gettext(Msgid) ((const char *) (Msgid))' 'define gettext(Msgid) (Msgid)'
      # Without uselocale no caller needs the thread-local locale name.
      sed -i '/^@GL_COND_OBJ_GETLOCALENAME_L_UNSAFE_LIMITED_TRUE@am__objects_/d' gl/lib/Makefile.in
    '';
  }))
]
