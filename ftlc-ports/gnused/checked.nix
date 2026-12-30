{ ports, ... }:
with ports;
[
  # FTLC does not recognize the GCC inline gettext stub as a literal
  # format. Use gnulib's macro fallback when NLS is disabled.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      # The test library needs no thread-local names without uselocale.
      sed -i '/^@GL_COND_OBJ_GETLOCALENAME_L_UNSAFE_LIMITED_TRUE@am__objects_/d' gnulib-tests/Makefile.in
      substituteInPlace lib/gettext.h \
        --replace-fail '# if defined __GNUC__ && !defined __clang__ && !defined __cplusplus' '# if 0' \
        --replace-fail 'define gettext(Msgid) ((const char *) (Msgid))' 'define gettext(Msgid) (Msgid)'
      # sed opens separate input and output streams. Its flush guard can
      # use the checked read predicate without looking inside FILE.
      substituteInPlace lib/fwriting.c \
        --replace-fail '# error "Please port gnulib fwriting.c to your platform!"' '  return !__freading (fp);'
    '';
  }))
]
