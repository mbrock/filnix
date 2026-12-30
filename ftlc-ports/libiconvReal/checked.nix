{ ports, ... }:
with ports;
[
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      # Preserve literal formats in gnulib's no-NLS fallback.
      substituteInPlace srclib/gettext.h \
        --replace-fail '# if defined __GNUC__ && !defined __clang__ && !defined __cplusplus' '# if 0' \
        --replace-fail 'define gettext(Msgid) ((const char *) (Msgid))' 'define gettext(Msgid) (Msgid)'
    '';
  }))
]
