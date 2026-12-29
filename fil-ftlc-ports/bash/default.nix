{ ports, ... }:
with ports;
[
  # Native libc cannot call back into the shell's checked getenv.
  (removeConfigureFlag "bash_cv_getenv_redef=yes")
  (configure "bash_cv_getenv_redef=no")
  # The probe needs putenv. Keep FTLC's mktime for its native strftime;
  # only the unbuilt strptime loadable calls mktime directly.
  (configure "ac_cv_func_working_mktime=yes")
  # Checked FTLC compares the signedness of arguments and results across
  # translation units. Match the shared prototypes to the implementations.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace lib/sh/zcatfd.c \
        --replace-fail 'zwrite (int, char *, ssize_t)' 'zwrite (int, char *, size_t)'
      substituteInPlace lib/sh/ufuncs.c \
        --replace-fail $'\nint\nfalarm (' $'\nunsigned int\nfalarm ('
      substituteInPlace externs.h --replace-fail 'unsigned int fsleep (' 'int fsleep ('
      substituteInPlace lib/glob/{glob,gmisc}.c \
        --replace-fail 'char *glob_patscan (char *, char *,' 'unsigned char *glob_patscan (unsigned char *, unsigned char *,'
      substituteInPlace lib/glob/glob.c \
        --replace-fail 'udequote_pathname (char *' 'udequote_pathname (unsigned char *'
    '';
  }))
]
