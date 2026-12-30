{ ports, ... }:
with ports;
[
  # Native libc cannot call back into the shell's checked getenv.
  (removeConfigureFlag "bash_cv_getenv_redef=yes")
  (configure "bash_cv_getenv_redef=no")
  # The probe needs putenv. Keep FTLC's mktime for its native strftime;
  # only the unbuilt strptime loadable calls mktime directly.
  (configure "ac_cv_func_working_mktime=yes")
  # Nixpkgs applies GNU bash patches with -p0, so apply our -p1 patches here:
  # - bash-5.3.patch aligns SAVED_VAR.desired_setting so unwind_protect does
  #   not strip pointer/jmp_buf capabilities when saving them by memcpy.
  # - readonly-environ.patch copies env[i] before splitting at '=' and drops
  #   direct writes to environ because checked FTLC keeps environ read-only.
  # - printf-convwidestr-oob.patch guards ws[prec] in convwidestr when
  #   HAVE_WCSNRTOMBS is unset and prec >= wcslen(ws).
  # Also match shared prototypes to implementations across translation units
  # because checked FTLC checks argument/return signedness across TUs.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      patch -p1 < ${../../ports/patch/bash-5.3.patch}
      patch -p1 < ${./readonly-environ.patch}
      patch -p1 < ${./printf-convwidestr-oob.patch}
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
