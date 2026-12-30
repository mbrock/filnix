{ ports, ... }:
with ports;
[
  # Autoconf declares wget_wch as char (void), unlike the checked archive.
  (configure "ac_cv_lib_ncursesw_wget_wch=yes")
  # FTLC implements glob, but gnulib guesses glibc's stack limit when crossing.
  (configure "ac_cv_func_glob=yes")
  (configure "gl_cv_glob_overflows_stack=no")
  (addCFlag ''-DP_tmpdir="/tmp"'')
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      # Use terminal escape sequences without Linux virtual-console ioctls.
      sed -i 's/^#ifdef __linux__$/#if 0/' src/nano.c src/winio.c
      substituteInPlace src/nano.c --replace-fail 'putenv("TERM=vt220")' 'setenv("TERM", "vt220", 0)'
    '';
  }))
]
