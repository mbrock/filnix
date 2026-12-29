{ ports, ... }:
with ports;
[
  # Use Bash's bundled readline and termcap instead of pulling in ncurses.
  (removeConfigureFlag "--with-installed-readline")
  (use {
    propagatedBuildInputs = [ ];
    # FTLC always links statically. GCC needs dynamic libc for build tools.
    preConfigure = "unset NIX_CFLAGS_LINK";
    postPatch = ''
      # FTLC drops the tentative array of function pointers at link time.
      substituteInPlace trap.c --replace-fail 'SigHandler *original_signals[NSIG];' \
        'static SigHandler *original_signals[NSIG] = { 0 };'
      # Static shells cannot load the example shared objects.
      sed -i '/cd $(LOADABLES_DIR).*DESTDIR/d' Makefile.in
    '';
  })
  # FTLC provides these types and tcgetattr through its built-in headers.
  (configure "bash_cv_type_clock_t=yes")
  (configure "bash_cv_type_sigset_t=yes")
  (configure "bash_cv_type_socklen_t=yes")
  (configure "ac_cv_func_tcgetattr=yes")
  (configure "--disable-nls")
]
