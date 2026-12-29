{ ports, ... }:
with ports;
[
  # Cross configuration assumes sigsetjmp exists when sigaction does.
  # Checked FTLC supports ordinary setjmp and longjmp only.
  (configure "bash_cv_func_sigsetjmp=missing")
  # Use Readline's signal and FIONREAD paths until checked FTLC supports
  # signal masks and select's mutable descriptor sets.
  (configure "bash_cv_posix_signals=no")
  (configure "ac_cv_func_select=no")
  (configure "ac_cv_func_setitimer=no")
]
