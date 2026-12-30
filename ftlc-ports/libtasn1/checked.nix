{ ports, ... }:
with ports;
[
  # The gnulib probe rewrites an included file between compilations.
  # FTLC rejects the changed file when linking the two objects.
  (configure "gl_cv_header_wchar_h_correct_inline=yes")
]
