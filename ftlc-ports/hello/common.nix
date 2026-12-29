{ ports, ... }:
with ports;
[
  # The inline probe rewrites an included file between compilations.
  # FTLC rejects the changed file when it links the two objects.
  (configure "gl_cv_header_wchar_h_correct_inline=yes")
  # Only the MinGW console workaround calls fseterr in this gnulib snapshot.
  (patch ./hello.patch)
]
