{ ports, ... }:
with ports;
[
  # Checked strstr compares the needle at each position. Configure's quadratic
  # case runs for minutes because its alarm does not interrupt the search.
  (configure "gl_cv_func_strstr_linear=no")
]
