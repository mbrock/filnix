{ ports, ... }:
with ports;
[
  # Checked strstr compares the needle at each position. Configure's quadratic
  # case runs for minutes because its alarm does not interrupt the search.
  (configure "gl_cv_func_strstr_linear=no")
  # The plain port accesses FTLC's stream table directly. Checked code sees
  # only stream handles, so keep the table accesses inside the runtime.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      sed -i '/^void$/,$d' lib/fseterr.c
      cat >> lib/fseterr.c <<'EOF'
      void fseterr (FILE *fp) { __fseterr (fp); }
      size_t freadahead (FILE *fp) { return __freadahead (fp); }
      bool freading (FILE *fp) { return __freading (fp); }
      int fpurge (FILE *fp) { __fpurge (fp); return 0; }
      EOF
    '';
  }))
]
