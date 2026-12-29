{ ports, ... }:
with ports;
[
  # Checked strstr compares the needle at each position. Configure's quadratic
  # case runs for minutes because its alarm does not interrupt the search.
  (configure "gl_cv_func_strstr_linear=no")
  # The plain port groups all four stream helpers in fseterr.c.
  (configure "ac_cv_func___fseterr=no")
  # The plain port accesses FTLC's stream table directly. Checked code sees
  # only stream handles, so keep the table accesses inside the runtime.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      # Use the Fil-C rounding path instead of inline x87 instructions.
      substituteInPlace lib/fpucw.h --replace-fail '!defined __FILC__' '0'
      # Select the portable C implementation in longlong.h.
      substituteInPlace src/factor.c --replace-fail '# include "longlong.h"' \
        $'# define NO_ASM 1\n# include "longlong.h"'
      # The single binary also contains timeout, which forks and waits in
      # sigsuspend. Select sequential sort before FTLC scans for thread
      # creation and before it links the merge queue's condition variables.
      substituteInPlace src/sort.c \
        --replace-fail 'pthread_create (&thread, NULL, sortlines_thread, &args)' 'EAGAIN' \
        --replace-fail 'if (nthreads > 1)' 'if (false)'
      # gnulib already maps freadahead and freading to the checked calls.
      cat > lib/fseterr.c <<'EOF'
      #include <config.h>
      #include <stdio.h>
      void fseterr (FILE *fp) { __fseterr (fp); }
      int fpurge (FILE *fp) { __fpurge (fp); return 0; }
      EOF
    '';
  }))
]
