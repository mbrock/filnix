{ ports, ... }:
with ports;
[
  # Checked FTLC does not yet expose FILE internals (__fpending), atexit, or
  # the glibc error_*/program_invocation_* globals. Use gnulib's conservative
  # fpending fallback, renamed replacement error globals, gnulib's program_name,
  # and explicit close_stdout before exit.
  (configure "ac_cv_have_decl_program_invocation_name=no")
  (configure "ac_cv_have_decl_program_invocation_short_name=no")
  (configure "gl_cv_have_weak=no")
  (configure "ac_cv_func_strerror_r=no")
  (configure "ac_cv_have_decl_strerror_r=no")
  (configure "ac_cv_header_stdckdint_h=no")
  (configure "ac_cv_working_alloca_h=no")
  (configure "ac_cv_func_alloca_works=no")
  (addCFlag "-DAVOID_ANY_THREADS=1")
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace lib/xalloc-oversized.h \
        --replace-fail '#if 7 <= __GNUC__' '#if 0 && 7 <= __GNUC__' \
        --replace-fail '#elif 5 <= __GNUC__' '#elif 0 && 5 <= __GNUC__'
      substituteInPlace lib/intprops-internal.h \
        --replace-fail '# define _GL_HAS_BUILTIN_ADD_OVERFLOW __has_builtin (__builtin_add_overflow)' '# define _GL_HAS_BUILTIN_ADD_OVERFLOW 0' \
        --replace-fail '# define _GL_HAS_BUILTIN_OVERFLOW_P __has_builtin (__builtin_mul_overflow_p)' '# define _GL_HAS_BUILTIN_OVERFLOW_P 0' \
        --replace-fail '202311 <= __STDC_VERSION__' '0'
      substituteInPlace lib/fpending.c \
        --replace-fail '# error "Please port gnulib fpending.c to your platform!"' '/* Checked FTLC does not expose FILE internals; use gnulib fallback. */'
      substituteInPlace lib/error.in.h \
        --replace-fail '#if defined __GNUC__ || defined __clang__' '#if 0' \
        --replace-fail '#if @REPLACE_ERROR@' '#if 1' \
        --replace-fail '#if @REPLACE_ERROR_AT_LINE@' '#if 1' \
        --replace-fail 'extern void (*error_print_progname) (void);' $'#define error_print_progname rpl_error_print_progname\n#define error_message_count rpl_error_message_count\n#define error_one_per_line rpl_error_one_per_line\nextern void (*error_print_progname) (void);'
      substituteInPlace lib/progname.c \
        --replace-fail '#if HAVE_DECL_PROGRAM_INVOCATION_NAME' '#if 0' \
        --replace-fail '#if HAVE_DECL_PROGRAM_INVOCATION_SHORT_NAME' '#if 0'
      substituteInPlace lib/getprogname.c \
        --replace-fail '# if HAVE_DECL_PROGRAM_INVOCATION_SHORT_NAME' $'# if 1\n  extern const char *program_name;\n  return program_name ? last_component (program_name) : "?";\n# elif 0'
      substituteInPlace lib/mbtowc-lock.h \
        --replace-fail $'  mbtowc (NULL, NULL, 0);\n\n  return mbtowc (pwc, p, m);' $'  if (!p) return 0;\n  if (!m) return -1;\n  unsigned char c = (unsigned char)p[0];\n  if (c == 0) { if (pwc) *pwc = 0; return 0; }\n  if (c < 0x80) { if (pwc) *pwc = c; return 1; }\n  unsigned int wc = 0;\n  size_t len = (c & 0xe0) == 0xc0 ? 2 : (c & 0xf0) == 0xe0 ? 3 : (c & 0xf8) == 0xf0 ? 4 : 0;\n  if (!len || len > m) return -1;\n  wc = c & (len == 2 ? 0x1f : len == 3 ? 0x0f : 0x07);\n  for (size_t i = 1; i < len; ++i) {\n    unsigned char b = (unsigned char)p[i];\n    if ((b & 0xc0) != 0x80) return -1;\n    wc = (wc << 6) | (b & 0x3f);\n  }\n  if (pwc) *pwc = (wchar_t)wc;\n  return (int)len;'
      substituteInPlace lib/xalloc-die.c \
        --replace-fail 'abort ();' 'exit (exit_failure);'
      substituteInPlace src/hello.c \
        --replace-fail 'atexit (close_stdout);' '/* atexit not yet wrapped in checked FTLC; call close_stdout before exit. */' \
        --replace-fail 'exit (out == stderr ? EXIT_FAILURE : EXIT_SUCCESS);' 'if (out != stderr) close_stdout (); exit (out == stderr ? EXIT_FAILURE : EXIT_SUCCESS);' \
        --replace-fail 'exit (EXIT_SUCCESS);' 'close_stdout (); exit (EXIT_SUCCESS);' \
        --replace-fail 'len = strlen (greeting_msg) + 1;' 'const char *raw_greeting = greeting_msg; len = strlen (greeting_msg) + 1;' \
        --replace-fail 'wprintf (L"%ls\n", mb_greeting);' 'printf ("%s\n", raw_greeting);'
    '';
  }))
]
