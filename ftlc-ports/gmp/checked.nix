{ ports, ... }:
with ports;
[
  # FTLC has std::locale but lacks the ctype and numpunct facets.
  (configure "ac_cv_type_std__locale=no")
  (use (old: {
    preConfigure = (old.preConfigure or "") + ''
      export CXX="$NIX_CC/bin/c++"
      substituteInPlace gmp-h.in --replace-fail '#if defined (FILE)' '#if defined (FILE) || defined (EOF)'
      # GMP handles %n itself in printf/doprnt.c. Probe libc's truncation
      # without %n so GMP avoids its fallback, which loses embedded NULs.
      substituteInPlace configure --replace-fail " 'int n; return check (\"%nhello world\", &n);'" ""
      # The test allocator locates its guard words by byte offset.
      substituteInPlace tests/memory.c --replace-fail '(gmp_intptr_t)' '(unsigned char *)'
      # Discard the result inside a function with the callback's signature.
      substituteInPlace tests/mpz/t-nextprime.c \
        --replace-fail 'extern short diff1[];' 'extern short diff1[];
        static void prev(mpz_ptr p, mpz_srcptr x) { mpz_prevprime(p, x); }' \
        --replace-fail '(void (*)(mpz_t, const mpz_t)) mpz_prevprime' 'prev'
      # FTLC gives these multi-argument initializers the wrong dispatch signature.
      substituteInPlace gmpxx.h \
        --replace-fail 'f(state, z.get_mpz_t(), l1, l2);' \
          'if (f == gmp_randinit_lc_2exp) gmp_randinit_lc_2exp(state, z.get_mpz_t(), l1, l2);
           else f(state, z.get_mpz_t(), l1, l2);' \
        --replace-fail 'if (f (state, size) == 0)' \
          'if ((f == gmp_randinit_lc_2exp_size ? gmp_randinit_lc_2exp_size(state, size) : f(state, size)) == 0)'
      # Checked scanf lacks scansets and %n. Locale and GMP stream operators
      # cannot link. Keep the arithmetic suites and printf tests.
      substituteInPlace tests/misc/Makefile.in --replace-fail 't-scanf$(EXEEXT) t-locale$(EXEEXT)' ""
      sed -i '/^@WANT_CXX_TRUE@check_PROGRAMS =/,/t-rand$(EXEEXT)/s/t-\(iostream\|istream\|ostream\|locale\)$(EXEEXT)//g' tests/cxx/Makefile.in
    '';
  }))
]
