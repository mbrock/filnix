{ ports, final, ... }:
with ports;
[
  (use (old: {
    # Wget runs on one thread. Avoid pulling threaded fork paths into the link.
    propagatedBuildInputs = map (
      dep:
      if dep == final.openssl then
        dep.overrideAttrs (ssl: {
          configureFlags = final.lib.unique (ssl.configureFlags ++ [ "no-threads" ]);
        })
      else
        dep
    ) old.propagatedBuildInputs;
    postPatch = (old.postPatch or "") + ''
      # The fuzzer interposes exit with dlsym, unavailable in static executables.
      substituteInPlace Makefile.in --replace-fail 'util fuzz tests' 'util tests'
      # Keep wget's fallback separate from the native strerror helper.
      substituteInPlace src/utils.{c,h} --replace-fail strlcpy wget_strlcpy
      substituteInPlace src/css-url.c --replace-fail 'extern void yylex_destroy' 'extern int yylex_destroy'
      # Preserve the duplicate filter's ordering on ties even with an unstable qsort.
      substituteInPlace src/cookies.c --replace-fail 'return dgdiff ? dgdiff : pgdiff;' \
        'return dgdiff ? dgdiff : pgdiff ? pgdiff : equality_comparator (p1, p2);'
      # Probe the monotonic clock directly with clock_getres.
      substituteInPlace src/ptimer.c --replace-fail _SC_MONOTONIC_CLOCK NO_SYSCONF_CHECK
      substituteInPlace src/host.c --replace-fail 'IN6_ARE_ADDR_EQUAL (&cur->data.d6, &ip->data.d6)' '(!memcmp (&cur->data.d6, &ip->data.d6, sizeof (struct in6_addr)))'
    '';
  }))
]
