{ ports, ... }:
with ports;
[
  (arg {
    http3Support = false;
    idnSupport = false;
    pslSupport = false;
  })
  (configure "--disable-threaded-resolver")
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      # The static curl output cannot depend on a shell for wcurl.
      substituteInPlace scripts/Makefile.in --replace-fail 'dist_bin_SCRIPTS = wcurl' 'dist_bin_SCRIPTS ='
      substituteInPlace src/tool_operate.c --replace-fail 'helpf(NULL);' 'helpf("no URL specified");'
      substituteInPlace include/curl/system.h --replace-fail '__builtin_popcountl(x)' '__builtin_popcountll(x)'
      substituteInPlace lib/easy_lock.h --replace-fail '#ifdef HAVE_BUILTIN_IA32_PAUSE' '#if 0'
      # Keep the buffer capability when dropping const for a callback.
      substituteInPlace lib/curl_setup.h --replace-fail '((void *)(uintptr_t)(const void *)(p))' '((void *)(p))'
      # Avoid compiling OpenSSL again at each libc probe.
      sed -i '/checking for struct timeval" >\&5/i curl_saved_libs=$LIBS; LIBS=
        /if test "$want_ares" = "yes"; then/i LIBS=$curl_saved_libs' configure
      # FTLC supplies rand as a built-in. Link conflicting declarations
      # of a user function instead, when FTLC checks the prototypes.
      sed -i '/checking if compiler halts on function prototype mismatch/,/compiler does not halt on function prototype mismatch/ {
        s/#include <stdlib.h>/int curl_probe(void);/
        s/rand(/curl_probe(/g
        s/ac_fn_c_try_compile/ac_fn_c_try_link/
      }' configure
      # Check the real signatures rather than declaring both as char(void).
      substituteInPlace configure \
        --replace-fail 'char HMAC_Update ();' '#include <openssl/hmac.h>' \
        --replace-fail 'return HMAC_Update ();' 'return HMAC_Update(NULL, NULL, 0);' \
        --replace-fail 'char SSL_connect ();' '#include <openssl/ssl.h>' \
        --replace-fail 'return SSL_connect ();' 'return SSL_connect(NULL);'
    '';
  }))
]
