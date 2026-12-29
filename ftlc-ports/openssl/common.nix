{ ports, ... }:
with ports;
[
  # FTLC's Linux headers lack the kernel TLS socket options and structures.
  (arg { enableKTLS = false; })
  # FTLC cannot assemble the call in x86_64cpuid.s.
  (configure "no-asm")
  # FTLC exposes termios's B0 macro in SM4 at link time. It also needs a
  # forward declaration to agree on the return type of X509 lookup callbacks.
  (patch ./ftlc.patch)

  # Each test executable links all of libcrypto again. Run upstream recipes
  # that exercise the command without linking separate test tools.
  (addMakeFlag "PROGRAMS=apps/openssl")
  (use (old: {
    checkFlags = old.checkFlags ++ [
      (
        "TESTS=test_ecparam test_genpkey test_genrsa test_app_s_client test_dgst test_enc"
        + " test_enc_more test_passwd test_pkeyutl test_rand_config test_pkcs7 test_pkcs8"
        + " test_req test_verify_store test_rehash test_ca test_store"
      )
    ];
  }))
]
