{ ports, final, ... }:
with ports;
# Only plain FTLC uses the Nixpkgs recipe. The shared port already selects
# portable C and leaves kernel TLS off for static builds.
final.lib.optionals (!(final.stdenv.hostPlatform.isFtlcChecked or false)) [
  (arg { enableKTLS = false; })
  (configure "no-asm")
]
++ [
  # FTLC exposes termios's B0 macro in SM4 at link time. It also needs a
  # forward declaration to agree on the return type of X509 lookup callbacks.
  (patch ./ftlc.patch)

  # Each test executable links all of libcrypto again. Run upstream recipes
  # that exercise the command without linking separate test tools.
  (addMakeFlag "PROGRAMS=apps/openssl")
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      # On Linux bio_local.h maps the opaque tag to addrinfo. Give callers
      # the same tag, even when they only include the public header.
      substituteInPlace include/openssl/bio.h.in \
        --replace-fail 'struct bio_addrinfo_st BIO_ADDRINFO;' 'struct addrinfo BIO_ADDRINFO;'
    '';
    checkFlags = [ "VERBOSE_FAILURE_PROGRESS=1" ];
    # The shared port uses unstructured attributes. Keep the space-separated
    # list in one make argument instead of splitting it into build targets.
    preCheck =
      old.preCheck
      + "\n"
      + ''
        export HARNESS_JOBS=$NIX_BUILD_CORES
        checkFlagsArray+=("TESTS=test_ecparam test_genpkey test_genrsa test_app_s_client test_dgst test_enc test_enc_more test_passwd test_pkeyutl test_rand_config test_pkcs7 test_pkcs8 test_req test_verify_store test_rehash test_ca test_store")
      '';
  }))
]
