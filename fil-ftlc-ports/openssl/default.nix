{ ports, ... }:
with ports;
[
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      # On Linux bio_local.h maps the opaque tag to addrinfo. Give callers
      # the same tag, even when they only include the public header.
      substituteInPlace include/openssl/bio.h.in \
        --replace-fail 'struct bio_addrinfo_st BIO_ADDRINFO;' 'struct addrinfo BIO_ADDRINFO;'
      # FTLC assigns a different ID to each translation unit's anonymous u128.
      substituteInPlace include/crypto/modes.h \
        --replace-fail 'GCM definitions */ typedef struct {' 'GCM definitions */ typedef struct ossl_gcm_u128 {'
    '';
  }))
]
