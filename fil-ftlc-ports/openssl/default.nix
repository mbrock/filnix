{ ports, ... }:
with ports;
[
  # FTLC's static libc always fails dlopen and dlsym. OpenSSL's no-module
  # leaves the loader in libcrypto even when all providers are built in.
  (configure "no-dso")
  # Checked FTLC cannot fork a threaded process. Keep library threads and
  # build the command without the multi-process speed and responder modes.
  (configure "-DHAVE_FORK=0")
  # Use the datagram BIO's sendto/recvfrom path. Checked FTLC does not
  # transfer ancillary data through native message headers.
  (configure "-DNO_RECVMMSG")
  (configure "-DNO_RECVMSG")
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      # Use the same heap allocation for small and large power tables.
      # Checked FTLC cannot restore a dynamic stack allocation yet.
      substituteInPlace crypto/bn/bn_exp.c --replace-fail '#ifdef alloca' '#if 0'
      # Use OpenSSL's mutex implementation until checked FTLC supports
      # reader-writer locks. Readers and writers both take the same lock.
      substituteInPlace crypto/threads_pthread.c --replace-fail \
        '#if defined(PTHREAD_RWLOCK_INITIALIZER)' '#if 0'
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
