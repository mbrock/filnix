{
  ports,
  final,
  prev,
  ...
}:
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
      # Subtract the misalignment so the aligned address keeps the capability
      # that rounding through an integer would drop.
      substituteInPlace crypto/mem.c \
        --replace-fail 'ret = (void *)((uintptr_t)ret & (uintptr_t)(~(alignment - 1)));' \
          'ret = (char *)ret - ((uintptr_t)ret & (alignment - 1));'
      # FTLC assigns a different ID to each translation unit's anonymous u128.
      substituteInPlace include/crypto/modes.h \
        --replace-fail 'GCM definitions */ typedef struct {' 'GCM definitions */ typedef struct ossl_gcm_u128 {'
    '';
    # The command never enables the secure heap, so its suite does not cover
    # the guarded and locked mapping that holds private keys.
    preCheck = (old.preCheck or "") + ''
      make -j$NIX_BUILD_CORES test/secmemtest
      test/secmemtest
    '';
  }))
]
# The small collector does not support threads.
++ prev.lib.optional (prev.lib.hasInfix "fil-ftlc-small" final.stdenv.cc.name) (
  configure "no-threads"
)
