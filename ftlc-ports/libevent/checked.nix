{ ports, final, ... }:
with ports;
[
  (configure "ac_cv_header_sys_devpoll_h=no")
  (configure "ac_cv_header_sys_event_h=no")
  (configure "ac_cv_header_sys_uio_h=no")
  # The regression executable combines fork and worker threads.
  (configure "--disable-libevent-regress")
  # Use openssl.pc instead of probing SSL_new with a guessed prototype.
  (use (old: {
    nativeBuildInputs = (old.nativeBuildInputs or [ ]) ++ [
      final.buildPackages.pkg-config
    ];
  }))
]
++ final.lib.optional (final.lib.hasInfix "fil-ftlc-small" final.stdenv.cc.name) (
  configure "--disable-thread-support"
)
