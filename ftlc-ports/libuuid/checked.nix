{ ports, ... }:
with ports;
[
  # Nixpkgs aliases libuuid to util-linux-minimal. Only the utilities need capabilities.
  (arg {
    capabilitiesSupport = false;
    writeSupport = false;
  })
  (configure "--disable-all-programs")
  (configure "--enable-libuuid")
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace include/c.h --replace-fail 'sysconf(_SC_HOST_NAME_MAX)' '64L'
      # Archive replay needs the header contents after the build directory is gone.
      substituteInPlace Makefile.in --replace-fail '-include config.h' '-I.'
      sed -i '1i#include "config.h"' libuuid/src/*.c lib/*.c
    '';
    outputs = [
      "out"
      "dev"
      "lib"
      "man"
    ];
    makeFlags = [ "usrlib_execdir=${placeholder "lib"}/lib" ];
    postInstall = "";
  }))
]
