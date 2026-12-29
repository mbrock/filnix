{ ports, ... }:
with ports;
[
  # The generators run on the build machine. Keep the target's static
  # linker flags out of the native GCC invocation.
  (use (old: {
    makeFlags = [ "B.cc=env NIX_CFLAGS_LINK= gcc" ];
    # Embed sqlite_cfg.h so consumers can link after the build tree is gone.
    preConfigure = old.preConfigure + ''
      substituteInPlace main.mk --replace-fail '$(T.cc.sqlite) -c sqlite3.c' \
        '$(T.cc.sqlite) -E sqlite3.c -o sqlite3.i && $(T.cc.sqlite) -c sqlite3.i'
    '';
  }))
]
