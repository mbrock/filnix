{ ports, ... }:
with ports;
[
  # The POSIX target keeps Unix APIs without trying to load libreadline.so
  # into a static executable.
  (use (old: {
    buildInputs = [ ];
    propagatedBuildInputs = [ ];
    makeFlags = old.makeFlags ++ [
      "PLAT=posix"
      "MYLIBS="
    ];
    # Embed private headers before Nix removes the build tree. Otherwise
    # FTLC tries to reopen them when another package links liblua.a.
    postPatch = old.postPatch + ''
      sed -i '/$(CMCFLAGS) -c/d' src/Makefile
      echo '%.o: %.c ; $(CC) $(CFLAGS) -E $< -o $*.i && $(CC) $(CFLAGS) -c $*.i -o $@' >> src/Makefile
    '';
  }))
]
