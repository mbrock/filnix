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
  }))
]
