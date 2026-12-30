{ ports, ... }:
with ports;
[
  # The C++ reader example needs floating-point output from checked iostreams.
  (addMesonFlag "-Dwith_INIReader=false")
  (use (_: {
    doCheck = true;
  }))
]
