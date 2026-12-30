{ ports, final, ... }:
with ports;
[
  (addMakeFlag "CC=${final.stdenv.cc.targetPrefix}cc")
  (addMakeFlag "LD=${final.stdenv.cc.targetPrefix}cc")
]
