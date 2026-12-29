{ ports, ... }:
[
  (ports.use (import ../zlib/keep-headers.nix))
  (ports.use {
    doCheck = true;
    checkTarget = "test";
  })
]
