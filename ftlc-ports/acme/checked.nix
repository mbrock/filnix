{ ports, ... }:
[
  (ports.use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace Makefile --replace-fail 'strip acme' ""
    '';
  }))
]
