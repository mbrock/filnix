{ ports, final, ... }:
with ports;
[
  (configure "--without-plugins")
  (use (old: {
    buildInputs = old.buildInputs ++ [ final.libiconv ];
  }))
  (configure "LIBS=-liconv")
]
