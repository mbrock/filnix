{ ports, final, ... }:
with ports;
[
  (use (old: {
    configurePhase = "./configure.sh --trace";
    installPhase =
      final.lib.replaceStrings [ ''cp libpicosat.so "$out"/lib'' ] [ "" ]
        old.installPhase;
  }))
]
