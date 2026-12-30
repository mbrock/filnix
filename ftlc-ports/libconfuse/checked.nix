{ ports, ... }:
with ports;
[
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace src/confuse.c --replace-fail 'void cfg_yylex_destroy' 'int cfg_yylex_destroy'
    '';
  }))
]
