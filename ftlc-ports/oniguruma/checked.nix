{ ports, ... }:
with ports;
[
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      # Use the switch interpreter instead of computed gotos.
      sed -i '/^#define USE_GOTO_LABELS_AS_VALUES$/d' src/regint.h
      # Give the parser environment the same tag in every translation unit.
      substituteInPlace src/regparse.h --replace-fail \
        $'typedef struct {\n  OnigOptionType   options;' $'typedef struct ParseEnv {\n  OnigOptionType   options;'
    '';
  }))
]
