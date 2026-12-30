{ ports, ... }:
with ports;
[
  # The bundled Google Mock uses indirect calls that checked FTLC rejects.
  (addCMakeFlag "-DYAML_CPP_BUILD_TESTS=OFF")
  # The two unused policy objects collide with the runtime's std::ignore.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace src/contrib/dragonbox.h \
        --replace-fail '} ignore = {};' '} ignore_policy = {};'
    '';
  }))
]
