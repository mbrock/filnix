{ ports, ... }:
with ports;
[
  # Keep the buffer bounds when casting between pointer types.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace src/file.h --replace-fail '((T)(uintptr_t)(b))' '((T)(b))'
    '';
  }))
]
