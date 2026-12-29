{ ports, ... }:
with ports;
[
  # FIGopen computes the path length at runtime. Checked FTLC requires a
  # constant stack allocation, so use Figlet's allocator on both search paths.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace figlet.c \
        --replace-fail 'fontpath = (char*)alloca(' 'fontpath = (char*)myalloc(' \
        --replace-fail '  return NULL;' '  free(fontpath); return NULL;' \
        --replace-fail '  return fontfile;' '  free(fontpath); return fontfile;'
    '';
  }))
]
