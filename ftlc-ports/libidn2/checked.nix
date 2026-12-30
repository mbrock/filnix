{ ports, ... }:
with ports;
[
  # libpsl links both archives. Use one copy of the Unicode category types.
  (configure "ac_cv_libunistring=yes")
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace lib/tr46map.h \
        --replace-fail $'typedef struct\n{\n  uint32_t cp1;' $'typedef struct IDNAMap\n{\n  uint32_t cp1;' \
        --replace-fail $'typedef struct\n{\n  uint32_t cp1, cp2;' $'typedef struct NFCQCMap\n{\n  uint32_t cp1, cp2;'
    '';
  }))
]
