{ ports, ... }:
with ports;
[
  (addCMakeFlag "-DZINT_SHARED=OFF")
  (addCMakeFlag "-DZINT_STATIC=ON")
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      # Use Zint's double-precision fallbacks for ceilf, floorf and fmodf.
      substituteInPlace backend/common.h --replace-fail \
        '#if (defined(_MSC_VER) && _MSC_VER <= 1200) || defined(ZINT_IS_C89) /* VC6 or C89 */' '#if 1'
    '';
  }))
]
