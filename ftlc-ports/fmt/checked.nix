{ ports, ... }:
with ports;
[
  # The implementation tests include private definitions twice under FTLC.
  (addCMakeFlag "-DFMT_TEST=OFF")
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      # Use the same locale-free declarations in the archive and installed headers.
      substituteInPlace include/fmt/base.h \
        --replace-fail 'define FMT_USE_LOCALE (FMT_OPTIMIZE_SIZE <= 1)' 'define FMT_USE_LOCALE 0' \
        --replace-fail 'return std::is_constant_evaluated();' 'return __builtin_is_constant_evaluated();'
      substituteInPlace include/fmt/format.h \
        --replace-fail 'FMT_HAS_BUILTIN(__builtin_addcll)' '0' \
        --replace-fail 'auto fill(OutputIt it,' 'auto fill_padding(OutputIt it,' \
        --replace-fail 'it = fill<Char>(' 'it = fill_padding<Char>('
    '';
  }))
]
