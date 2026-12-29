{ ports, ... }:
with ports;
[
  # Fil-C's xz-5.8.4.patch includes <stdfil.h> for zinbounds/zmkptr checks,
  # which FTLC does not provide. Keep the alignment and range-decoder changes
  # in pure C instead.
  (skipPatch "xz-5.8.4.patch")
  # Use scalar dictionary and CRC routines until checked FTLC lowers their intrinsics.
  (configure "ac_cv_header_immintrin_h=no")
  (configure "--disable-clmul-crc")
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace src/liblzma/rangecoder/range_decoder.h \
        --replace-fail '&& (defined(__GNUC__) || defined(__clang__))' '&& 0'
      substituteInPlace src/xz/file_io.h \
        --replace-fail 'typedef union {' 'typedef union __attribute__((aligned(16))) {'
    '';
  }))
]
