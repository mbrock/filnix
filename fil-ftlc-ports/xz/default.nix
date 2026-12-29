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
  # The small collector has no workers. Use the same stream encoder on both.
  (configure "--disable-threads")
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace src/liblzma/rangecoder/range_decoder.h \
        --replace-fail '&& (defined(__GNUC__) || defined(__clang__))' '&& 0'
      substituteInPlace src/xz/file_io.h \
        --replace-fail 'typedef union {' 'typedef union __attribute__((aligned(16))) {'
      # The encoder callback crosses translation units. Give its argument
      # types stable tags so the checked linker can match the declarations.
      sed -i '/^typedef struct {$/ { N
        /Extra amount of data/s/struct {/struct lzma_lz_encoder_options_s {/
        /Data specific to the LZ-based encoder/s/struct {/struct lzma_lz_encoder_s {/
        /size_t dict_size;/s/struct {/struct lzma_lz_decoder_options_s {/
        /Data specific to the LZ-based decoder/s/struct {/struct lzma_lz_decoder_s {/
      }' src/liblzma/lz/lz_{encoder,decoder}.h
    '';
  }))
]
