{ ports, ... }:
with ports;
[
  # The optional XAR reader pulls in the dynamic XML loader.
  (arg { xarSupport = false; })
  (configure "ac_cv_header_linux_fiemap_h=no")
  (configure "ac_cv_header_sys_queue_h=no")
  # The bzip2 archive disagrees on the types of its private state pointers.
  (configure "--without-bz2lib")
  (configure "ac_cv_lib_z_inflate=yes")
  (configure "ac_cv_lib_lzma_lzma_stream_decoder=yes")
  (configure "ac_cv_lib_zstd_ZSTD_decompressStream=yes")
  (configure "ac_cv_lib_zstd_ZSTD_compressStream=yes")
  # Preserve bounds when removing const from filter buffers and cached names.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      sed -i 's/\*)(uintptr_t)/\*)/g' libarchive/*.c tar/*.c
    '';
  }))
]
