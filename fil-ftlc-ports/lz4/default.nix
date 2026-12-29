{ ports, ... }:
with ports;
[
  # Both collectors can use buffered I/O. The small collector cannot run workers.
  (addCFlag "-DLZ4IO_MMAP_SUPPORT=0")
  (addCMakeFlag "-DLZ4_BUILD_MULTITHREAD=OFF")
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      # Closing stdin lets fopen reuse descriptor zero with the dictionary's EOF state.
      substituteInPlace programs/lz4io.c \
        --replace-fail 'fclose(dictFile);' 'if (!LZ4IO_isStdin(dictFilename)) fclose(dictFile);'
    '';
  }))
]
