{ ports, ... }:
with ports;
[
  # The Fil-C patches guard their portable paths with __FILC__.
  (addCFlag "-D__FILC__")
  (addCMakeFlag "-DZSTD_MULTITHREAD_SUPPORT=OFF")
  (use (old: {
    doCheck = true;
    postPatch = (old.postPatch or "") + ''
      # Give the weak trace callbacks the same parameter type in every unit.
      substituteInPlace lib/common/zstd_trace.h \
        --replace-fail 'typedef struct {' 'typedef struct ZSTD_Trace_s {'
      # The checked runtime cannot import a native dictionary mapping.
      substituteInPlace programs/fileio.c \
        --replace-fail '#if (PLATFORM_POSIX_VERSION > 0)' '#if 0'
      # Only the threaded build resolves the default worker count. The
      # benchmark and dictionary trainer would otherwise receive -1.
      substituteInPlace programs/zstdcli.c \
        --replace-fail '(void)singleThread; (void)nbWorkers;' '(void)singleThread; nbWorkers = 1;'
    '';
  }))
]
