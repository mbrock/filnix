{ ports, ... }:
with ports;
[
  # The x86 dispatch code reads XCR0 with xgetbv.
  (addCMakeFlag "-DWITH_ASM=OFF")
  # The C++ wrapper traps in its own test. Build the C codec and tools.
  (addCMakeFlag "-DBUILD_CXXLIBS=OFF")
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace src/libFLAC/window.c \
        --replace-fail 'fabsf(' 'fabs(' --replace-fail 'cosf(' 'cos('
      substituteInPlace src/test_streams/main.c --replace-fail 'lrintf(' 'lrint('
    '';
  }))
]
