{ ports, ... }:
with ports;
[
  # The Fil-C port uses SIMDe half-precision vectors that FTLC cannot parse.
  (addCMakeFlag "-DSIMDE_NEON=OFF")
  (addCMakeFlag "-DREQUIRE_SIMD=OFF")
  (addCMakeFlag "-DWITH_SIMD=OFF")
  # The scalar 8- and 12-bit DCTs use different coefficient types. Neither
  # calls the SIMD functions, so omit their conflicting declarations.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace src/jcdctmgr.c src/jddctmgr.c --replace-fail '#include "jsimddct.h"' ""
      # Add the padding to the allocation so that YUV rows keep their bounds.
      substituteInPlace src/turbojpeg.c \
        --replace-fail '(unsigned char *)PAD((JUINTPTR)_tmpbuf[i], 32)' \
                       '(_tmpbuf[i] + (-(JUINTPTR)_tmpbuf[i] & 31))' \
        --replace-fail '(unsigned char *)PAD((JUINTPTR)_tmpbuf2[i], 32)' \
                       '(_tmpbuf2[i] + (-(JUINTPTR)_tmpbuf2[i] & 31))'
      # CMake builds this test only when it finds fmemopen.
      substituteInPlace CMakeLists.txt --replace-fail 'if(UNIX)
          add_test(NAME bmpsizetest-' 'if(HAVE_FMEMOPEN)
          add_test(NAME bmpsizetest-'
      # Checked fmemopen only supports reads. The writer tests check the
      # dimensions without reading back the headers, so use temporary files.
      substituteInPlace src/bmpsizetest.c \
        --replace-fail 'fmemopen((void *)&bh, 54, "w")' 'tmpfile()' \
        --replace-fail 'fmemopen((void *)&gh, 30, "w")' 'tmpfile()' \
        --replace-fail 'fmemopen((void *)&ph, 80, "w")' 'tmpfile()' \
        --replace-fail 'fmemopen((void *)&th, 18, "w")' 'tmpfile()'
    '';
  }))
]
