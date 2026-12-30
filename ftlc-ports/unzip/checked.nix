{ ports, ... }:
with ports;
[
  # Let libc convert DOS timestamps without reading the timezone global.
  (addCFlag "-DHAVE_MKTIME")
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      # funzip links the regular crc32 object, whose header declares a
      # three-argument flush. Give the one-argument variant its own name.
      substituteInPlace unzpriv.h --replace-fail 'int   flush                OF((__GPRO__ ulg size));' \
        '#define flush funzip_flush
         int   flush                OF((__GPRO__ ulg size));'
      substituteInPlace unix/configure --replace-fail 'echo "int main(){ char k; memset' \
        'echo "#include <string.h>
      int main(){ char k; memset'
    '';
  }))
]
