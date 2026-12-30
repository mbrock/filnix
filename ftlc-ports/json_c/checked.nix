{ ports, ... }:
with ports;
[
  # json_tokener is public. Keep its ABI even though FTLC suggests a
  # smaller field order, and leave other warnings fatal.
  (addCFlag "-Wno-error=padding")
  # The compile-only probe sees a declaration but the checked runtime
  # cannot switch thread locales.
  (addCMakeFlag "-DHAVE_USELOCALE=OFF")
  # Select the getrandom path instead of the unavailable arc4random.
  (addCMakeFlag "-DHAVE_ARC4RANDOM=OFF")
]
