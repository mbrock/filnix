{ ports, ... }:
with ports;
[
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      # Select the scalar floating-point predictor on x86 too.
      substituteInPlace libtiff/tif_predict.c \
        --replace-fail '#if defined(__x86_64__) || (defined(_M_X64) && !defined(_M_ARM64EC))' '#if 0'
      substituteInPlace libtiff/tiffiop.h --replace-fail 'fabsf(' 'fabs('
    '';
  }))
]
