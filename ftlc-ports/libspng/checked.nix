{ ports, ... }:
with ports;
[
  # The checked runtime lacks the SSE defilter intrinsics and fpclassifyf.
  # Comparing with zero accepts both signs of zero, as FP_ZERO does.
  (addMesonFlag "-Denable_opt=false")
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace spng/spng.c \
        --replace-fail 'FP_ZERO == fpclassify(exponent)' 'exponent == 0.0f'
    '';
  }))
]
