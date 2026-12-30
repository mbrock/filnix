{ ports, ... }:
with ports;
[
  # The color conversion only uses the quotient. Checked libc lacks div.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace aha.c \
        --replace-fail 'div_t result;' "" \
        --replace-fail 'result = div (dividend, divisor);' "" \
        --replace-fail 'return result.quot;' 'return dividend / divisor;'
    '';
  }))
]
