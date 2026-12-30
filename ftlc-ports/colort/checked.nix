{ ports, ... }:
with ports;
[
  # strtol needs a terminator after the two hex digits.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace colort.c \
        --replace-fail 'char hex[2] = {input[index++], input[index]};' \
                       'char hex[3] = {input[index], input[index + 1], 0};'
    '';
  }))
]
