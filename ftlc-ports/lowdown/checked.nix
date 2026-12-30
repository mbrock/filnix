{ ports, final, ... }:
with ports;
[
  (addMakeFlag "LDADD=-lunistring")
  (use (old: {
    buildInputs = (old.buildInputs or [ ]) ++ [ final.libunistring ];
    postPatch = (old.postPatch or "") + ''
      # FTLC provides arc4random_buf but not the other two functions.
      substituteInPlace compats.c --replace-fail '_PATH_TTY' '"/dev/tty"' \
        --replace-fail 'arc4random_buf(void* b, size_t n)' 'lowdown_arc4random_buf(void* b, size_t n)'
      # The %e conversion counts as assigned even if the trailing % is absent.
      substituteInPlace latex.c --replace-fail 'if (sscanf(dimbuf, "%e%%", &pct) == 1)' \
        'char *end; pct = strtof(dimbuf, &end); if (end != dimbuf)'
      # libunistring can measure a bounded UTF-8 slice without mbsnrtowcs.
      echo 'Libs.private: -lunistring' >> lowdown.in.pc
      for file in term.c gemini.c; do
        slice='const uint8_t *s = (const uint8_t *)buf;'
        if [ "$file" = gemini.c ]; then
          slice='const uint8_t *s = (const uint8_t *)in->data; size_t sz = in->size;'
        fi
        sed -i '/^#include <wchar.h>/a#include <uniwidth.h>\n#include <unistr.h>
          /^rndr_mbswidth(/,/^}/ { /^rndr_mbswidth(/b; /^}/b; d; }
          /buffer for counting wchar/d; /size of buf \*\//d; /free(.*->buf);/d' "$file"
        sed -i "/^rndr_mbswidth(/a{\\n $slice\\n return u8_check(s, sz) ? sz : u8_width(s, sz, \"UTF-8\");" "$file"
      done
    '';
  }))
]
