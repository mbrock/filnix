{ ports, ... }:
with ports;
[
  # Discount builds an archive by default and rejects Autoconf's switches.
  (use {
    configurePlatforms = [ ];
    configureFlags = [
      "--debian-glitch"
      "--pkg-config"
      "--h1-title"
    ];
    postPatch = ''
      # Keep the public types opaque, with the tags used by the library.
      substituteInPlace mkdio.h.in --replace-fail 'typedef void MMIOT;' 'typedef struct document MMIOT;' \
        --replace-fail 'typedef void mkd_flag_t;' 'typedef struct mkd_flag_t mkd_flag_t;'
      substituteInPlace markdown.h --replace-fail 'typedef struct { char bit' 'typedef struct mkd_flag_t { char bit'
      sed -i '/#include "tags.h"/d' main.c
      sed -i 's/^void mkd_e_\([a-z_]*\)(void *\*/void mkd_e_\1(MMIOT */' mkdio.h.in
      substituteInPlace markdown.h --replace-fail '(*mkd_free_t)(char*, void*)' '(*mkd_free_t)(char*, int, void*)' \
        --replace-fail 'mkd_callback_t func, free;' 'mkd_callback_t func; mkd_free_t free;'
      substituteInPlace mkdio.c --replace-fail 'mkd_callback_t free' 'mkd_free_t free'
      # Both anchor writers return void. Give their context the callback type.
      substituteInPlace markdown.h --replace-fail 'int (*mkd_sta_function_t)(const int,const void*)' 'void (*mkd_sta_function_t)(int, void*)'
      substituteInPlace generate.c --replace-fail $'Qchar(int c, MMIOT *f)\n{' $'Qchar(int c, void *ctx)\n{\n    MMIOT *f = ctx;'
      substituteInPlace Csio.c --replace-fail $'Csputc(int c, Cstring *iot)\n{' $'Csputc(int c, void *ctx)\n{\n    Cstring *iot = ctx;'
      substituteInPlace cstring.h --replace-fail 'Csputc(int, Cstring *)' 'Csputc(int, void *)'
      # Public MMIOT handles are documents. The flags live in their context.
      substituteInPlace flags.c --replace-fail 'mkd_mmiot_flags(FILE *f, MMIOT *m,' 'mkd_mmiot_flags(FILE *f, Document *doc,' \
        --replace-fail 'if ( m )' 'if ( doc && doc->ctx )' --replace-fail '&(m->flags)' '&(doc->ctx->flags)'
    '';
  })
]
