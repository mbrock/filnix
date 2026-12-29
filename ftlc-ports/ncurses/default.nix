{ ports, ... }:
with ports;
[
  (use (old: {
    inherit (import ../zlib/keep-headers.nix) postUnpack;
    # lib_termcap.c includes capdefaults.c as a header.
    preFixup = ''
      cd "$NIX_BUILD_TOP"
      find "$out/share/ftlc" ! -type d ! -name '*.h' ! -name capdefaults.c -delete
      find "$out/share/ftlc" -type d -empty -delete
    '';
    postPatch = old.postPatch + ''
      # FTLC lacks getlogin. Battleship uses this name only to greet the player.
      substituteInPlace test/bs.c --replace-fail 'getlogin()' 'getenv("LOGNAME")'
      # FTLC can resolve cur_term to a client's shorter public declaration
      # at link time. Read it as the full TERMINAL inside the library.
      substituteInPlace ncurses/term.priv.h \
        --replace-fail '} TERMINAL;' $'} TERMINAL;\n#define cur_term ((TERMINAL *)cur_term)'
      substituteInPlace ncurses/tinfo/lib_cur_term.c \
        --replace-fail 'NCURSES_EXPORT_VAR(TERMINAL *) cur_term' $'#undef cur_term\nNCURSES_EXPORT_VAR(TERMINAL *) cur_term'
      # FTLC treats form structs from different translation units as
      # distinct types. Copy the default values by their object representation.
      substituteInPlace form/frm_def.c \
        --replace-fail '*form = *_nc_Default_Form;' 'memcpy(form, _nc_Default_Form, sizeof(*form));'
      substituteInPlace form/fld_dup.c form/fld_link.c \
        --replace-fail '*New_Field = *_nc_Default_Field;' 'memcpy(New_Field, _nc_Default_Field, sizeof(*New_Field));'
      substituteInPlace form/fld_ftlink.c \
        --replace-fail '*nftyp = *_nc_Default_FieldType;' 'memcpy(nftyp, _nc_Default_FieldType, sizeof(*nftyp));'
      substituteInPlace form/fty_generic.c \
        --replace-fail '*res = *_nc_Default_FieldType;' 'memcpy(res, _nc_Default_FieldType, sizeof(*res));'
      # FTLC misses the C++ demo's references to TYPE_ENUM and TYPE_INTEGER
      # when it selects archive members from libform.
      substituteInPlace c++/Makefile.in \
        --replace-fail '$(OBJS_DEMO) $(LDFLAGS_DEFAULT)' \
          '$(OBJS_DEMO) ../objects/fty_enum.o ../objects/fty_int.o $(LDFLAGS_DEFAULT)'
    '';
  }))
]
