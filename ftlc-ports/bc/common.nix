{ ports, final, ... }:
with ports;
[
  # Autoconf declares these functions as char f(void). FTLC uses those
  # declarations while compiling the library bodies at link time.
  (configure "ac_cv_lib_ncurses_tparm=yes")
  (configure "ac_cv_lib_readline_readline=yes")
  # The build machine runs flex. The scanner defines its own yywrap, so
  # the target needs no libfl.
  (use (old: {
    buildInputs = final.lib.remove final.flex old.buildInputs;
    propagatedBuildInputs = final.lib.remove final.flex old.propagatedBuildInputs;
    postPatch = ''
      # FTLC requires the same char signedness as Readline and ncurses.
      substituteInPlace configure.ac --replace-fail ' -funsigned-char' ""
      # numeric.c aliases dc_number to bc_struct. Give every translation
      # unit the same pointer type so FTLC can match dc_data return values.
      substituteInPlace dc/dc.h --replace-fail 'struct dc_number *dc_num' 'struct bc_struct *dc_num'
    '';
  }))
]
