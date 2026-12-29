{ ports, ... }:
with ports;
[
  # The native search tree cannot call a checked comparator. Let tparm
  # parse the format on each call instead of caching the parse tree.
  (configure "ac_cv_func_tsearch=no")
  (use (old: {
    postPatch = old.postPatch + ''
      # lib_tparm renames the tag as well as the typedef to avoid search.h's
      # ENTRY. Only the typedef conflicts. Keep the tag for callback signatures.
      substituteInPlace ncurses/tinfo/lib_tparm.c --replace-fail '#define entry _ncu_entry' ""
      # Termlib uses void for NCURSES_CH_T. It never calls this wide-character
      # helper, so omit its conflicting prototype just like _nc_wchstrlen's.
      substituteInPlace ncurses/curses.priv.h --replace-fail \
        $'#if USE_WIDEC_SUPPORT\nextern NCURSES_EXPORT(int) _nc_build_wch' \
        $'#if USE_WIDEC_SUPPORT && !(defined(USE_TERMLIB) || defined(USE_BUILD_CC))\nextern NCURSES_EXPORT(int) _nc_build_wch'
    '';
  }))
]
