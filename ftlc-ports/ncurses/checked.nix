{ ports, ... }:
with ports;
[
  # The SIGTSTP handler also needs sigprocmask. Use the signal fallback
  # until checked FTLC supports signal masks.
  (configure "ac_cv_func_sigaction=no")
  (use (old: {
    postPatch = old.postPatch + ''
      # Test the same switch that the program link uses. The unset variable
      # makes configure accept -dynamic just because the checked runtime is a PIE.
      substituteInPlace configure --replace-fail '$LDFLAGS_DYNAMIC' '$LDFLAGS_SHARED'
      # Keep the C++ library and all C demos. The uninstalled C++ demo
      # needs checked exception handling in the iostream prelude.
      substituteInPlace c++/Makefile.in --replace-fail '@MAKE_TESTS@all ::' '@MAKE_TESTS@examples ::'
      # The demos set complete NAME=value strings. Copy them with setenv
      # rather than lending mutable application storage to libc.
      sed -i '/^#endif .*__TEST_PRIV_H/i #include "demo-env.h"' test/test.priv.h
      cat > test/demo-env.h <<'EOF'
      static void demo_env(const char *entry) {
          const char *eq = strchr(entry, '=');
          if (!eq) {
              unsetenv(entry);
              return;
          }
          char *name = strndup(entry, eq - entry);
          if (name) {
              setenv(name, eq + 1, 1);
              free(name);
          }
      }
      #define putenv(entry) demo_env(entry)
      EOF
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
