{ ports, ... }:
with ports;
[
  # Autoconf declares tgetent as char (void), unlike the checked archive.
  (configure "ac_cv_lib_ncurses_tgetent=yes")
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      # The uninstalled wide example prints with fwprintf. Keep tc1 and fileman.
      sed -i '/^noinst_PROGRAMS += wtc1/d; /^wtc1_SOURCES/d' examples/Makefile.am
      substituteInPlace src/vis.c --replace-fail NBBY CHAR_BIT
      substituteInPlace src/tty.c --replace-fail 'ffs((int)m->m_value)' '(m->m_value ? 1 + __builtin_ctz((unsigned)m->m_value) : 0)'
      substituteInPlace src/vi.c --replace-fail 'i = wcscspn(el->el_line.cursor, match_chars);' \
        'for (i = 0; el->el_line.cursor[i] && !wcschr(match_chars, el->el_line.cursor[i]); ++i) {}'
    '';
  }))
]
